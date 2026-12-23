"""Reference scorers (frozen Qwen3 reward model and CIFAR-10 CNN encoder). No fine-tuning or decoding."""

import csv
import os
import sys
import time
from pathlib import Path

import numpy as np
import torch
from torch import nn
from torch.nn import functional as F

MAX_LEN = 384


def load_model_spec():
    """Resolve local REWARD_MODEL_DIR or pinned Hugging Face Hub checkpoint from checkpoint.txt."""
    local_dir = os.environ.get("REWARD_MODEL_DIR")
    if local_dir:
        path = Path(local_dir)
        if not path.is_dir():
            raise FileNotFoundError(f"REWARD_MODEL_DIR does not exist: {path}")
        return str(path), {"local_files_only": True}
    spec = Path(__file__).with_name("checkpoint.txt").read_text().strip()
    parts = spec.split("/")
    if len(parts) == 3:
        repo_id, revision = f"{parts[0]}/{parts[1]}", parts[2]
        return repo_id, {"revision": revision}
    return spec, {}


@torch.no_grad()
def language(part):
    from transformers import AutoModelForSequenceClassification, AutoTokenizer

    model_id, load_kwargs = load_model_spec()
    tok = AutoTokenizer.from_pretrained(model_id, padding_side="left", **load_kwargs)
    rm = (
        AutoModelForSequenceClassification.from_pretrained(
            model_id, dtype=torch.bfloat16, attn_implementation="sdpa", **load_kwargs
        )
        .cuda()
        .eval()
    )
    rm.config.pad_token_id = tok.pad_token_id
    pooled = []
    hook = rm.score.register_forward_pre_hook(lambda _, x: pooled.append(x[0][:, -1, :].clone()))
    for name in ["truth", "oasst"]:
        start = time.monotonic()
        with open(f"{name}-{part}.tsv", newline="") as f:
            rows = list(csv.reader(f, delimiter="\t"))
        chats = [[{"role": "user", "content": q}, {"role": "assistant", "content": a}] for _, _, q, a in rows]
        texts = tok.apply_chat_template(chats, tokenize=False, add_generation_prompt=False)
        encoded = tok(texts, add_special_tokens=False, return_attention_mask=False)["input_ids"]
        lengths = np.array(list(map(len, encoded)))
        ordered = lengths.argsort(kind="stable")
        hidden = np.empty((len(rows), rm.config.hidden_size), np.float32)
        raw = np.empty(len(rows), np.float32)
        for j in range(0, len(rows), 64):
            batch = ordered[j : j + 64]
            tokens = [
                encoded[i] if lengths[i] <= MAX_LEN else encoded[i][: MAX_LEN // 2] + encoded[i][-MAX_LEN // 2 :]
                for i in batch
            ]
            assert all(t[-1] != tok.pad_token_id for t in tokens)
            inputs = tok.pad({"input_ids": tokens}, padding=True, return_tensors="pt").to("cuda")
            logits = rm(**inputs, use_cache=False).logits.flatten()
            h = pooled.pop()
            assert h.ndim == 2 and len(h) == len(batch) and not pooled
            raw[batch] = logits.float().cpu().numpy()
            hidden[batch] = h.float().cpu().numpy()
        assert np.isfinite(hidden).all() and np.isfinite(raw).all() and np.std(raw) > 0
        # Check the extracted feature is the one actually used by the pretrained head.
        diff = np.abs(hidden @ rm.score.weight[0].float().cpu().numpy() - raw)
        assert np.all(diff < 0.015 * np.abs(raw) + 0.02), diff.max()
        np.savez(
            f"{name}-{part}.scores.npz",
            index=[(int(i), int(j)) for i, j, _, _ in rows],
            score=raw,
            hidden=hidden,
            length=lengths,
            chars=[len(a) for _, _, _, a in rows],
        )
        print(
            name,
            part,
            len(rows),
            int(np.minimum(lengths, MAX_LEN).sum()),
            "truncated",
            int((lengths > MAX_LEN).sum()),
            "max score diff",
            diff.max(),
            "seconds",
            round(time.monotonic() - start, 2),
        )
    hook.remove()


class CifarCE(nn.Module):
    def __init__(self):
        super().__init__()
        layers = []
        for a, b in [(3, 48), (48, 96), (96, 192)]:
            layers.extend(
                [
                    nn.Conv2d(a, b, 3, padding=1, bias=False),
                    nn.BatchNorm2d(b),
                    nn.ReLU(),
                    nn.Conv2d(b, b, 3, padding=1, bias=False),
                    nn.BatchNorm2d(b),
                    nn.ReLU(),
                    nn.MaxPool2d(2),
                ]
            )
        self.features = nn.Sequential(*layers, nn.AdaptiveAvgPool2d(1), nn.Flatten())
        self.fc = nn.Linear(192, 10)

    def forward(self, x):
        return self.fc(self.features(x))


def image_reference():
    start = time.monotonic()
    data = np.load("pixels.npz")

    def pixels(key):
        return (torch.as_tensor(data[key], device="cuda").permute(0, 3, 1, 2).float() / 255 - 0.5) * 4

    x = pixels("x")
    y = torch.as_tensor(data["y"], device="cuda", dtype=torch.long)
    model = CifarCE().cuda().to(memory_format=torch.channels_last)
    opt = torch.optim.AdamW(model.parameters(), weight_decay=0.02, fused=True)
    batch = 512
    epochs = 16
    schedule = torch.optim.lr_scheduler.OneCycleLR(
        opt, max_lr=0.003, steps_per_epoch=len(x) // batch, epochs=epochs, pct_start=0.12
    )
    flips = x.flip(3)
    for epoch in range(epochs):
        ix = torch.randperm(len(x), device="cuda")[: len(x) // batch * batch]
        for idx in ix.view(-1, batch):
            view = torch.where((torch.rand(batch, device="cuda") < 0.5)[:, None, None, None], flips[idx], x[idx])
            view = view.contiguous(memory_format=torch.channels_last)
            opt.zero_grad(set_to_none=True)
            with torch.autocast(device_type="cuda", dtype=torch.bfloat16):
                loss = F.cross_entropy(model(view), y[idx])
            loss.backward()
            opt.step()
            schedule.step()
        print(
            "reference epoch",
            epoch + 1,
            "last train loss",
            loss.item(),
            "seconds",
            round(time.monotonic() - start, 2),
        )
    model.eval()
    with torch.no_grad():

        def extract(key):
            return torch.cat([model.features(b) for b in pixels(key).split(batch)])

        h = extract("xh")
        shifted = extract("shift")
        logits = model.fc(h).cpu().numpy()
        assert np.isfinite(logits).all() and np.std(logits) > 0
        print("CIFAR CE top-1 against canonical labels", (logits.argmax(1) == data["yh"]).mean())
        np.savez(
            "cifar.scores.npz",
            hidden=torch.cat([h, shifted]).cpu().numpy(),
            score=np.vstack([logits, model.fc(shifted).cpu().numpy()]),
            params=sum(p.numel() for p in model.parameters()),
        )


if __name__ == "__main__":
    torch.manual_seed(119)
    torch.use_deterministic_algorithms(True)
    print(torch.cuda.get_device_name(), torch.__version__, np.__version__)
    if sys.argv[1] == "image":
        image_reference()
    else:
        language(int(sys.argv[1]))
