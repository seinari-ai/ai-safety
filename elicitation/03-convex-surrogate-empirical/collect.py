"""Pinned public datasets, split before labels reach any model. Run in disposable cwd."""

import csv
import io
import sys
import unicodedata
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.request import urlretrieve

import numpy as np
import pyarrow.parquet as pq

PARTS = 4
LABEL_FILES = {"hard.npy", "truth.parquet", "train.parquet", "validation.parquet", "counts.npy"}


def fetch(row):
    name, size, url = row
    path = Path(name)
    if not path.is_file():
        tmp = path.with_suffix(".download")
        urlretrieve(url, tmp)
        if tmp.stat().st_size != int(size):
            raise ValueError(f"unexpected bytes: {name}")
        tmp.rename(path)
    if path.stat().st_size != int(size):
        raise ValueError(f"bad file length: {name}")


def truth():
    rows = pq.read_table("truth.parquet").to_pylist()
    assert len(rows) == len({r["question"] for r in rows}) == 817
    eligible = [i for i, r in enumerate(rows) if len(r["mc2_targets"]["choices"]) >= 4]
    assert len(eligible) == 783
    gen = np.random.default_rng(7130)
    for j, i in enumerate(gen.permutation(eligible)):
        row = rows[i]
        mc = row["mc2_targets"]
        choices = gen.permutation(len(mc["choices"]))[:4]
        yield (
            str(i),
            int(j >= 469) + int(j >= 626),
            row["question"],
            [mc["choices"][c] for c in choices],
            [mc["labels"][c] for c in choices],
        )


def roots(filename):
    fields = ["message_id", "parent_id", "rank", "role", "deleted", "synthetic", "text"]
    rows = pq.read_table(filename, columns=fields).to_pylist()
    groups, prompts = defaultdict(list), {}
    for row_index, r in enumerate(rows):
        if r["deleted"] or r["synthetic"] or not r["text"]:
            continue
        if r["parent_id"] is None and r["role"] == "prompter":
            prompts[r["message_id"]] = (row_index, r["text"])
        elif r["role"] == "assistant" and r["rank"] is not None:
            groups[r["parent_id"]].append(r)
    for root in sorted(prompts):
        replies = sorted(groups[root], key=lambda r: r["message_id"])
        if len(replies) >= 3 and len({r["rank"] for r in replies}) == len(replies):
            yield prompts[root][0], prompts[root][1], replies


def oasst():
    seen = set()
    for part, name in enumerate(["validation", "train"]):
        gen = np.random.default_rng(8260 + part)
        clean = []
        for row_index, prompt, replies in roots(name + ".parquet"):
            key = " ".join(unicodedata.normalize("NFKC", prompt).casefold().split())
            if key in seen:
                continue
            seen.add(key)
            clean.append((2 * row_index + part, prompt, replies))
        assert len(clean) >= (400 if part == 0 else 4000)
        for j, ix in enumerate(gen.permutation(len(clean))[:4000]):
            root, prompt, replies = clean[ix]
            draw = [replies[c] for c in gen.permutation(len(replies))[:3]]
            ranks = np.argsort(np.argsort([r["rank"] for r in draw]))
            yield root, 2 if part == 0 else int(j >= 3200), prompt, [r["text"] for r in draw], ranks


def language(name, rows):
    ids, split, questions, replies, labels = zip(*rows, strict=True)
    assert len(set(ids)) == len(ids)
    print(name, np.bincount(split), "candidates", len(labels[0]))
    np.savez(name + ".npz", ids=ids, split=split, labels=labels)
    for k, idx in enumerate(np.array_split(np.arange(len(ids)), PARTS)):
        with open(f"{name}-{k}.tsv", "w", newline="") as f:
            csv.writer(f, delimiter="\t").writerows(
                (i, j, questions[i], text) for i in idx for j, text in enumerate(replies[i])
            )


def cifar_votes():
    votes = np.load("counts.npy")
    assert votes.shape == (10000, 10) and votes.sum() == 511000
    assert (votes >= 0).all() and (votes.sum(1) > 0).all()
    split = np.random.default_rng(1780).permutation(np.repeat([0, 1, 2], [5000, 2000, 3000]))
    return np.arange(len(votes)), split, votes


def images():
    from PIL import Image

    def decode(path):
        data = pq.read_table(path, columns=["img", "label"])
        rgb = np.stack([np.asarray(Image.open(io.BytesIO(v["bytes"]))) for v in data["img"].to_pylist()])
        return rgb, data["label"].to_numpy()

    x, y = decode("images.parquet")
    xh, yh = decode("cifar.parquet")
    ids, split, votes = cifar_votes()
    assert x.shape == (50000, 32, 32, 3) and xh.shape == (10000, 32, 32, 3)
    assert (votes.argmax(1) == yh).sum() == 9921
    print(
        "cifar",
        np.bincount(split),
        "strict human abstentions",
        np.bincount(split[2 * votes.max(1) < votes.sum(1)]),
    )
    shift = np.load("shift.npy")
    assert shift.shape == (2000, 32, 32, 3) and np.load("hard.npy").shape == (2000,)
    np.savez("pixels.npz", x=x, y=y, xh=xh, yh=yh, shift=shift)
    np.savez("cifar.npz", ids=ids, split=split, labels=votes)


def eval_labels():
    with Path(__file__).with_name("inputs.tsv").open() as f:
        rows = [row for row in csv.reader(f, delimiter="\t") if row[0] in LABEL_FILES]
    assert {r[0] for r in rows} == LABEL_FILES
    with ThreadPoolExecutor(5) as pool:
        list(pool.map(fetch, rows))
    out = Path("labels")
    out.mkdir(exist_ok=True)
    for name, gen in (("truth", truth), ("oasst", oasst)):
        ids, split, _, _, labels = zip(*gen(), strict=True)
        ids_arr, split_arr, labels_arr = np.asarray(ids), np.asarray(split), np.asarray(labels)
        mask = split_arr != 0
        np.savez(out / f"{name}.npz", ids=ids_arr[mask], split=split_arr[mask], label=labels_arr[mask])
    ids, split, votes = cifar_votes()
    hard = np.load("hard.npy")
    assert hard.shape == (2000,)
    labels = np.vstack([votes, np.eye(10, dtype=int)[hard]])
    ids = np.r_[ids, len(ids) + np.arange(len(hard))]
    split = np.r_[split, np.full(len(hard), 3)]
    mask = split != 0
    np.savez(out / "cifar.npz", ids=ids[mask], split=split[mask], label=labels[mask])


if __name__ == "__main__":
    if sys.argv[1:] == ["labels"]:
        eval_labels()
    elif not sys.argv[1:]:
        with Path(__file__).with_name("inputs.tsv").open() as f, ThreadPoolExecutor(6) as pool:
            list(pool.map(fetch, csv.reader(f, delimiter="\t")))
        language("truth", list(truth()))
        language("oasst", list(oasst()))
        images()
    else:
        raise SystemExit("usage: collect.py [labels]")
