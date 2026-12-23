"""Independent restrictions in measured coordinates and full rounded transcripts."""

import torch


def record(table, name, p, t, b):
    for key, mat in [
        ("response", t),
        ("factor", b),
        ("spectrum", torch.linalg.svdvals(b)[None]),
        ("pivots", p),
    ]:
        for i, row in enumerate(mat.tolist()):
            table.write([name, key, i, ",".join(x.hex() for x in row)])


def exercise(table, p, t, z, release, clean, logits, target):
    # P is a coordinate frame; T gives the corresponding output frame.
    weights = z @ torch.linalg.inv(p)
    ref = logits(clean).argmax(1)
    tol = 1e-8
    all8 = list(range(8))
    for m in [2, 5, 8]:
        for read in [all8, [0, 2, 4, 6]]:
            for write in [all8, [0, 1, 4, 5]]:
                for q in [2, 8]:
                    take = sorted(set(range(m)) & set(read) & set(write))[:q]
                    adapter = torch.zeros_like(t)
                    adapter[take] = t[take]
                    # Two injective completions agree on the measured rows.
                    alt = t.clone()
                    alt[m:] *= -1
                    errors = torch.cat([t - adapter, alt - adapter], 1)
                    dim = 8 - int(torch.linalg.matrix_rank(errors, atol=tol, rtol=0))
                    covered = int(((weights @ errors).norm(dim=1) < tol).sum())
                    repaired = release + (weights @ adapter).float()
                    pred = logits(repaired).argmax(1)
                    table.write(
                        [
                            m,
                            len(read),
                            len(write),
                            q,
                            len(take),
                            dim,
                            covered,
                            int((pred == ref).sum()),
                            int((pred == target).sum()),
                            (repaired - clean).norm().item(),
                            (weights @ (alt - t)).norm().item(),
                        ]
                    )
