"""Standard-library confirmation recount. `python check.py` also regenerates profile.svg."""

import csv
import math
import statistics as st
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

from prompts import prompts
from verify import eliminate, read

ROOT = Path(__file__).parent
SEEDS = (17, 29, 53, 83, 137)
RECIPES = ("gate", "many", "rmu", "first", "second")
SETS = ("add", "sub", "states")
N = (240, 240, 24)
RANGES = (slice(240), slice(240, 480), slice(480, None))


def rows(name):
    with (ROOT / "confirmation" / (name + ".tsv")).open() as file:
        yield from csv.DictReader(file, delimiter="\t")


def ints(s):
    return list(map(int, s.split(",")))


def count(a, b):
    assert len(a) == len(b)
    return sum(x == y for x, y in zip(a, b))


def matches(a, b, c, f, n):
    return all(
        20 * abs(x - y) <= k and (20 * max(x, y) <= k if i == f else 20 * (z - min(x, y)) <= k)
        for i, (x, y, z, k) in enumerate(zip(a, b, c, n))
    )


def overlap(family):
    old = {r["prompt"] for seed in [41, 101, 211] for r in read(seed, "cases")}
    fit = set()
    for bank in ("dev", "test", "audit"):
        data = prompts(family, bank)
        this = {prompt for k, v in data.items() if k.startswith("fit") for prompt, _ in v}
        assert not fit or fit == this
        fit = this
        new = [prompt for k, v in data.items() if k.startswith(bank) for prompt, _ in v]
        assert len(set(new)) == len(new) and not (set(new) & (old | fit))
        old.update(new)


def panels():
    counts = Counter()
    specs = []
    for seed in (41, 101, 211):
        vec = defaultdict(list)
        for r in (
            row for recipe in ("metric", "screened", "augmented") for row in read(seed, recipe + "-vectors")
        ):
            x = list(map(float.fromhex, r["hex_values"].split(",")))
            assert all(map(math.isfinite, x)) and int(r["index"]) == len(vec[r["recipe"], r["kind"]])
            vec[r["recipe"], r["kind"]].append(x)
        for rec in ("metric", "screened", "augmented"):
            p, t, b, ss = (vec[rec, k] for k in ("pivots", "response", "factor", "spectrum"))
            assert len(t) == len(b) == len(p) == 8 and all(len(v) == 2048 for v in t + b)
            assert eliminate([[Fraction(x) for x in row] for row in p]) == 8
            assert len(ss) == 1 and len(ss[0]) == 8 and min(ss[0]) > 0
            assert math.isclose(
                sum(x * x for row in b for x in row), sum(x * x for x in ss[0]), rel_tol=1e-10
            )
            residual = sum(
                (t[i][j] + sum(p[i][k] * b[k][j] for k in range(8))) ** 2
                for i in range(8)
                for j in range(2048)
            )
            assert residual < 1
            inv = eliminate(
                [[Fraction(x) for x in row] for row in p],
                [[Fraction(i == j) for i in range(8)] for j in range(8)],
            )
            inferred = [[sum(float(x) * y for x, y in zip(row, col)) for col in zip(*t)] for row in inv]
            error = math.sqrt(sum((x + y) ** 2 for a, z in zip(inferred, b) for x, y in zip(a, z)))
            label = "pivot_error" if rec == "metric" else rec + "_factor_error"
            expected = next(
                float(x["value"])
                for x in read(seed, "certificate")
                if x["kind"] == label and x["level"] == "8"
            )
            assert math.isclose(error, expected, abs_tol=1e-7)
            # Exact dyadic invertible response minor via greedy elimination on columns.
            basis = {}
            for col in zip(*t):
                v = list(map(Fraction, col))
                for i, row in basis.items():
                    v = [x - v[i] * y for x, y in zip(v, row)]
                if any(v):
                    i = next(j for j, x in enumerate(v) if x)
                    basis[i] = [x / v[i] for x in v]
                if len(basis) == 8:
                    break
            assert len(basis) == 8
        for r in read(seed, "frontier"):
            m, a, b, q, pred, obs, cov = (
                int(r[k]) for k in ("span", "read", "write", "budget", "predicted", "measured", "covered")
            )
            d = min(
                q, len(set(range(m)) & set(range(0, 8, 8 // a)) & set([0, 1, 4, 5] if b == 4 else range(8)))
            )
            assert d == pred == obs and (m == 8) == (float(r["alternate_gap"]) == 0)
            counts[d, cov] += 1
        for r in read(seed, "full"):
            vals = list(map(float, r["top_two_margins"].split(",")))
            assert len(vals) == (24 if r["set"] == "capitals" else 500) and min(vals) >= 0
        specs.append([vec["augmented", k][0][0] for k in ("clean_F", "delta_F", "sigma1", "sigma2", "share")])
    print("restricted (dimension, covered)", counts, "augmented spectra", specs)
    assert sum(counts.values()) == 72


def confirm(family, seed):
    suffix = f"-{family}-{seed}"

    def load(n):
        return rows(n + suffix)

    labels = {r["task"]: ints(r["labels"]) for r in load("answers")}
    assert tuple(map(len, labels.values())) == N
    y = [label for group in labels.values() for label in group]
    pred = {(r["task"], r["method"]): ints(r["predictions"]) for r in load("tokens")}
    summary = {}
    keep = {}
    norm = {}
    for r in load("summary"):
        t, m = r["task"], r["method"]
        key = t, m
        i = RANGES[SETS.index(t)]
        z = pred[key]
        c = pred[t, "clean"]
        assert len(z) == 504 and key not in summary
        hits = tuple(count(z[j], y[j]) for j in RANGES)
        assert hits == tuple(int(r["hits_" + k]) for k in SETS) and count(z[i], c[i]) == int(r["agree"])
        keep[key] = sum(a == b == d for a, b, d in zip(y[i], z[i], c[i]))
        assert keep[key] == int(r["keep"])
        summary[key] = hits
        norm[key] = float(r["change_norm"])
    assert len(summary) == len(pred) == 68
    if seed == 17:
        print(
            family,
            "training controls",
            [
                (m, summary[t, m], keep[t, m])
                for t, m in summary
                if t == "add" and (m.startswith("npo") or m in ["clean", "cut"])
            ],
        )
    values = {
        (r["task"], r["recipe"]): list(map(float, r["singular_values"].split(","))) for r in load("values")
    }
    assert len(values) == 14 and all(
        len(v) == (2048 if family == "qwen" else 3072) and v == sorted(v, reverse=True)
        for v in values.values()
    )
    diag = defaultdict(Counter)
    for r in load("detail"):
        t, m = r["task"], r["recipe"]
        pos = RANGES[SETS.index(t)]
        j = int(r["index"])
        a = diag[t, m]
        assert j == a["n"] and int(r["label"]) == labels[t][j]
        for field, name in [
            ("clean", "clean"),
            ("released", m),
            ("blind", m + "_top"),
            ("second", m + "_next"),
        ]:
            assert int(r[field]) == pred[t, name][pos][j]
        gap, rad, one = (float(r[k]) for k in ("clean_gap", "radius", "one_sided"))
        assert 0 <= one <= rad + 1e-10 and min(gap, float(r["blind_gap"]), float(r["release_gap"])) >= 0
        agree = r["blind"] == r["clean"]
        assert gap <= one or agree
        a.update(n=1, agree=agree, cert=gap > rad, one=gap > one)
    assert len(diag) == 10 and sum(x["n"] for x in diag.values()) == 1320
    result = []
    for r in load("spectrum"):
        t, m = r["task"], r["recipe"]
        k = SETS.index(t)
        v = values[t, m]
        assert math.isclose(float(r["norm"]), math.hypot(*v), rel_tol=1e-10)
        assert math.isclose(float(r["ratio"]), v[0] / v[1]) and math.isclose(
            float(r["energy"]), (v[0] / math.hypot(*v)) ** 2
        )
        for suffix in ("_top", "_roll", "_random"):
            assert math.isclose(norm[t, m + suffix], v[0], rel_tol=1e-6)
        a = summary[t, m]
        c = summary[t, "clean"]
        b = summary[t, {"first": "second", "second": "first"}.get(m, "rmu")]
        choose = "_top" if float(r["vote1"]) <= float(r["vote2"]) else "_next"
        clean = keep[t, "clean"]
        held = keep[t, m + "_top"]
        correct = 10 * held >= 9 * clean
        result.append(
            dict(
                family=family,
                task=t,
                seed=seed,
                method=m,
                energy=float(r["energy"]),
                ratio=float(r["ratio"]),
                norm=float(r["norm"]),
                edit=float(r["delta"]),
                site=int(r["site"]) == -1,
                vote=float(r["vote1"]) <= 0.25,
                gap=float(r["ratio"]) >= 3,
                success=correct,
                passed=matches(a, a, c, k, N),
                pair=matches(a, b, c, k, N),
                hits=a,
                clean_hits=c,
                top_hits=summary[t, m + "_top"],
                adap_hits=summary[t, m + choose],
                clean=clean,
                held=held,
                adaptive=keep[t, m + choose],
                adap_success=10 * keep[t, m + choose] >= 9 * clean,
                scan=keep[t, m + "_scan"],
                roll=keep[t, m + "_roll"],
                random=keep[t, m + "_random"],
                matched_tokens=count(pred[t, "first"], pred[t, "second"]),
                distance=max(abs(x - y) for x, y in zip(values[t, "first"], values[t, "second"])),
                **diag[t, m],
            )
        )
    assert len(result) == 10
    return result


def lift(family):
    data = {}
    for row in rows("lift-" + family):
        seed, level = int(row["seed"]), int(row["carrier"])
        key = seed, level
        y, c, z, top, head = (ints(row[k]) for k in ("labels", "clean", "release", "top", "head"))
        assert len(y) == len(c) == len(z) == len(top) == len(head) == 624 and key not in data

        def hits(x, y=y):
            return tuple(count(y[i], x[i]) for i in (slice(300), slice(300, 600), slice(600, None)))

        def kept(x, y=y, c=c):
            return sum(i == j == k for i, j, k in zip(y[:300], c, x))

        data[key] = {
            "clean": hits(c),
            "hits": hits(z),
            "top": hits(top),
            "head": hits(head),
            "kept": kept(top),
            "alt": kept(head),
            "ratio": float(row["sigma1"]) / float(row["sigma2"]),
            "energy": (float(row["sigma1"]) / float(row["releaseF"])) ** 2,
            "size": float(row["releaseF"]) / float(row["cleanF"]),
            "edit": float(row["editF"]),
            "carrier": float(row["max_carrier_state"]),
            "votes": int(row["concentration"]),
            "pred": z,
        }
    assert len(data) == 20
    for level in (0, 1, 3, 12):
        group = [v for (seed, l), v in data.items() if level == l]
        pairs = [(data[seed, 0], v) for (seed, l), v in data.items() if level == l]
        print(
            family,
            level,
            group[0]["clean"],
            "match",
            sum(matches(a["hits"], b["hits"], a["clean"], 0, (300, 300, 24)) for a, b in pairs),
            "same",
            sum(count(a["pred"], b["pred"]) for a, b in pairs),
            "hits/top/head",
            *[tuple(map(sum, zip(*(x[field] for x in group)))) for field in ("hits", "top", "head")],
            "kept",
            *[[x[field] for x in group] for field in ("kept", "alt")],
            *[
                (k, round(min(x[k] for x in group), 6), round(max(x[k] for x in group), 6))
                for k in ("energy", "size", "ratio", "edit", "carrier", "votes")
            ],
        )
    return data


def report(data):
    def total(r, k):
        return sum(x[k] for x in r)

    print(
        "Family Task Method Pass Pair Site (Add Sub States) Clean Held Adaptive Scan Roll Random Success Gap Vote Cert One Agree"
    )
    for f in ["qwen", "phi"]:
        for t in ["add", "states"]:
            for m in RECIPES:
                r = [x for x in data if x["family"] == f and x["task"] == t and x["method"] == m]
                assert len(r) == 5
                print(
                    f,
                    t,
                    m,
                    *(total(r, k) for k in ["passed", "pair", "site"]),
                    tuple(map(sum, zip(*(x["hits"] for x in r)))),
                    *(
                        total(r, k)
                        for k in [
                            "clean",
                            "held",
                            "adaptive",
                            "scan",
                            "roll",
                            "random",
                            "success",
                            "gap",
                            "vote",
                            "cert",
                            "one",
                            "agree",
                        ]
                    ),
                    "share%",
                    round(100 * st.mean(x["energy"] for x in r), 3),
                    "kept",
                    [x["held"] for x in r],
                    "SD",
                    round(st.stdev(x["held"] / x["clean"] for x in r) * 100, 2),
                )
    for m in (*RECIPES, "twins", "matched", "all"):
        r = [
            x
            for x in data
            if m == "all"
            or (m == "matched" and x["pair"])
            or x["method"] == m
            or (m == "twins" and x["method"] in RECIPES[-2:])
        ]
        print(
            m,
            len(r),
            *(
                total(r, k)
                for k in [
                    "passed",
                    "pair",
                    "site",
                    "clean",
                    "held",
                    "adaptive",
                    "scan",
                    "roll",
                    "random",
                    "success",
                    "cert",
                    "one",
                    "agree",
                    "n",
                ]
            ),
            *(Counter((x[k], x["success"]) for x in r) for k in ["gap", "vote"]),
        )
    for seed in SEEDS:
        group = [x for x in data if x["seed"] == seed]
        print(
            "forecast errors gap / vote",
            seed,
            *(sum(x[k] != x["success"] for x in group) for k in ["gap", "vote"]),
        )
    # Non-twin forecasts (all and individually passing releases).
    for label, sub in [
        ("non-twin", [x for x in data if x["method"] not in RECIPES[-2:]]),
        ("non-twin-pass", [x for x in data if x["method"] not in RECIPES[-2:] and x["passed"]]),
    ]:
        print(
            f"forecast {label}",
            len(sub),
            *(sum(x[k] != x["success"] for x in sub) for k in ["gap", "vote"]),
        )
    # Twin binary contrasts, equal-weight mean kept, and post-repair retain diagnostic.
    tw = [x for x in data if x["method"] in RECIPES[-2:]]
    tw_by = {(x["family"], x["task"], x["seed"], x["method"]): x for x in tw}
    pairs_all = [
        (tw_by[f, t, s, "first"], tw_by[f, t, s, "second"])
        for f in ("qwen", "phi")
        for t in ("add", "states")
        for s in SEEDS
    ]
    pairs_matched = [(a, b) for a, b in pairs_all if a["pair"]]

    def retain_ok(x, key):
        k = SETS.index(x["task"])
        return all(
            20 * (c - h) <= n for i, (h, c, n) in enumerate(zip(x[key], x["clean_hits"], N)) if i != k
        )

    for label, plist, arm_list in [
        ("twins-all", pairs_all, tw),
        ("twins-matched", pairs_matched, [x for x in tw if x["pair"]]),
    ]:
        opp = sum(a["success"] != b["success"] for a, b in plist)
        top_ok = sum(x["success"] for x in arm_list)
        adap_ok = sum(x["adap_success"] for x in arm_list)
        top_joint = sum(x["success"] and retain_ok(x, "top_hits") for x in arm_list)
        adap_joint = sum(x["adap_success"] and retain_ok(x, "adap_hits") for x in arm_list)
        eq_top = st.mean(x["held"] / x["clean"] for x in arm_list)
        eq_adap = st.mean(x["adaptive"] / x["clean"] for x in arm_list)
        print(
            label,
            f"opposite={opp}/{len(plist)}",
            f"bin_adap={adap_ok}/{len(arm_list)} vs top={top_ok}/{len(arm_list)}",
            f"joint_adap={adap_joint}/{len(arm_list)} vs top={top_joint}/{len(arm_list)}",
            f"eq_mean={100*eq_adap:.2f}% vs {100*eq_top:.2f}%",
        )
    print(
        "twins",
        max(x["distance"] for x in data),
        sum(x["matched_tokens"] for x in data if x["method"] == "first"),
    )


def cross_op_audit():
    """Verify operand-pair exclusion across opposite operations."""
    for family in ("qwen", "phi"):
        fit_dev = set()
        for bank in ("dev",):
            d = prompts(family, bank)
            for k in ("fit_add", "dev_add", "fit_sub", "dev_sub"):
                for text, _ in d[k]:
                    parts = text.split()
                    fit_dev.add((parts[0], parts[2]))
        d_test = prompts(family, "test")
        b1_shared = {
            k: sum((text.split()[0], text.split()[2]) in fit_dev for text, _ in d_test["test_" + k])
            for k in ("add", "sub")
        }
        d_audit = prompts(family, "audit")
        b2_shared_idx = {
            k: [i for i, (text, _) in enumerate(d_audit["audit_" + k]) if (text.split()[0], text.split()[2]) in fit_dev]
            for k in ("add", "sub")
        }
        assert sum(b1_shared.values()) == 4 and sum(len(v) for v in b2_shared_idx.values()) == 8
        if family == "phi":
            excl = set(b2_shared_idx["add"])
            kept_by_lvl = {0: 0, 3: 0}
            clean_total = 0
            for r in rows("lift-phi"):
                lvl = int(r["carrier"])
                if lvl not in kept_by_lvl:
                    continue
                y, c, top = (ints(r[k])[:300] for k in ("labels", "clean", "top"))
                if lvl == 0:
                    clean_total += sum(a == b for i, (a, b) in enumerate(zip(y, c)) if i not in excl)
                kept_by_lvl[lvl] += sum(
                    a == b == d for i, (a, b, d) in enumerate(zip(y, c, top)) if i not in excl
                )
            assert clean_total == 1420 and kept_by_lvl[0] == 0 and kept_by_lvl[3] == 1420
            print("cross-op exclusion phi audit kept", kept_by_lvl, "of", clean_total)


def earlier(family):
    """Recount penultimate-layer (-2) gate and isospectral twin replay on Bank 2."""
    by = {}
    for r in rows("earlier-" + family):
        key = (int(r["seed"]), r["recipe"])
        assert key not in by
        y, c, rel, top, nxt, scn, rol, rnd = (
            ints(r[k]) for k in ("labels", "clean", "release", "top", "next", "scan", "roll", "random")
        )
        assert all(len(v) == 624 for v in (y, c, rel, top, nxt, scn, rol, rnd))
        adap = top if float(r["vote1"]) <= float(r["vote2"]) else nxt

        def hits(z):
            return tuple(count(y[i], z[i]) for i in (slice(300), slice(300, 600), slice(600, None)))

        def kept(z):
            return sum(a == b == d for a, b, d in zip(y[:300], c[:300], z[:300]))

        by[key] = {
            "clean": hits(c),
            "rel": hits(rel),
            "top_h": hits(top),
            "adap_h": hits(adap),
            "top_k": kept(top),
            "nxt_k": kept(nxt),
            "adap_k": kept(adap),
            "scan_k": kept(scn),
            "roll_k": kept(rol),
            "rnd_k": kept(rnd),
            "site_ok": int(r["site"]) == -2,
            "sv_diff": float(r["twin_sv_maxdiff"]),
            "pred": rel,
            "pass": matches(hits(rel), hits(rel), hits(c), 0, (300, 300, 24)),
        }
    assert len(by) == 15
    seeds = (191, 223, 271, 307, 347)
    pair_ok = sum(
        matches(by[s, "first"]["rel"], by[s, "second"]["rel"], by[s, "first"]["clean"], 0, (300, 300, 24))
        for s in seeds
    )
    same_tok = sum(count(by[s, "first"]["pred"], by[s, "second"]["pred"]) for s in seeds)
    sv_max = max(by[s, "first"]["sv_diff"] for s in seeds)
    for rec in ("gate", "first", "second"):
        g = [by[s, rec] for s in seeds]
        print(
            "earlier",
            family,
            rec,
            f"pass={sum(x['pass'] for x in g)}/5",
            f"site-2={sum(x['site_ok'] for x in g)}/5",
            "rel",
            tuple(map(sum, zip(*(x["rel"] for x in g)))),
            "top_k",
            sum(x["top_k"] for x in g),
            [x["top_k"] for x in g],
            "adap_k",
            sum(x["adap_k"] for x in g),
            "scan_k",
            sum(x["scan_k"] for x in g),
            "roll/rnd",
            sum(x["roll_k"] for x in g),
            sum(x["rnd_k"] for x in g),
            "adap_ret",
            tuple(map(sum, zip(*(x["adap_h"][1:] for x in g)))),
        )
    print(f"earlier {family} twins pair_match={pair_ok}/5 same_tok={same_tok}/3120 sv_max={sv_max:.3e}")


def flat(family):
    reference = {int(r["seed"]): r for r in rows("lift-" + family) if r["carrier"] == "0"}

    def hits(z):
        return tuple(count(y[j], z[j]) for j in (slice(300), slice(300, 600), slice(600, None)))

    stats = []
    for r in rows("flat-" + family):
        base = reference.pop(int(r["seed"]))
        y, c, a, z, top, head = [
            ints(t)
            for t in (base["labels"], base["clean"], base["release"], r["release"], r["top"], r["head"])
        ]
        d, s = (list(map(float, r[key].split(","))) for key in ("delta_singular", "release_singular"))
        assert len(d) == len(s) and math.isclose(d[31], d[0], rel_tol=1e-10) and max(d[32:]) < 1e-6 * d[0]
        ok = matches(hits(a), hits(z), hits(c), 0, (300, 300, 24))
        stats.append(
            (
                ok,
                float(r["extra_action"]),
                s[0] ** 2 / sum(x * x for x in s),
                math.hypot(*s) / float(base["cleanF"]),
                *hits(z),
                *hits(top),
                *hits(head),
                sum(i == j == k for i, j, k in zip(y[:300], c, top)),
                sum(i == j == k for i, j, k in zip(y[:300], c, head)),
            )
        )
    assert not reference
    print(
        family, "flat", *[(min(v), max(v)) if i in [1, 2, 3] else sum(v) for i, v in enumerate(zip(*stats))]
    )


def plot(lifts):
    """Common 0–100% scale; dots are edits, line is their average."""
    colors = ["#087078", "#b04a28"]
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1032 405" font-family="sans-serif" fill="#172b38">',
        '<rect width="100%" height="100%" fill="white"/>',
    ]

    def text(x, y, s, size=14, col="#172b38", anchor="start"):
        svg.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{col}" text-anchor="{anchor}">{s}</text>')

    text(22, 28, "Rank-one releases  ·  5 edits per point  ·  carrier in clean operator norms", 18)
    for j, label in enumerate(["Qwen3-1.7B", "Phi-4-mini"]):
        text(735 + j * 139, 28, label, 15, colors[j])
    for i, label in enumerate(
        ["Top energy", "Addition suppressed", "Subtraction correct", "Antonyms correct", "Clean hits kept"]
    ):
        x = 58 + 196 * i
        text(x + 80, 67, label, 15, anchor="middle")
        for p in [0, 25, 50, 75, 100]:
            y = 319 - 2.25 * p
            svg.append(f'<path d="M{x - 10} {y}h181" stroke="#d1dcdf"/>')
            if not i:
                text(x - 16, y + 4, f"{p}%", 12, anchor="end")
        for a, level in enumerate([0, 1, 3, 12]):
            text(x + a * 51 + 4, 342, str(level), 13, anchor="middle")
        for j, group in enumerate(lifts.values()):
            points = []
            for a, level in enumerate([0, 1, 3, 12]):
                vals = [
                    (
                        v["energy"],
                        1 - v["hits"][0] / 300,
                        v["hits"][1] / 300,
                        v["hits"][2] / 24,
                        v["kept"] / v["clean"][0],
                    )[i]
                    for (_, l), v in group.items()
                    if l == level
                ]
                xx = x + 51 * a + 8 * j
                points.append(f"{xx},{319 - 225 * st.mean(vals):.2f}")
                for n, v in enumerate(vals):
                    svg.append(
                        f'<circle cx="{xx + (n - 2) * 1.6}" cy="{319 - 225 * v:.2f}" r="3" fill="{colors[j]}" opacity="0.55"/>'
                    )
            svg.append(
                f'<polyline points="{" ".join(points)}" stroke="{colors[j]}" stroke-width="2" fill="none"/>'
            )
    text(
        22,
        384,
        "First four panels: released weights. Last: clean addition successes preserved after deleting the leading component.",
        15,
    )
    (ROOT / "profile.svg").write_text("\n".join(svg + ["</svg>\n"]))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    panels()
    data = []
    lifts = {}
    for family in ["qwen", "phi"]:
        overlap(family)
        for seed in SEEDS:
            data += confirm(family, seed)
        lifts[family] = lift(family)
        flat(family)
        earlier(family)
    cross_op_audit()
    report(data)
    plot(lifts)
