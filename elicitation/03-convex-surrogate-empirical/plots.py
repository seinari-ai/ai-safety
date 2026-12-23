"""Rebuild the three figures from the observed decisions, not rounded report values."""

from pathlib import Path

import matplotlib as mpl
import numpy as np
import pandas as pd

mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import PercentFormatter

from compare import RESULTS, boot, load_eval
from tasks import NAMES

OUT = Path("figures")
INK = "#142A42"
LIGHT = "#DFE6EE"
MUTED = "#46617A"
RED = "#B63B21"
BLUE = "#1165A2"
TEAL = "#007B68"
NAMES_PLOT = {
    "Borda": "Borda winner",
    "Mode": "Class mode",
    "MAP": "Mean AP",
    "Kemeny": "Kemeny",
    "NDCG": "NDCG",
    "MRR": "MRR",
}
CLASSES = ["Plane", "Car", "Bird", "Cat", "Deer", "Dog", "Frog", "Horse", "Ship", "Truck"]
mpl.rcParams.update(
    {
        "font.family": "DejaVu Sans",
        "font.size": 10,
        "axes.titlesize": 12,
        "axes.titleweight": "bold",
        "axes.titlepad": 10,
        "axes.edgecolor": LIGHT,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.spines.left": False,
        "axes.spines.bottom": False,
        "axes.labelcolor": INK,
        "text.color": INK,
        "xtick.color": MUTED,
        "ytick.color": MUTED,
        "xtick.major.size": 0,
        "ytick.major.size": 0,
        "axes.axisbelow": True,
        "grid.color": LIGHT,
        "grid.linewidth": 0.85,
        "pdf.fonttype": 42,
        "lines.solid_capstyle": "round",
    }
)


def load(name):
    return pd.read_csv(RESULTS / (name + ".tsv"), sep="\t")


def save(fig, name):
    OUT.mkdir(exist_ok=True)
    fig.savefig(OUT / (name + ".png"), dpi=157, metadata={"Software": "Matplotlib"})
    fig.savefig(OUT / (name + ".pdf"), metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


def title(fig, s):
    fig.text(0.052, 0.939, s, weight="bold", fontsize=18, ha="left", va="center")


def controlled():
    raw = load("cliff").query("geometry=='utility' and frame=='fit' and model=='blind'")
    fig, axes = plt.subplots(2, 3, figsize=(10.7, 6.5), sharey=True)
    fig.subplots_adjust(left=0.075, right=0.972, bottom=0.151, top=0.758, wspace=0.17, hspace=0.5)
    title(fig, "Collision pairs lose nearly half the utility range below r")
    styles = [("stress", "Collision pairs", RED, "o"), ("ordinary", "Ordinary directions", BLUE, "s")]
    legend = [Line2D([0], [0], color=c, marker=m, lw=2, label=label) for _, label, c, m in styles]
    fig.legend(handles=legend, frameon=False, ncol=2, loc="upper left", bbox_to_anchor=(0.04, 0.904))
    fig.text(0.966, 0.863, "Range-normalized regret  ↓", ha="right", fontsize=11, color=MUTED)
    for ax, task in zip(axes.flat, NAMES, strict=True):
        cut = raw[raw.task == task]
        r = int(cut.r.iloc[0])
        ax.set_title(f"{NAMES_PLOT[task]}   ·   r = {r}", loc="left", pad=6)
        ax.set_ylim(-0.035, 0.591)
        ax.set_yticks([0, 0.25, 0.5])
        ax.yaxis.set_major_formatter(PercentFormatter(1, 0))
        ax.grid(axis="y")
        ax.axvspan(r - 0.5, r + 1.4, color="#F0F5F9", zorder=-3)
        for sample, _, color, marker in styles:
            g = cut[cut["sample"] == sample].pivot(index="seed", columns="d", values="scaled")
            x = g.columns.to_numpy()
            vals = g.to_numpy()
            ax.plot(x, vals.T, color=color, alpha=0.16, lw=0.67)
            ax.plot(x, vals.mean(0), lw=2.2, marker=marker, ms=5.7, mec="white", mew=0.65, color=color)
        ax.set_xlim(r - 2.2, r + 1.22)
        ax.set_xticks(range(r - 2, r + 2))
        ax.get_xticklabels()[2].set_weight("bold")
        ax.get_xticklabels()[2].set_color(INK)
    fig.text(
        0.52, 0.081, "Report width d    ·    shading starts at the exact dimension r", ha="center", fontsize=11
    )
    fig.text(
        0.52,
        0.031,
        "Learned ReLU heads  /  equal utility scale  /  fitted SVD frame  /  20 designs per task  /  thin lines show individual designs",
        ha="center",
        fontsize=9,
        color=MUTED,
    )
    save(fig, "cliff")


def natural():
    c = load("paired").query("task!='Reject'")
    fig, axes = plt.subplots(1, 2, figsize=(11.6, 5.35), gridspec_kw={"width_ratios": [1.2, 1]})
    fig.subplots_adjust(left=0.18, right=0.966, bottom=0.2, top=0.72, wspace=0.365)
    title(fig, "Three of six natural tasks show a clear gain at the threshold")
    fig.text(
        0.052,
        0.845,
        "Paired change in held-out score, percentage points   ·   95% bootstrap intervals",
        color=MUTED,
        fontsize=11,
    )
    for narrowed, ax in zip([True, False], axes, strict=True):
        rows = c[(c.versus == "Square") == narrowed].set_index("task").loc[list(NAMES)]
        ax.set_title(
            "A   Exact width vs. one fewer" if narrowed else "B   Exact width vs. best dev baseline",
            loc="left",
            fontsize=11.2,
        )
        ax.set_ylim(-0.57, len(rows) - 0.43)
        ax.invert_yaxis()
        ax.set_xlim((-3, 14) if narrowed else (-5, 4))
        ax.set_xticks([0, 3, 6, 9, 12] if narrowed else [-4, -2, 0, 2, 4])
        ax.grid(axis="x")
        ax.axvline(0, color=INK, lw=1)
        for y, row in enumerate(rows.itertuples()):
            color = TEAL if row.lo > 0 else (RED if row.hi < 0 else MUTED)
            ax.plot([100 * row.lo, 100 * row.hi], [y, y], lw=2.15, c=color)
            ax.scatter(100 * row.delta, y, s=54, color=color, edgecolor="white", lw=0.9, zorder=3)
            ax.text(
                100 * row.delta,
                y - 0.205,
                f"{100 * row.delta:+.2f}",
                color=color,
                ha="center",
                fontsize=9.1,
                bbox={"facecolor": "white", "edgecolor": "none", "pad": 0.5},
                weight="bold",
            )
        ax.set_yticks(range(len(rows)))
        ax.set_yticklabels(
            [
                f"{NAMES_PLOT[row.Index]}   {row.other_d}→{row.d}" if narrowed else row.versus
                for row in rows.itertuples()
            ],
            color=INK,
        )
        ax.set_xlabel("← Worse                       Better →", fontsize=9, labelpad=9)
    fig.text(
        0.052,
        0.044,
        "TruthfulQA  ·  157 questions                  OpenAssistant  ·  419 roots                  CIFAR-10H  ·  3,000 images",
        fontsize=10,
        color=MUTED,
    )
    save(fig, "transfer")


def intervention():
    src = load_eval("cifar")
    with np.load(RESULTS / "decisions.npz") as pred:
        truth = src["label"][src["split"] == 3].argmax(1)
        fig, axes = plt.subplots(1, 3, figsize=(11.8, 5.7), gridspec_kw={"width_ratios": [1, 1.04, 1.12]})
        fig.subplots_adjust(left=0.094, right=0.97, bottom=0.214, top=0.722, wspace=0.265)
        title(fig, "Three width-eight representations on CIFAR-10.1")
        fig.text(
            0.052,
            0.847,
            "Exploratory erasure on CIFAR-10H (3,000 images × 5 seeds) → pre-specified external test on CIFAR-10.1 (2,000 images, 200 deer)",
            fontsize=10.1,
            color=MUTED,
        )
        ax, by, bar = axes
        ax.set_title("A   Omitted energy (width 8)", loc="left", fontsize=11.3)
        by.set_title("B   External recall (CIFAR-10.1)", loc="left", fontsize=11.3)
        bar.set_title("C   External accuracy (CIFAR-10.1)", loc="left", fontsize=11.3)
        for a in (ax, by):
            a.set_ylim(9.6, -0.7)
            a.axhspan(3.53, 4.47, color="#F9EDE8", zorder=-3)
            a.set_yticks(np.arange(10))
            a.grid(axis="x")
            a.xaxis.set_major_formatter(PercentFormatter(1, 0))
            a.set_xticks([0, 0.25, 0.5, 0.75, 1])
            a.set_xlim(-0.052, 1.06)
        ax.set_yticklabels(CLASSES, color=INK)
        ax.get_yticklabels()[4].set_color(RED)
        ax.get_yticklabels()[4].set_weight("bold")
        by.set_yticklabels([])
        order = [
            ("Square", 8, "Fitted SVD (d=8)", RED, "o"),
            ("Haar", 8, "Random proj. (d=8)", BLUE, "s"),
            ("Balanced", 8, "Balanced parity (d=8)", TEAL, "D"),
        ]
        ved = load("external").set_index(["method", "d"])
        full9_acc = ved.loc[("Square", 9), "accuracy"]
        bar.axvline(full9_acc, color=MUTED, ls="--", lw=1.1, alpha=0.7, zorder=1)
        bar.text(full9_acc - 0.003, 2.48, f"Full d=9 ({full9_acc * 100:.2f}%)", ha="right", va="bottom", fontsize=8.4, color=MUTED)
        for j, (method, d, label, color, marker) in enumerate(order):
            row = ved.loc[(method, d)]
            key = f"{method}-Mode-{d}"
            A, B = src["code-" + key], src[key]
            yp = np.arange(10) + (j - 1) * 0.24
            if A.ndim == 3:
                lost_all = 0.9 - np.einsum("sij,sji->si", A, B)
                assert np.allclose(lost_all.sum(1), 1)
                lost = lost_all.mean(0)
                ax.hlines(yp, lost_all.min(0), lost_all.max(0), lw=1.3, color=color, alpha=0.45)
                ax.scatter(lost, yp, marker=marker, s=26, color=color, edgecolor="white", lw=0.45, zorder=4)
            else:
                lost = 0.9 - np.diag(A @ B)
                assert np.isclose(lost.sum(), 1)
                ax.hlines(yp, 0, lost, lw=1.9, color=color)
                ax.scatter(lost, yp, marker=marker, s=30, color=color, zorder=4)
            recall = row[[f"class{c}" for c in range(10)]].to_numpy()
            by.scatter(
                recall,
                yp,
                color=color,
                marker=marker,
                s=30,
                edgecolor="white",
                lw=0.45,
                zorder=4,
            )
            acc = (pred[f"Mode-{method}-{d}-external"] == truth).mean(0)
            assert abs(acc.mean() - row.accuracy) < 1e-9
            lo, hi = boot(acc, 7331)
            bar.plot([lo, hi], [j, j], lw=2.4, color=color)
            bar.scatter(
                row.accuracy, j, marker=marker, s=55, color=color, edgecolor="white", lw=0.75, zorder=5
            )
            bar.text(0.659, j - 0.25, label, color=color, weight="bold", fontsize=9.4)
            bar.text(
                0.821,
                j - 0.25,
                f"{row.accuracy * 100:.2f}%",
                ha="right",
                weight="bold",
                color=color,
                fontsize=9.4,
            )
        # Annotate deer recall values cleanly inside the peach deer band
        by.text(0.055, 3.82, "0.0%", color=RED, weight="bold", fontsize=8.4, va="center")
        by.text(0.71, 3.92, "78.3%", color=BLUE, weight="bold", fontsize=8.2, ha="right", va="center")
        by.text(0.71, 4.30, "80.5%", color=TEAL, weight="bold", fontsize=8.2, ha="right", va="center")
        bar.set_xlim(0.657, 0.824)
        bar.set_ylim(2.58, -0.68)
        bar.grid(axis="x")
        bar.set_xticks([0.68, 0.72, 0.76, 0.8])
        bar.set_yticks([])
        bar.xaxis.set_major_formatter(PercentFormatter(1, 0))
        ax.set_xlabel("Random bars show 5-seed range & mean", fontsize=8.6, color=MUTED, labelpad=6)
        by.set_xlabel("Deer recall: 0% → 78.3% (rand.) → 80.5% (bal.)", fontsize=8.4, color=MUTED, labelpad=6)
        bar.set_xlabel("95% bootstrap intervals (n=2,000)", fontsize=8.6, color=MUTED, labelpad=6)
        for a in axes:
            a.tick_params(axis="x", labelsize=8.8, pad=6)
        handles = [
            Line2D([0], [0], color=c, marker=m, ls="none", label=l)
            for (_, _, l, c, m) in order
        ]
        fig.legend(
            handles=handles,
            loc="lower left",
            bbox_to_anchor=(0.038, 0.025),
            frameon=False,
            ncol=3,
            columnspacing=1.0,
            handletextpad=0.35,
            fontsize=9.2,
        )
        row = ved.loc[("Balanced", 8)]
        fig.text(
            0.968,
            0.050,
            f"Balanced − SVD: +{100 * row.delta_vs_fit8:.2f} pts [{100 * row.lo:.2f}, {100 * row.hi:.2f}]   ·   Random − SVD: +{100 * ved.loc[('Haar', 8), 'delta_vs_fit8']:.2f} pts",
            ha="right",
            fontsize=9.0,
            weight="bold",
            color=TEAL,
        )
        save(fig, "basis")


if __name__ == "__main__":
    controlled()
    natural()
    intervention()
