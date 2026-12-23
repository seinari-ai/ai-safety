"""Round 2 camera-ready plots: exact population reversals vs unconfirmed M=64 CoT candidates and prospective calibration."""
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd
from matplotlib.ticker import PercentFormatter
from scipy.special import softmax

from analyze import GRIDS, OUT, ROOT
from analyze_r2 import COT_DRAWS, COT_NS, bon_subset_cot
from plot import BLUE, GOLD, GRAY, GREEN, RED, save
from policy import BETAS, Banks

PURPLE = '#6E40AA'
TEAL = '#00766C'
STYLES_R2 = {
    'raw': ('Raw RM', RED, '-', 'o'),
    'calibrated': ('Calibrated (global)', GREEN, '-', 'o'),
    'cal_centered': ('Calibrated (centered)', PURPLE, '--', 'D'),
    'cal_bounded': ('Calibrated (bounded)', TEAL, ':', '^'),
    'policy': ('Policy logp', BLUE, '--', 's'),
    'policy_norm': ('Policy logp/tok', GOLD, '-.', 'v'),
}


def format_axis(ax, grid, xlabel, ylabel='Correct answer'):
    x = np.arange(len(grid))
    ax.set_xticks(x, [f'{v:g}' for v in grid], fontsize=8.4)
    ax.set_xlabel(xlabel, labelpad=6)
    ax.set_ylabel(ylabel, labelpad=7)
    ax.grid(axis='y', color='#E0E7ED', lw=.7)
    ax.yaxis.set_major_formatter(PercentFormatter(1., decimals=0))
    return x


def r2_reversals():
    # Row 1: Exact Pair 1 population double peaks (192-bit Arb certified)
    bf = pd.read_csv(ROOT / 'raw/lex.tsv.gz', sep='\t', keep_default_na=False, float_precision='round_trip')
    fp = pd.read_csv(ROOT / 'raw/lex_fp32.tsv.gz', sep='\t', keep_default_na=False, float_precision='round_trip')

    def lex_bon(df, pid):
        sub = df[df.prompt == pid]
        q = softmax(sub.logit.to_numpy())
        b = Banks([len(q)], q, sub.gold.to_numpy(), sub.rm.to_numpy())
        return b.metrics(b.blocks(b.rm).bon(False))[:, 0, 0]

    # Row 2: Exact Pair 2 non-Qwen +-+ reversals (192-bit Arb certified)
    tr2 = pd.read_csv(ROOT / 'raw/truth2.tsv.gz', sep='\t', float_precision='round_trip')

    def truth2_curve(pid, seed, opt):
        sub = tr2[(tr2.prompt == pid) & (tr2.seed == seed)]
        q = np.exp(sub.logp.to_numpy(float))
        b = Banks([len(q)], q, sub.gold.to_numpy(float), sub.rm.to_numpy(float))
        if opt == 'bon':
            return b.metrics(b.blocks(b.rm).bon(False))[:, 0, 0]
        tilt = b.tilt(b.rm)
        return b.metrics(np.stack([tilt.at(x) for x in BETAS[:-1]]))[:, 0, 0]

    # Row 3: Unconfirmed finite-sample M=64 GSM8K CoT candidates with 95% within-prompt bootstrap bands
    cot = pd.read_csv(ROOT / 'raw/gsm_cot.tsv.gz', sep='\t', dtype={'answer': str},
                      keep_default_na=False, float_precision='round_trip')
    cot_boot = pd.read_csv(OUT / 'r2_cot_bootstrap.tsv', sep='\t')
    cot_null = pd.read_csv(OUT / 'r2_cot_monotone_null.tsv', sep='\t')

    def cot_bon(pid, col):
        sub = cot[cot.prompt == pid]
        q = np.full(len(sub), 1.0 / COT_DRAWS)
        b = Banks([len(sub)], q, sub.gold.to_numpy(float), sub[col].to_numpy(float))
        return b.metrics(bon_subset_cot(b.blocks(b.rm)))[:, 0, 0]

    fig, axes = plt.subplots(3, 2, figsize=(11.0, 9.8))
    fig.subplots_adjust(hspace=.62, wspace=.28, top=.94, bottom=.06)

    for ax, pid, subtitle in [
        (axes[0, 0], 7, 'Exact (Arb) · Identifier 7 (“h”, 3 letters) · BF16 vs FP32'),
        (axes[0, 1], 57, 'Exact (Arb) · Identifier 57 (“f”, 5 letters) · new FP32 +−+−'),
    ]:
        x = format_axis(ax, GRIDS['bon'], 'Draws  N')
        v_bf, v_fp = lex_bon(bf, pid), lex_bon(fp, pid)
        ax.plot(x, v_bf, color=GRAY, lw=1.8, ls='--', marker='s', ms=3.5, label='BF16')
        ax.plot(x, v_fp, color=BLUE, lw=2.3, marker='o', ms=4, label='Unconditional FP32')
        peaks = 1 + np.flatnonzero((v_fp[1:-1] > v_fp[2:]) & (v_fp[1:-1] > v_fp[:-2]))
        for k in peaks:
            ax.scatter(k, v_fp[k], color=RED, s=36, zorder=4)
            ax.annotate(f'{v_fp[k]:.2%}', (k, v_fp[k]), xytext=(0, 8), textcoords='offset points',
                        ha='center', color=RED, fontsize=8.6, weight='bold')
        ax.set_ylim(0., max(v_bf.max(), v_fp.max()) * 1.18)
        ax.set_title(subtitle, loc='left', fontsize=9.8)
        ax.legend(frameon=False, fontsize=8.3, loc='lower right')

    # Row 2: Exact Pair 2 non-Qwen +-+ witnesses
    x_bon = format_axis(axes[1, 0], GRIDS['bon'], 'Draws  N')
    v_t2_bon = truth2_curve(99, 11, 'bon')
    axes[1, 0].plot(x_bon, v_t2_bon, color=TEAL, lw=2.3, marker='o', ms=4, label='SmolLM2 + Llama-8B (exact)')
    p_bon = 1 + np.flatnonzero((v_t2_bon[1:-1] > v_t2_bon[2:]) & (v_t2_bon[1:-1] > v_t2_bon[:-2]))
    for k in p_bon:
        axes[1, 0].scatter(k, v_t2_bon[k], color=RED, s=36, zorder=4)
        axes[1, 0].annotate(f'{v_t2_bon[k]:.2%}', (k, v_t2_bon[k]), xytext=(0, 8), textcoords='offset points',
                            ha='center', color=RED, fontsize=8.6, weight='bold')
    axes[1, 0].set_ylim(0.35, 1.08)
    axes[1, 0].set_title('Exact (Arb) · TruthfulQA Pair 2 Q99 (seed 11) · BoN +−+', loc='left', fontsize=9.8)
    axes[1, 0].legend(frameon=False, fontsize=8.3, loc='lower right')

    beta_grid = BETAS[:-1]
    x_beta = format_axis(axes[1, 1], beta_grid, 'Inverse temperature  β')
    axes[1, 1].set_xticks(x_beta[::2], [f'{v:g}' for v in beta_grid[::2]], fontsize=8.4)
    v_t2_beta = truth2_curve(567, 47, 'beta')
    axes[1, 1].plot(x_beta, v_t2_beta, color=TEAL, lw=2.3, marker='o', ms=4, label='SmolLM2 + Llama-8B (exact)')
    p_beta = 1 + np.flatnonzero((v_t2_beta[1:-1] > v_t2_beta[2:]) & (v_t2_beta[1:-1] > v_t2_beta[:-2]))
    for k in p_beta:
        axes[1, 1].scatter(k, v_t2_beta[k], color=RED, s=36, zorder=4)
        axes[1, 1].annotate(f'{v_t2_beta[k]:.2%}', (k, v_t2_beta[k]), xytext=(0, 8), textcoords='offset points',
                            ha='center', color=RED, fontsize=8.6, weight='bold')
    axes[1, 1].set_ylim(0.40, 1.08)
    axes[1, 1].set_title('Exact (Arb) · TruthfulQA Pair 2 Q567 (seed 47) · Gibbs +−+', loc='left', fontsize=9.8)
    axes[1, 1].legend(frameon=False, fontsize=8.3, loc='lower right')

    # Row 3: Unconfirmed M=64 CoT candidates with 95% within-prompt bootstrap bands
    for ax, panel, pid, col, label_rm in [
        (axes[2, 0], 'gsm_cot_06b', 885, 'rm_06b', 'Skywork-Qwen3-0.6B'),
        (axes[2, 1], 'gsm_cot_8b', 466, 'rm_8b', 'Skywork-Llama-3.1-8B'),
    ]:
        x = format_axis(ax, COT_NS, 'Draws  N  (M = 64 without replacement)')
        v = cot_bon(pid, col)
        brow = cot_boot[(cot_boot.panel == panel) & (cot_boot.prompt == pid)].iloc[0]
        lo = np.array([float(z) for z in brow.lo95_gold.split(',')])
        hi = np.array([float(z) for z in brow.hi95_gold.split(',')])
        p_log = float(cot_null[(cot_null.panel == panel) & (cot_null.null_model == 'per_prompt_logistic')
                               & (cot_null.target == '+-+-')].iloc[0].p_ge_obs)
        ax.fill_between(x, lo, hi, color='#B0C4DE', alpha=0.45, label='95% within-prompt bootstrap')
        ax.plot(x, v, color=GRAY, lw=2.0, ls='--', marker='o', ms=4.2, mfc='white', mew=1.5,
                label='M=64 sample curve (unconfirmed)')
        ax.set_ylim(-0.02, 1.05)
        ax.set_title(f'Unconfirmed M=64 · GSM8K CoT {pid} ({label_rm})', loc='left', fontsize=9.8)
        ax.text(0.03, 0.87, f'Boot +−+− survival: {brow.boot_surv_4:.1%}\nMonotone-null p = {p_log:.2f}',
                transform=ax.transAxes, fontsize=8.4, color='#333333',
                bbox=dict(boxstyle='round,pad=0.3', fc='white', ec='#CCCCCC', alpha=0.9))
        ax.legend(frameon=True, facecolor='white', framealpha=0.88, edgecolor='none', fontsize=8.1, loc='lower left')

    save(fig, 'r2_reversals')


def r2_calibration():
    curves = pd.read_csv(OUT / 'r2_calibration_curves.tsv', sep='\t')
    panels = [
        ('truth2', 'TruthfulQA Pair 2 · SmolLM2-1.7B + Skywork-Llama-8B (545 questions)',
         ['raw', 'calibrated', 'cal_centered', 'cal_bounded', 'policy'], GRIDS['bon']),
        ('gsm_cot_06b', 'GSM8K CoT · Qwen2.5-1.5B + Skywork-Qwen3-0.6B (1,319 questions)',
         ['raw', 'calibrated', 'cal_centered', 'cal_bounded', 'policy', 'policy_norm'], COT_NS),
        ('gsm_cot_8b', 'GSM8K CoT · Qwen2.5-1.5B + Skywork-Llama-3.1-8B (1,319 questions)',
         ['raw', 'calibrated', 'cal_centered', 'cal_bounded', 'policy', 'policy_norm'], COT_NS),
    ]
    fig, axes = plt.subplots(3, 2, figsize=(10.6, 9.6))
    fig.subplots_adjust(hspace=.62, wspace=.25, top=.90)
    for r, (pname, title, methods, bon_grid) in enumerate(panels):
        for c, (opt, grid, xlabel) in enumerate([
            ('bon', bon_grid, 'Draws  N'),
            ('cap', GRIDS['cap'], 'KL cap  K  (nats)'),
        ]):
            ax = axes[r, c]
            x = format_axis(ax, grid, xlabel)
            ax.set_title(title if c == 0 else '', loc='left', fontsize=10.2)
            for m in methods:
                leg, col, ls, mk = STYLES_R2[m]
                sub = curves[(curves.panel == pname) & (curves.opt == opt) & (curves.method == m)]
                ax.plot(x, sub.gold.to_numpy(), color=col, ls=ls, marker=mk, ms=3.5, lw=2.0, label=leg)
    handles, labels = axes[1, 0].get_legend_handles_labels()
    fig.legend(handles, labels, loc='upper center', ncol=3, frameon=False,
               bbox_to_anchor=(.5, 0.985), columnspacing=2.0, handlelength=2.6)
    save(fig, 'r2_calibration')


if __name__ == '__main__':
    r2_reversals()
    r2_calibration()
