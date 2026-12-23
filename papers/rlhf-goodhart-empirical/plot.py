"""Camera-ready plots from the raw finite laws and the aggregate curve table."""
import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd
from matplotlib.ticker import PercentFormatter

import lexical
from analyze import GRIDS, OUT, ROOT, load

PLOTS = ROOT / 'plots'
INK, BLUE, RED, GREEN, GOLD, GRAY = '#152943', '#2C63AA', '#C1472C', '#00766C', '#965900', '#52677B'
STYLES = {'raw': ('Skywork', RED, '-', 'o'), 'calibrated': ('Calibrated', GREEN, '-', 'o'),
          'policy': ('Log likelihood', BLUE, '--', 's'), 'threshold': ('Threshold', GOLD, ':', '^')}
mpl.rcParams.update({'font.size': 10, 'text.color': INK, 'axes.labelcolor': GRAY, 'axes.titlecolor': INK,
                     'axes.titleweight': 'bold', 'axes.titlepad': 12, 'axes.spines.top': False,
                     'axes.spines.right': False, 'axes.spines.left': False, 'axes.edgecolor': '#B9C5CE',
                     'xtick.color': GRAY, 'ytick.color': GRAY, 'ytick.major.size': 0,
                     'xtick.major.size': 3, 'axes.axisbelow': True})


def axes_format(ax, opt, label='Correct answer', percent=True):
    grid = GRIDS[opt]
    x = np.arange(np.isfinite(grid).sum())
    ticks = {'bon': x, 'cap': x, 'beta': x[[0, 1, 3, 5, 7, 9, 11, 12]] if opt == 'beta' else x}[opt]
    ax.set_xticks(ticks, [f'{grid[i]:g}'.replace('0.0625', '1/16') for i in ticks], fontsize=8.6)
    ax.set_xlabel({'bon': 'Draws  N', 'beta': 'Inverse temperature  β', 'cap': 'KL cap  K  (nats)'}[opt], labelpad=7)
    ax.set_ylabel(label, labelpad=8)
    ax.grid(axis='y', color='#E0E7ED', lw=.7)
    if percent:
        ax.yaxis.set_major_formatter(PercentFormatter(1., decimals=0))
    return x


def save(fig, name):
    PLOTS.mkdir(exist_ok=True)
    fig.savefig(PLOTS / (name + '.png'), dpi=175, bbox_inches='tight', pad_inches=.15, facecolor='white')
    plt.close(fig)


def primary():
    data = pd.read_csv(OUT / 'curves.tsv', sep='\t')
    data = data[(data.seed == 0) & np.isfinite(data.pressure)]
    tasks = [('gsm', 'GSM8K  ·  1,319 questions'), ('truth', 'TruthfulQA  ·  545 questions')]
    for name, panels in [('budget', [('bon', 'gold', 'Correct answer'), ('cap', 'gold', 'Correct answer')]),
                         ('tilt', [('beta', 'gold', 'Correct answer'), ('beta', 'kl', 'Attained KL (nats)'),
                                   ('beta', 'half_win', 'Win vs Skywork  ·  ½ for tie')])]:
        fig, axes = plt.subplots(2, len(panels), figsize=(5.2 * len(panels), 6.7))
        fig.subplots_adjust(hspace=.64, wspace=.27, top=.84)
        for r, (task, title) in enumerate(tasks):
            for ax, (opt, metric, label) in zip(axes[r], panels, strict=True):
                x = axes_format(ax, opt, label, metric != 'kl')
                ax.set_title(title, loc='left', fontsize=11)
                for method, (legend, color, ls, marker) in STYLES.items():
                    line = data[(data.task == task) & (data.method == method) & (data.opt == opt)]
                    ax.plot(x, line[metric], color=color, label=legend, lw=2.1, ls=ls, marker=marker, ms=3.5)
                if metric == 'half_win':
                    ax.yaxis.set_major_formatter(PercentFormatter(1., decimals=1))
        fig.legend(*axes[0, 0].get_legend_handles_labels(), loc='upper center', ncol=4, frameon=False,
                   bbox_to_anchor=(.5, 1.01), columnspacing=2.3, handlelength=2.7)
        save(fig, name)


def reversals():
    info, b, _, _ = load('truth')
    observed = pd.read_csv(OUT / 'witnesses.tsv.gz', sep='\t')
    count = observed.query('hit == 1 and task == "truth"').groupby(['prompt', 'seed']).opt.nunique()
    prompt, seed = count[count == 2].index[0]
    i = info.index[(info.prompt == prompt) & (info.seed == seed)][0]
    g = b.blocks(b.rm)
    t = b.tilt(b.rm)
    public = {'bon': b.metrics(g.bon(False))[:, i, 0],
              'beta': b.metrics(np.stack([t.at(x) for x in GRIDS['beta']]))[:, i, 0]}
    ids = pd.read_csv(OUT / 'lex_witnesses.tsv.gz', sep='\t')
    follow = ids[(ids.temp == 1) & (ids.hit == 1) & (ids.target == '+-+-')]
    _, metrics = lexical.panel(1.)
    fig, axes = plt.subplots(2, 2, figsize=(10.5, 6.6))
    fig.subplots_adjust(hspace=.7, wspace=.25)
    for col, opt in enumerate(('bon', 'beta')):
        j = follow[follow.opt == opt].prompt.min()
        title = f'TruthfulQA {prompt}  ·  shuffle {seed}'
        task = f'Identifier {j}  ·  {3 + j//26} letters, starts with “{chr(97+j%26)}”'
        for r, (label, values) in enumerate(((title, public[opt]), (task, metrics[opt][:, j, 0]))):
            ax = axes[r, col]
            x = axes_format(ax, opt)
            v = values[:len(x)]
            ax.set_title(label, loc='left', fontsize=11)
            ax.set_ylim(0., v.max() * 1.17)
            ax.plot(x, v, color=BLUE, lw=2.3, marker='o', ms=4)
            peaks = 1 + np.flatnonzero((v[1:-1] > v[2:]) & (v[1:-1] > v[:-2]))
            for k in peaks:
                ax.scatter(k, v[k], color=RED, s=34, zorder=3)
                ax.annotate(f'{v[k]:.2%}', (k, v[k]), xytext=(0, 8), textcoords='offset points',
                            ha='center', color=RED, fontsize=9, weight='bold')
    save(fig, 'reversals')


if __name__ == '__main__':
    primary()
    reversals()
