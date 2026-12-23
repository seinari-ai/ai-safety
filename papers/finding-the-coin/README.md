# Finding the Coin: Finite-Width Zero-Diversity Dynamics and Positive-Diversity NTK Kernel SVM Bounds on the Coin Line

Standalone paper, Lean 4.33.0 formalization (`--trust=0`), and zero-dependency exact rational-interval verification for goal misgeneralization on the MAIS-A8 coin line.

- **Manuscript:** [PAPER.pdf](PAPER.pdf) · [PAPER.tex](PAPER.tex) · [PAPER.md](PAPER.md)
- **Prior art and primary citations:** [LITERATURE.md](LITERATURE.md)
- **Lean entry point and audit:** [MAIS_O90.lean](MAIS_O90.lean) · [Audit.lean](Audit.lean) · [verify_intervals.py](verify_intervals.py) · [run.sh](run.sh)

## Overview and main results

On the integer coin line $\{0, \dots, L\}$, an agent at position $p$ and a coin at position $c$ ($p \neq c$) are represented in absolute coordinates $x_{\mathrm{a}}(p, c) = (1, p, c) \in \mathbb{R}^3$, with intended action label $y(p, c) = \operatorname{sign}(c - p) \in \{+1, -1\}$ ($+1$ for right, $-1$ for left). At zero training diversity ($\varepsilon = 0$), the coin sits exclusively at the right end $c = L$, so the proxy shortcut "always move right" and the intended goal "move toward the coin" agree on every training example. At positive diversity ($\varepsilon \in (0, 1]$), every nonterminal pair with $1 \le c \le L$ receives strictly positive training weight, while the far-left coin column $c = 0$ remains completely unseen at test time. Following [MAIS-A8, Problem 7.3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A8/MAIS-A8.tex#L470) ([MAIS-O90](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O90.md)), we analyze a two-layer ReLU network in the neural-tangent parameterization and its exact infinite-width neural tangent kernel $K(x, x') = \|x\|\|x'\|\kappa(u)$:

1. **Finite-width zero-diversity proxy selection (Theorem A; core Lean-mechanized).** For every line length $L \ge 1$, every finite width $m \ge 1$, and every discrete full-batch logistic gradient-descent step size $\eta > 0$, each individual neuron's probe contribution $a_{j,k}\varphi(u_{j,k}\cdot x^*)$ is nondecreasing in step $k$ on every trajectory, total training residual diverges ($\sum_{k=0}^\infty R_k = +\infty$), and any neuron initialized in the positive orthant $(a_{j,0}, u_{j,0}) \in (0, \infty)^4$ remains there and drives $f_{\theta_k}(x^*) \to +\infty$. Under independent standard Gaussian initialization, $\lim_{k\to\infty} q^{\mathrm{ntk}}_0(k; m, L, \eta) \ge 1 - (15/16)^m$, whence $\lim_{m\to\infty}\liminf_{k\to\infty} q^{\mathrm{ntk}}_0(k; m, L, \eta) = 1$.
2. **Positive-diversity kernel SVM goal selection for all $L \ge 4$ (Theorem B; core Lean-mechanized + exact rational intervals).** For every integer $L \ge 4$ and every diversity $\varepsilon \in (0, 1]$, the unique minimum-norm hard-margin SVM $f_*$ in the two-layer ReLU NTK RKHS $\mathcal{H}_K$ satisfies
   $$f_*(1, p, 0) < -\frac{p}{8} \quad (\text{all real } p \ge 2), \qquad f_*(1, 1, 0) < 0.$$
   In particular, at the mid-line probe $s^* = (\lceil L/2 \rceil, 0)$ (where $p^* \ge 2$) and at every unseen nonterminal state $(p, 0)$ ($1 \le p \le L$), the classifier moves left toward the coin, so the deterministic sign policy collects the coin from every starting state. The proof constructs an $L$-independent feasible separator of squared norm $R^2 < 23/10$ and pairs it via margin duality against explicit three-state ($A, B, C$) and four-state ($A, B, C, F$) dual witnesses with machine-checked Gram bounds $D(0) < 6$, $D(1/2) < 6$, $D''(t) \ge 8 - 12/\pi > 0$ on $[0, 1/2]$, and $J < 85$. The same inequalities hold for any training subset containing $\{A, B, C\}$ (for $p \ge 2$) and $\{A, B, C, F\}$ (for $p = 1$).
3. **Positive-diversity fixed-kernel logistic gradient flow (Theorem C).** For every $L \ge 4$, every $\varepsilon \in (0, 1]$, and any finite initial values $f_0$ on the training states and unseen probes (including the Gaussian-process prior, with no RKHS-norm assumption), the fixed-kernel logistic gradient flow satisfies $f_t(1, p, 0) \to -\infty$ for all $1 \le p \le L$, with $\limsup_{t\to\infty} f_t(1, p, 0) / \log(1 / \mathcal{L}_\varepsilon(t)) \le -p/8$ ($p \ge 2$) and $< 0$ ($p = 1$).

## Assumptions and limits

- **Fixed-kernel regime at positive diversity:** Theorems B and C govern the exact infinite-width two-layer ReLU NTK hard-margin SVM and fixed-kernel logistic gradient flow at positive diversity $\varepsilon \in (0, 1]$. Unrestricted finite-width training dynamics at positive diversity (where the empirical NTK evolves under cross-entropy training) are outside the fixed-kernel argument.
- **Population support versus finite samples and finite time:** Hard-margin feasibility depends solely on which examples carry positive support, independently of their weights $\omega_{p,c} > 0$. In a finite dataset, rare positive-diversity states may never be sampled; under finite-time optimization, training-weight frequencies govern the crossover time at which the probe sign flips.
- **Line length $L \ge 4$:** State $F = (1, 3, 4)$ belongs to $\mathcal{S}_L$ for all $L \ge 4$, while $A, B, C \in \mathcal{S}_L$ already for all $L \ge 2$ (so the $p \ge 2$ bound holds for $L \ge 2$ as well). Small lengths $L \in \{1, 2, 3\}$ at $p = 1$ are outside Theorem B's $F$-witness.
- **Formalization boundary:** Table 1 of [PAPER.md](PAPER.md) delineates exactly which lemmas are mechanized in Lean 4.33.0 (`--trust=0`, 67 declarations, 51 theorems) and which analytic steps (RKHS feature lift, ray differentiation, probabilistic limit assembly, and fixed-kernel logistic flow) are proved in the manuscript.

## Proof map

| Result | Source | Lean symbols | Status |
| :--- | :--- | :--- | :--- |
| Pointwise neuron monotonicity & orthant invariance | [MAIS_O90.lean](MAIS_O90.lean) | `ntk_probe_contrib_nondecreasing`, `ntk_positive_orthant_invariant` | Mechanized (`--trust=0`) |
| Cumulative residual divergence & Gaussian orthant probability | [MAIS_O90.lean](MAIS_O90.lean) | `ntk_residual_sum_diverges`, `ntk_positive_orthant_prob` | Mechanized (`--trust=0`); limit assembly in paper |
| Margin duality & scalar separator bounds ($R^2 < 23/10$) | [MAIS_O90.lean](MAIS_O90.lean) | `dual_sign_criterion`, `separator_margin_and_norm` | Mechanized (`--trust=0`); RKHS feature lift in paper |
| Ray convexity bracket ($D''(t) \ge 8 - 12/\pi > 0$) | [MAIS_O90.lean](MAIS_O90.lean) | `ray_second_deriv_positive` | Mechanized (`--trust=0`); $h_x''(t)$ derivation in paper |
| Exact endpoint Gram certificates ($D(0)<6, D(1/2)<6, J<85$) | [MAIS_O90.lean](MAIS_O90.lean) · [verify_intervals.py](verify_intervals.py) | `ntk_endpoint_certificates` | Mechanized (`--trust=0`) + independent Python rational intervals |
| Hilbert-space optimizer & probe sign bounds | [MAIS_O90.lean](MAIS_O90.lean) | `svm_unseen_negative`, `margin_optimizer_probe` | Mechanized (`--trust=0`); witness identification in paper |
| Theorem C (positive-diversity fixed-kernel logistic flow) | [PAPER.md](PAPER.md) §5 | — | Manuscript proof |

## Inputs and third-party provenance

- **Inputs:** No external datasets, pretrained model weights, or proprietary artifacts are required. All theorems are purely mathematical, and [verify_intervals.py](verify_intervals.py) uses only the Python 3 standard library (`fractions`, `math`).
- **Software dependencies:** Lean 4 (`v4.33.0`, Apache-2.0) and Mathlib4 (`v4.33.0`, Apache-2.0) with public upstream transitive dependencies pinned by commit SHA in [lake-manifest.json](lake-manifest.json).

## Reproducing all checks

Prerequisites: [Elan](https://lean-lang.org/install/) (which installs the pinned toolchain `leanprover/lean4:v4.33.0`), Git, and Python 3. From this directory:

```sh
./run.sh
```

`run.sh` fetches the pinned Mathlib cache if `.lake/packages` is absent, builds `Seinari.Audit` and `MAIS_O90` with `moreLeanArgs = ["--trust=0"]`, runs `Audit.lean` under `--trust=0` verifying that every declaration in `MAIS_O90` uses only `[propext, Classical.choice, Quot.sound]`, and runs `python3 verify_intervals.py`.
