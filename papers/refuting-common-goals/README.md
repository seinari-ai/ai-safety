# Refuting Common Goals Under Correlated Uncertainty: Exact Panel-Size Exponents

Standalone paper and Lean 4.33.0 formalization (`--trust=0`, 93 modules, 1,473 declarations, 1,060 theorems) proving how many evaluation rows are required to refute a fixed convex blend of $K$ candidate objectives under independent versus correlated prediction uncertainty.

- **Manuscript:** [PAPER.pdf](PAPER.pdf) · [PAPER.tex](PAPER.tex) · [PAPER.md](PAPER.md)
- **Prior art and primary citations:** [LITERATURE.md](LITERATURE.md)
- **Lean entry point and audit:** [RefutingCommonGoals.lean](RefutingCommonGoals.lean) · [Audit.lean](Audit.lean) · [run.sh](run.sh)

## Overview and main results

An evaluator compares an observed binary response probability $y_x \in [0,1]$ across a finite panel of conditions $x \in X$ against the predictions of $K$ candidate objectives, asking whether a single fixed blend $p \in \Delta_{K-1}$ explains every row within each row's uncertainty set.

1. **Independent rectangular uncertainty: finite Helly bound $K$ (`ObjectiveTransport.Intervals.rejection`, `signed_dual`).** When each objective's prediction on row $x$ varies independently within an interval $[a_x(g), b_x(g)]$ and the live probability varies in $[l_x, u_x]$, each row's feasible weight set is convex (intersection of two half-spaces). Consequently, whenever no fixed blend explains the full panel, a subpanel of **at most $K$ rows** already refutes every blend, witnessed by a dual certificate of at most $K$ signed inequalities.
2. **Correlated line-segment uncertainty for $K = 2$: exact leading constant (`ObjectiveTransport.Envelope.leading_constant`, `additive`, `counts`).** When each row's prediction vector varies along an affine line segment $[a_x, b_x] \subset [0,1]^K$ (modelling shared calibration uncertainty), feasible sets become complements of open bands and Helly's theorem fails: even for $K = 2$ objectives, refutation can require arbitrarily many rows. Let $W_K(\varepsilon)$ be the worst-case minimum number of rows needed to refute exact agreement over all finite panels where every blend $p \in \Delta_{K-1}$ misses at least one row by at least $\varepsilon > 0$ across its entire segment. For $K = 2$,
   $$\lim_{\varepsilon \to 0^+} \varepsilon \, W_2(\varepsilon) = \int_0^1 \frac{3/8}{\max(3/4,\, x,\, 1-x)}\,dx = \frac{1}{4} + \frac{3}{4}\ln\!\left(\frac{4}{3}\right) \approx 0.46576,$$
   with explicit non-asymptotic bounds $c_2 - 10\varepsilon \le \varepsilon W_2(\varepsilon) \le c_2 + 35\varepsilon$ for all $0 < \varepsilon \le 1/32$ (where $c_2 = \frac{1}{4} + \frac{3}{4}\ln(4/3)$).
3. **Three objectives ($K = 3$): unconditional CPZ incidence proof and sharp exponent $3/2$ (`ObjectiveTransport.Triple.cpz`, `sharp_exponent`).** For $K = 3$ objectives, indispensable rows correspond to point-line pairs $(p_i, \ell_i)$ in the triangle $\Delta_2$ avoiding other witness points by margin $\Omega(\varepsilon)$. We formalize an unconditional real-variable high-low proof of the general-dimension minimum-distance exponent `(dim + 2)/2` (`Triple.hyperplane`) without Fourier analysis—recovering Cohen–Pohoata–Zakharov (Invent. Math. 2025, Corollary 1.2) as `Triple.cpz`—and pair it with a probability-panel trace-grid construction to prove
   $$\lim_{\varepsilon \to 0^+} \frac{\ln W_3(\varepsilon)}{\ln(1/\varepsilon)} = \frac{3}{2}.$$
4. **Four objectives ($K = 4$): sharp exponent $2$ and general-$K$ lower bound (`ObjectiveTransport.Simplex.four_objectives`, `lower_exponent`).** For $K = 4$ objectives, indispensable rows yield 3D affine wedges in $\Delta_3$. Combining a discrete two-parameter slice projection (`ObjectiveProjection`), wedge orientation (`ObjectiveWedgeOrient`), and strip-masked terminal incidence bounds (`ObjectiveStripBound`, `ObjectiveWedgeUpper`), we prove
   $$\lim_{\varepsilon \to 0^+} \frac{\ln W_4(\varepsilon)}{\ln(1/\varepsilon)} = 2.$$
   For general $K = k+2 \ge 3$ objectives, a Cartesian-product trace-shell panel family (`ObjectiveSimplexFamily`, `ObjectiveSimplexLimit`) proves $\liminf_{\varepsilon \to 0^+} \ln W_K(\varepsilon) / \ln(1/\varepsilon) \ge K/2$.

## Proof map

| Layer | Key Lean modules | Role |
|---|---|---|
| Independent intervals & duality | `Pure.ObjectiveTransport`, `Pure.ObjectiveDual`, `Pure.ObjectiveRejection`, `Pure.ObjectiveIntervals` | LP/Farkas duality and Helly-size $K$ refutation under independent interval uncertainty |
| $K=2$ envelope & exact constant | `Pure.ObjectiveEnvelope`, `Pure.ObjectiveDensity`, `Pure.ObjectiveSpacing`, `Pure.ObjectivePacking`, `Pure.ObjectiveGap`, `Pure.ObjectiveSegmentBound`, `Pure.ObjectiveSegmentLimit` | Optimal density $\rho(x) = \frac{3/8}{\max(3/4, x, 1-x)}$, explicit upper/lower bounds, and $\varepsilon W_2(\varepsilon) \to \frac{1}{4}+\frac{3}{4}\ln(4/3)$ |
| Real-variable high-low & CPZ | `Pure.ObjectiveSampling`, `Pure.ObjectiveWave`, `Pure.ObjectiveDecay`, `Pure.ObjectiveHighLow`, `Pure.ObjectiveCascade*`, `Pure.ObjectiveBranch*`, `Pure.ObjectiveObstruction`, `Pure.ObjectiveCPZ` | Fourier-free 1D Sobolev high-low inequality, general-dimension minimum-distance theorem `hyperplane`, and planar CPZ corollary `cpz` |
| $K=3$ panel conversion & trace grid | `Pure.ObjectiveTriple`, `Pure.ObjectiveTripleUpper`, `Pure.ObjectiveTripleLower`, `Pure.ObjectiveTripleLimit`, `Pure.ObjectiveTraceGrid`, `Pure.ObjectiveTraceFamily`, `Pure.ObjectiveIncidence` | Bidirectional conversion between $\Delta_2$ probability panels and point-line configurations; sharp exponent $3/2$ |
| $K=4$ wedges & general-$K$ lower bound | `Pure.ObjectiveSimplex*`, `Pure.ObjectiveProjection`, `Pure.ObjectiveWedge*`, `Pure.ObjectiveSlice*`, `Pure.ObjectiveStripBound`, `Pure.ObjectiveTelescope`, `Pure.ObjectiveFour` | 3D affine wedge orientation, slice projection, strip-masked telescope (`four_objectives` = 2), and general lower bound $K/2$ (`lower_exponent`) |

## Assumptions and limits

- **Known population probabilities.** Each panel row specifies exact probabilities $y_x \in [0,1]$ and exact segment endpoints $a_x, b_x \in [0,1]^K$. Estimating those probabilities from finite behavioral samples introduces additional statistical cost beyond the deterministic panel size $W_K(\varepsilon)$.
- **Exact vs. $\varepsilon$-margin refutation.** The hypothesis requires every blend to miss some row of the full panel by at least $\varepsilon$ (`MarginAt`), while the subpanel is only required to refute *exact* agreement (`¬ FitsPanel`).
- **Higher dimensions ($K \ge 5$).** While the hyperplane minimum-distance theorem `Triple.hyperplane` holds in every ambient dimension $\ge 2$ and the lower-bound exponent $K/2$ (`Simplex.lower_exponent`) holds for every $K \ge 3$, the affine-wedge upper bound matching $W_K(\varepsilon) \le \varepsilon^{-K/2-o(1)}$ is proved here for $K \in \{2, 3, 4\}$; extending the wedge upper bound to $K \ge 5$ remains open.
- **Refutation does not identify the true objective.** Ruling out every fixed convex blend of a specified candidate set $\{1,\dots,K\}$ establishes only that the agent's behavior is incompatible with that candidate family, not what objective (if any) the agent optimizes.
- **Third-party dependencies.** The Lean formalization depends only on Lean 4.33.0 and pinned public Mathlib (`v4.33.0`, Apache-2.0, commit `db584cd6d46c92f209a44c0f1c829460d327499d`). No external datasets, weights, or proprietary libraries are used.

## Reproducing the verification

Prerequisites: `elan` / Lean `v4.33.0` (`lean-toolchain` pins `leanprover/lean4:v4.33.0`) and internet access on a fresh machine to fetch the pinned Mathlib cache.

```bash
./run.sh
```

`run.sh` fetches the pinned Mathlib cache if `.lake/packages` is absent, builds `Seinari`, `Pure`, and `RefutingCommonGoals` with `moreLeanArgs = ["--trust=0"]` enforced in `lakefile.toml`, and runs `lake env lean --trust=0 Audit.lean` to verify that every declaration across all 93 `Pure.*` modules (1,473 declarations, 1,060 theorems) depends solely on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
