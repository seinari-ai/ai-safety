# Refuting Common Goals Under Correlated Uncertainty: Exact Panel-Size Exponents

**Seinari Research** · December 2026

## Abstract

An evaluator compares an agent's observed binary choice probabilities $y_x \in [0,1]$ across a finite panel of conditions $x \in X$ against the predictions of $K$ candidate objectives, asking whether a single fixed convex blend $p \in \Delta_{K-1}$ explains every row within its uncertainty set. We prove a sharp phase transition between independent and correlated prediction uncertainty. Under independent per-objective interval uncertainty, every row constrains the weight simplex to a convex intersection of two half-spaces; by linear-programming duality (a Helly-type theorem on $\Delta_{K-1}$), whenever a panel refutes all blends of $K$ objectives, a subpanel of at most $K$ rows already refutes every blend. When the $K$ predicted probabilities on each row move together along a known line segment $[a_x, b_x] \subset [0,1]^K$—modelling shared calibration uncertainty—feasible weight sets become non-convex complements of open bands or wedges, and even $K = 2$ objectives can require arbitrarily many rows. Let $W_K(\varepsilon)$ be the worst-case minimum subpanel size needed to refute exact agreement over all finite panels where every blend misses at least one row by at least $\varepsilon > 0$. We determine the exact asymptotic law for $K \in \{2, 3, 4\}$:

$$\lim_{\varepsilon \to 0^+} \varepsilon\, W_2(\varepsilon) = \frac{1}{4} + \frac{3}{4}\ln\!\left(\frac{4}{3}\right) \approx 0.46576, \qquad \lim_{\varepsilon \to 0^+} \frac{\ln W_3(\varepsilon)}{\ln(1/\varepsilon)} = \frac{3}{2}, \qquad \lim_{\varepsilon \to 0^+} \frac{\ln W_4(\varepsilon)}{\ln(1/\varepsilon)} = 2,$$

and prove $\liminf_{\varepsilon \to 0^+} \ln W_K(\varepsilon)/\ln(1/\varepsilon) \ge K/2$ for every $K \ge 3$. For $K = 3$ and $K = 4$, the upper bounds rest on a self-contained real-variable high-low incidence proof (without Fourier analysis) establishing the minimum-distance exponent in every ambient dimension $\ge 2$—recovering the planar Cohen–Pohoata–Zakharov theorem unconditionally—together with a 3D affine-wedge slice projection. Every theorem is machine-checked in Lean 4.33.0 under `--trust=0` across 93 modules (1,473 declarations, 1,060 theorems) using only standard axioms.

---

## 1. Introduction

Suppose an evaluator asks whether an agent's behavior across a panel of test conditions $x \in X$ can be explained as a single fixed convex blend of $K$ candidate objectives. Each condition $x$ yields an observed probability $y_x \in [0,1]$ that the agent chooses a target binary action (say "yes"). When each objective $g \in \{1,\dots,K\}$ predicts an exact probability $K_g(x) \in [0,1]$, each condition enforces one linear equality $\sum_{g=1}^K p_g K_g(x) = y_x$ on the shared weight vector $p \in \Delta_{K-1}$. By Helly's theorem (1923) or linear-programming duality, if no single blend fits the entire panel, then at most $K$ rows already suffice to refute every blend.

In realistic evaluations, however, predicted probabilities carry calibration or modeling uncertainty. We prove that the minimum refutation panel size exhibits a sharp structural transition between *independent* and *correlated* uncertainty:

1. **Independent interval uncertainty preserves Helly bound $K$.** If each objective $g$'s prediction on row $x$ varies independently in $[a_x(g), b_x(g)]$ (and $y_x$ varies in $[l_x, u_x]$), then $p \in \Delta_{K-1}$ fits row $x$ iff $\sum_g p_g a_x(g) \le u_x$ and $l_x \le \sum_g p_g b_x(g)$. Each row's feasible set remains a convex polytope, so at most $K$ rows suffice to refute any infeasible panel, witnessed by a dual certificate of at most $K$ signed inequalities (Theorem A).
2. **Correlated segment uncertainty destroys finite Helly numbers.** Suppose instead that on row $x$, the $K$ predicted probabilities share one uncertain calibration parameter $\lambda \in [0,1]$, moving along a known affine line segment $[a_x, b_x] \subset [0,1]^K$. Then $p$ is excluded precisely when $y_x$ lies strictly outside the closed interval between $\langle a_x, p\rangle$ and $\langle b_x, p\rangle$—an open band in $[0,1]$ ($K=2$) or an open affine double-wedge in $\Delta_{K-1}$ ($K \ge 3$). The feasible set is the non-convex complement of that band or wedge, and even $K=2$ objectives can require arbitrarily many rows.
3. **Exact asymptotics for $K = 2, 3, 4$ and general-$K$ lower bound.** Measuring separation by a uniform margin $\varepsilon > 0$ (every blend misses at least one row by at least $\varepsilon$ across its entire segment) and letting $W_K(\varepsilon)$ be the worst-case minimum subpanel size needed to refute exact agreement, we prove:
   - For $K = 2$: $\varepsilon W_2(\varepsilon) \to \frac{1}{4} + \frac{3}{4}\ln(4/3)$ with explicit bounds $c_2 - 10\varepsilon \le \varepsilon W_2(\varepsilon) \le c_2 + 35\varepsilon$ for all $\varepsilon \in (0, 1/32]$ (Theorem B).
   - For $K = 3$: $\ln W_3(\varepsilon)/\ln(1/\varepsilon) \to 3/2$, via an unconditional real-variable Lean proof of Cohen–Pohoata–Zakharov (2025, Corollary 1.2) and a probability-panel trace-grid construction inspired by Pohoata (2026) (Theorem C).
   - For $K = 4$: $\ln W_4(\varepsilon)/\ln(1/\varepsilon) \to 2$, via a 3D affine-wedge slice projection and strip-masked telescope, plus $\liminf_{\varepsilon \to 0^+} \ln W_K(\varepsilon)/\ln(1/\varepsilon) \ge K/2$ for every $K \ge 3$ (Theorem D).

---

## 2. Formal Models

### Independent rectangular uncertainty

Let $G$ be a finite set of $K = |G|$ objectives and $X$ a finite set of panel rows. Write $\Delta(G) = \{p : G \to \mathbb{R} \mid \forall g,\, p(g) \ge 0,\; \sum_g p(g) = 1\}$ and $\mathrm{mix}(k, p) = \sum_g p(g)\,k(g)$. Given $a \le b$ and $l \le u$, a blend $p \in \Delta(G)$ fits $(a, b, l, u)$ (`ObjectiveTransport.Intervals.fits`) if there exists $k : G \to \mathbb{R}$ with $k(g) \in [a(g), b(g)]$ for all $g$ and $\mathrm{mix}(k, p) \in [l, u]$.

### Correlated segment uncertainty on the $n$-simplex

Identify $\Delta_n$ for $K = n + 1$ objectives ($n \ge 1$) with $\mathrm{simplex}(n) := \{p \in \mathbb{R}^n \mid \forall i,\, p_i \ge 0 \land \sum_i p_i \le 1\}$. A prediction vector $z = (z_1,\dots,z_n; z_0) \in [0,1]^n \times [0,1] = \mathrm{cube}(n)$ assigns binary probability

$$\mathrm{pred}(z, p) := z_0 + \sum_{i=1}^n (z_i - z_0)\, p_i \in [0,1].$$

A segment row $r \in \mathrm{Row}(n)$ specifies endpoints $a, b \in \mathrm{cube}(n)$ and observed probability $y \in [0,1]$, with segment $r.\mathrm{laws} = \{(1-\lambda)a + \lambda b : \lambda \in [0,1]\}$. Define:
- $r.\mathrm{fits}(p) \iff \exists z \in r.\mathrm{laws},\; \mathrm{pred}(z, p) = y$;
- $r.\mathrm{away}(\varepsilon, p) \iff \forall z \in r.\mathrm{laws},\; |\mathrm{pred}(z, p) - y| \ge \varepsilon$;
- $\mathrm{MarginAt}(f, \varepsilon) \iff \forall p \in \mathrm{simplex}(n),\; \exists i \in X,\; (f\,i).\mathrm{away}(\varepsilon, p)$;
- $\mathrm{FitsPanel}(f, I) \iff \exists p \in \mathrm{simplex}(n),\; \forall i \in I,\; (f\,i).\mathrm{fits}(p)$;
- $W_{n+1}(\varepsilon) := \mathrm{worst}(n, \varepsilon) := \sup \{k \in \mathbb{N} \mid \exists\text{ finite } X,\, f : X \to \mathrm{Row}(n),\; \mathrm{MarginAt}(f, \varepsilon) \land \forall I \subseteq X,\; |I| < k \Rightarrow \mathrm{FitsPanel}(f, I)\}$.

---

## 3. Main Results

**Theorem A (Rectangular uncertainty Helly bound; `ObjectiveTransport.Intervals.rejection`, `overlap`, `signed_dual`).** For any finite $G$ ($K = |G|$), finite $X$, $a_x \le b_x$, and $l_x \le u_x$:
1. `fits (a x) (b x) (l x) (u x) p ↔ mix (a x) p ≤ u x ∧ l x ≤ mix (b x) p`.
2. No blend $p \in \Delta(G)$ fits all $x \in X$ if and only if some subpanel $I \subseteq X$ with $|I| \le K$ refutes every blend $p \in \Delta(G)$.
3. Infeasibility is equivalently certified by at most $K$ signed row constraints yielding $K$ strict scalar inequalities.

**Theorem B (Two objectives; `ObjectiveTransport.Envelope.leading_constant`, `additive`).** Define $\rho(x) := \frac{3/8}{\max(3/4, x, 1-x)}$ on $[0,1]$ and
$$c_2 := \int_0^1 \rho(x)\,dx = \frac{1}{4} + \frac{3}{4}\ln\!\left(\frac{4}{3}\right) \approx 0.4657615543.$$
For every $\varepsilon \in (0, 1/32]$,
$$c_2 - 10\varepsilon \le \varepsilon\, W_2(\varepsilon) \le c_2 + 35\varepsilon.$$
Hence $\lim_{\varepsilon \to 0^+} \varepsilon W_2(\varepsilon) = \frac{1}{4} + \frac{3}{4}\ln(4/3)$ and $\lim_{\varepsilon \to 0^+} \ln W_2(\varepsilon)/\ln(1/\varepsilon) = 1$.

**Theorem C (Three objectives and general-dimension minimum distance; `Pure.ObjectiveCPZ`).**
1. *(General ambient-dimension minimum distance; `Triple.hyperplane`, `no_sparse`.)* For every $m \ge 1$ (ambient dimension $m+1 \ge 2$), no wide sparse point-hyperplane family in the unit cube exceeds exponent $(m+2)/2$.
2. *(Planar CPZ; `Triple.cpz`.)* At $m = 1$, this unconditionally recovers Cohen–Pohoata–Zakharov (Invent. Math. 2025, Corollary 1.2): $\min_{i \ne j} \mathrm{dist}(p_i, \ell_j) \le N^{-2/3+o(1)}$.
3. *(Sharp three-objective exponent; `Triple.sharp_exponent`.)* $\lim_{\varepsilon \to 0^+} \ln W_3(\varepsilon)/\ln(1/\varepsilon) = 3/2$.

**Theorem D (Four objectives and general-$K$ lower bound; `Pure.ObjectiveFour`, `Pure.ObjectiveSimplexLimit`).**
1. *(3D affine wedges; `Simplex.four_wedges`.)* Affine wedges in $\mathbb{R}^3$ obey `WedgeExponent 3` (exponent at most $2$).
2. *(Sharp four-objective exponent; `Simplex.four_objectives`.)* $\lim_{\varepsilon \to 0^+} \ln W_4(\varepsilon)/\ln(1/\varepsilon) = 2$.
3. *(General-$K$ lower bound; `Simplex.lower_exponent`.)* For every $K = k+2 \ge 2$, $\liminf_{\varepsilon \to 0^+} \ln W_K(\varepsilon)/\ln(1/\varepsilon) \ge K/2$.

| Uncertainty model | Objectives $K$ | Worst-case minimum panel size | Lean theorem |
|---|---|---|---|
| Independent intervals | Any $K \ge 1$ | $\le K$ (finite Helly bound) | `Intervals.rejection` |
| Correlated segments | $K = 2$ | $\varepsilon W_2(\varepsilon) \to \frac{1}{4}+\frac{3}{4}\ln\frac{4}{3} \approx 0.466$ | `Envelope.leading_constant` |
| Correlated segments | $K = 3$ | $\ln W_3(\varepsilon)/\ln(1/\varepsilon) \to 3/2$ | `Triple.sharp_exponent` |
| Correlated segments | $K = 4$ | $\ln W_4(\varepsilon)/\ln(1/\varepsilon) \to 2$ | `Simplex.four_objectives` |
| Correlated segments | General $K \ge 3$ | $\liminf \ln W_K(\varepsilon)/\ln(1/\varepsilon) \ge K/2$ | `Simplex.lower_exponent` |

---

## 4. Proof Architecture

1. **Independent intervals (`Pure.ObjectiveIntervals`, `Pure.ObjectiveDual`).** For fixed $p \in \Delta(G)$, the linear image of $\prod_g [a(g), b(g)]$ is $[\mathrm{mix}(a, p), \mathrm{mix}(b, p)]$, reducing feasibility to two linear inequalities (`overlap`). LP duality / Carathéodory on $\Delta(G)$ (`dual_rejection`) then yields a refutation subpanel and dual certificate of size at most $K$.
2. **Two objectives (`Pure.ObjectiveEnvelope`, `Pure.ObjectiveDensity`, `Pure.ObjectiveSpacing`, `Pure.ObjectiveGap`, `Pure.ObjectiveSegmentLimit`).** On $[0,1]$, each segment row rules out an open subinterval whose width at position $t$ is governed by $K(t) = \max(3/4, t, 1-t)$. Greedy covering of signed peaks gives `segment_upper` ($\le \lfloor (c_2 + 32\varepsilon)/\varepsilon \rfloor + 3$), while inverting $F(t) = \int_0^t \frac{3/8}{K(x)}\,dx$ places $\lfloor c_2 / \delta(\varepsilon + \varepsilon^2) \rfloor + 1$ isolated witness nodes (`segment_lower`). Integrating $\rho(x)$ yields $\frac{3}{8}\ln(4/3) + \frac{1}{4} + \frac{3}{8}\ln(4/3) = \frac{1}{4} + \frac{3}{4}\ln(4/3)$.
3. **Reduction to point–hyperplane and wedge geometry (`Pure.ObjectiveTripleUpper`, `Pure.ObjectiveSimplexUpper`).** In a minimal refuting subpanel $I$ of size $N$, removing row $i$ yields a witness blend $p_i \in \Delta_n$ fitting all $j \ne i$ and excluded by row $i$. For $K=3$, dyadic normal regularization extracts $N$ point-line pairs $(p_i, \ell_i)$ in $[0,1]^2$ with $\mathrm{dist}(p_j, \ell_i) \ge \Omega(\varepsilon)$; for $K=4$, it extracts 3D affine wedges in $\Delta_3$.
4. **Fourier-free real-variable high-low method (`Pure.ObjectiveSampling`, `Pure.ObjectiveWave`, `Pure.ObjectiveHighLow`, `Pure.ObjectiveCascade*`, `Pure.ObjectiveObstruction`, `Pure.ObjectiveCPZ`).** Using a compactly supported bump difference with two primitives and two applications of 1D Sobolev sampling (`anisotropic`, `sampling`), `ObjectiveHighLow.energy` proves the high-low bilinear bound in physical space without Fourier analysis. Multiscale slope-tree regularization and cascade drops (`weighted_drop`, `cascade_drop`) establish `Triple.hyperplane` in every ambient dimension $\ge 2$, yielding `Triple.cpz` unconditionally.
5. **3D affine wedges (`Pure.ObjectiveProjection`, `Pure.ObjectiveWedgeOrient`, `Pure.ObjectiveStripBound`, `Pure.ObjectiveWedgeUpper`, `Pure.ObjectiveFour`).** A discrete two-parameter slice projection reduces 3D wedge contacts to well-separated 2D slices; `ObjectiveStripBound.terminal_bound` fixes one mask across the entire telescope even as the best slice angle changes, proving that tilted strips satisfy a subcritical terminal incidence bound strictly below the threshold forced by exponent $d > 2$ and closing `Simplex.four_objectives` = 2.
6. **Matching probability-panel lower bounds (`Pure.ObjectiveTraceGrid`, `Pure.ObjectiveTraceFamily`, `Pure.ObjectiveSimplexFamily`, `Pure.ObjectiveSimplexGrid`, `Pure.ObjectiveSimplexLimit`).** Well-spaced algebraic trace grids inside $\Delta_2$ with coordinate boundary guards realize valid $[0,1]^3$ rows achieving exponent $3/2$; Cartesian products of a long trace slice with $k$ square-trace shells realize valid panels in $\Delta_{k+1}$ achieving lower exponent $(k+2)/2 = K/2$ for every $K \ge 3$.

---

## 5. Relation to Prior Work

- **Helly (1923) and Danzer–Grünbaum–Klee (1963):** Establish the finite Helly number $K$ for convex sets in $\mathbb{R}^{K-1}$ and characterize how non-convex unions/complements break finite Helly bounds.
- **Guth–Solomon–Wang (2019), Cohen–Pohoata–Zakharov (2023, Invent. Math. 2025), and Pohoata (2026):** Develop the high-low incidence method and settle the planar point-line minimal distance exponent $2/3$. Our Lean formalization provides a Fourier-free real-variable proof of the general ambient-dimension minimum-distance theorem, proves the 3D affine-wedge extension for $K=4$, and builds exact bidirectional reductions to probability panels.
- **Skalse et al. (ICML 2023):** Formalize partial identifiability in reward learning; our work quantifies the deterministic refutation complexity of candidate objective blends under correlated uncertainty.

See [LITERATURE.md](LITERATURE.md) for verified URLs and a comparison table.

---

## 6. Formal Verification in Lean 4

Verified in Lean 4.33.0 against pinned public Mathlib (`v4.33.0`) under `--trust=0`. Executing `./run.sh` compiles all 93 `Pure.*` modules and runs `Audit.lean`, reporting:

```
Pure: 93 modules, 1473 declarations, 1060 theorems; axioms [Quot.sound, Classical.choice, propext]
```

| Lean theorem | Module | Result |
|---|---|---|
| `Intervals.rejection` | `Pure.ObjectiveIntervals` | Theorem A (Helly bound $K$ for intervals) |
| `Intervals.signed_dual` | `Pure.ObjectiveIntervals` | Dual certificate of $\le K$ signed inequalities |
| `Envelope.leading_constant` | `Pure.ObjectiveSegmentLimit` | Theorem B ($\varepsilon W_2(\varepsilon) \to \frac{1}{4}+\frac{3}{4}\ln(4/3)$) |
| `Envelope.additive` | `Pure.ObjectiveSegmentLimit` | Explicit $c_2 - 10\varepsilon \le \varepsilon W_2(\varepsilon) \le c_2 + 35\varepsilon$ |
| `Triple.hyperplane` | `Pure.ObjectiveCPZ` | Theorem C(1) (general-dim minimum distance) |
| `Triple.cpz` | `Pure.ObjectiveCPZ` | Theorem C(2) (planar CPZ bound, unconditional) |
| `Triple.sharp_exponent` | `Pure.ObjectiveCPZ` | Theorem C(3) ($\ln W_3(\varepsilon)/\ln(1/\varepsilon) \to 3/2$) |
| `Simplex.four_objectives` | `Pure.ObjectiveFour` | Theorem D(2) ($\ln W_4(\varepsilon)/\ln(1/\varepsilon) \to 2$) |
| `Simplex.lower_exponent` | `Pure.ObjectiveSimplexLimit` | Theorem D(3) ($\liminf \ln W_K/\ln(1/\varepsilon) \ge K/2$) |

---

## 7. Limitations and Open Questions

1. **Upper bound for $K \ge 5$ objectives.** `Triple.hyperplane` holds in every ambient dimension $\ge 2$ and `Simplex.lower_exponent` proves lower exponent $K/2$ for all $K \ge 3$, while the matching affine-wedge upper bound is proved here for $K \in \{2, 3, 4\}$; extending the wedge upper bound to $K \ge 5$ remains open.
2. **Exact population probabilities.** Row probabilities $y_x$ and segment endpoints $[a_x, b_x]$ are assumed known; finite-sample estimation adds statistical query cost beyond $W_K(\varepsilon)$.
3. **Exact vs. approximate subpanel refutation.** `MarginAt` enforces uniform margin $\varepsilon$ on the full panel, while the subpanel refutes exact agreement (`¬ FitsPanel`).
4. **Refutation does not identify the true objective.** Rejecting a candidate blend family does not identify what objective (if any) the agent actually optimizes.

---

## References

1. A. Cohen, C. Pohoata, and D. Zakharov. *A new upper bound for the Heilbronn triangle problem*. arXiv:2305.18253, 2023. <https://arxiv.org/abs/2305.18253>
2. A. Cohen, C. Pohoata, and D. Zakharov. *Lower bounds for incidences*. Inventiones mathematicae, 240:1045–1118, 2025. <https://link.springer.com/article/10.1007/s00222-025-01331-2>
3. L. Danzer, B. Grünbaum, and V. Klee. *Helly's theorem and its relatives*. In *Convexity*, Proc. Symp. Pure Math., Vol. 7, pp. 101–180, AMS, 1963.
4. L. Guth, N. Solomon, and H. Wang. *Incidence estimates for well spaced tubes*. Geometric and Functional Analysis, 29:1844–1863, 2019. <https://arxiv.org/abs/1904.05468>
5. E. Helly. *Über Mengen konvexer Körper mit gemeinschaftlichen Punkten*. Jahresbericht der Deutschen Mathematiker-Vereinigung, 32:175–176, 1923. <https://eudml.org/doc/145659>
6. C. Pohoata. *The sharp exponent for the minimal distance problem*. arXiv:2607.20422, 2026. <https://arxiv.org/abs/2607.20422>
7. J. M. V. Skalse, M. Farrugia-Roberts, S. Russell, A. Abate, and A. Gleave. *Invariance in policy optimisation and partial identifiability in reward learning*. ICML 2023, PMLR 202:32033–32058. <https://proceedings.mlr.press/v202/skalse23a.html>
