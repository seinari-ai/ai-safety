# When More Optimization Buys Less Reward

**Sharp shape guarantees for finite Gibbs and best-of-$N$ optimization, and a finite-sample law for a fixed-gap, forced two-orientation proxy.**

Seinari Research · December 2026

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [LaTeX source](PAPER.tex) · [Prior work](LITERATURE.md) · [Lean entry point](Goodhart.lean) · [Verification script](run.sh)

## Main Theorems

1. **Counterexample to a discrete single-turn theorem ([Goodhart/Reversals.lean](Goodhart/Reversals.lean)).** Strict total positivity of order two ($\mathrm{TP}_2$) together with a strictly increasing log-probability score does not force expected true reward along a finite Gibbs path to be monotone or single-peaked. On four actions with proxy scores $(1,2,3,4)$ and true rewards $(0,1,0,1)$, both the Gibbs derivative and the iid best-of-$N$ increments admit the strict sign sequence $+, -, +$ (refuting Appendix Theorem 4 of Khalaf et al., NeurIPS 2025). More generally, any finite alternating sign sequence is realizable as support grows (`Reversals.four`, `Reversals.arbitrary_reversals`).
2. **Sharp shape characterization over all references ([Goodhart/Shape.lean](Goodhart/Shape.lean), [Goodhart/Transfer.lean](Goodhart/Transfer.lean), [Goodhart/BestShape.lean](Goodhart/BestShape.lean), [Goodhart/Joint.lean](Goodhart/Joint.lean)).** Group responses by strictly increasing proxy score levels $s_0 < \cdots < s_m$ with conditional mean rewards $r_0, \ldots, r_m$ and adjacent differences $d_i = r_{i+1} - r_i$. Every strict alternating sign word observed along the Gibbs derivative $G'(\beta)$ on $\mathbb{R}$ or along the best-of-$N$ increments $(V_{N+1}-V_N)_{N \ge 1}$ occurs as a subsequence of signs in $d$. Conversely, for any fixed $(s, r)$, there exists a full-support reference realizing every such word of $d$ on positive temperatures $\beta > 0$, and there exists a full-support reference realizing every such word on positive integer draw counts $N \ge 1$. Consequently, single-peakedness (no decrease followed by an increase) is guaranteed over all full-support references for either optimizer if and only if $d$ contains no negative entry followed by a positive entry (`Shape.forbidden_iff`, `Shape.atMost_iff`, `Shape.peak_iff`).
3. **Exact finite-sample turnover law for a fixed-gap, forced two-orientation proxy ([Goodhart/Pressure.lean](Goodhart/Pressure.lean), [Goodhart/Turn.lean](Goodhart/Turn.lean), [Goodhart/BestOf.lean](Goodhart/BestOf.lean), [Goodhart/Transition.lean](Goodhart/Transition.lean)).** Across $d$ prompts with unknown orientations $\theta \in \{0,1\}^d$, abstention paying $0$, correct bet paying $a > 0$, wrong bet paying $-b$ ($b \ge a$), reference $(1-2r, r, r)$ ($0 < r < 1/2$), and $n$ paid random-pair comparisons with flip noise $\sigma \in [0, 1/2]$, let $e$ be the minimax per-prompt orientation error. For informative data ($n > 0$, $c = (4sr+2r^2)/d > 0$, $\sigma < 1/2$), both the expected minimax KL-constrained path $W(K)$ and the expected minimax best-of-$N$ path $W_N$ turn down if and only if
   $$H = a - (a+b)e < 0 \iff e > \frac{a}{a+b}.$$
   In that regime, the unique KL peak is $K_* = k(z_*)$ where $z_* \in (0,1)$ solves $sH + 2r(H-L)z_* - sLz_*^2 = 0$, and the earliest optimal draw count is $N_* = 1 + \lceil \log((-L)/(-H)) / \log((1-r)/r) \rceil$ (`Stakes.collapse`, `Stakes.no_collapse`, `Stakes.search_turn`, `Stakes.search_peak`, `Stakes.joint_turn`). Changing stakes alone ($b=2 \mapsto b=1$ on $d=5$, $n=1$, $r=1/4$, $\sigma=13/42$, $a=1$) flips turnover into strict monotonicity while holding sample size, class cardinality, noise, and accuracy $u=11/21$ fixed (`ExampleCollapse.matched`). For the $b=2$ instance, executable kernel arithmetic proves that the exact first turnover-free sample count is $n = 12$ (`ExampleCollapse.cutoff`).
4. **Minimax pessimistic learner and dominance ([Goodhart/Robust.lean](Goodhart/Robust.lean), [Goodhart/Threshold.lean](Goodhart/Threshold.lean), [Goodhart/Plateau.lean](Goodhart/Plateau.lean), [Goodhart/Dominance.lean](Goodhart/Dominance.lean)).** Allowing arbitrary policies inside the per-transcript hard KL ball $D_{\mathrm{KL}}(p \,\|\, \pi_0) \le K$ yields a nondecreasing frontier $U_K \ge B$, equivalent to worst-case optimization over a model-derived total-variation ball around the posterior prediction (`Stakes.robust_saddle`, `Stakes.robust_minimax`). Exact necessary and sufficient conditions characterize strict improvement over baseline (`Stakes.beats_reference`), positivity at unrestricted deployment (`Stakes.positive_iff`), first plateau radius (`Stakes.plateau_iff`), and strict dominance over the forced ordinal learner (`Stakes.dominance_iff`, `Stakes.strict_gap`).
5. **Uniform finite-sample error scaling across both noise endpoints ([Goodhart/LazyWalk.lean](Goodhart/LazyWalk.lean), [Goodhart/Affinity.lean](Goodhart/Affinity.lean), [Goodhart/Scale.lean](Goodhart/Scale.lean), [Goodhart/Oracle.lean](Goodhart/Oracle.lean)).** For coverage $c \le 2/3$ and $\sigma \in [0, 1/2]$, with $\rho = 1 - c + 2c\sqrt{\sigma(1-\sigma)}$, $q = \sqrt{\sigma/(1-\sigma)}$, and $J_n = \rho^n / (1 + \sqrt{2q(1-\rho)n/\rho})$, the exact minimax testing error satisfies $J_n / 64 \le e \le 3 J_n / 2$ uniformly up to both endpoints $\sigma \downarrow 0$ and $\sigma \uparrow 1/2$ (`Walk.universal`), transferring directly to constrained reward regret (`Menu.sharp_loss`, `Stakes.regret_bounds`).
6. **Active oversight, adaptivity gap, and gap-dependent feedback ([Goodhart/AdaptiveCube.lean](Goodhart/AdaptiveCube.lean), [Goodhart/ActiveLaw.lean](Goodhart/ActiveLaw.lean), [Goodhart/ExampleAdaptive.lean](Goodhart/ExampleAdaptive.lean), [Goodhart/Gap.lean](Goodhart/Gap.lean)).** Active query selection yields an exact factored dynamic program (`Cube.program_exact`), an exact pressure-switch characterization of when active queries strictly beat offline data (`Stakes.active_pressure`), closed noiseless and sparse laws (`Cube.noiseless_law`, `Cube.sparse`), and a certified $3/256$ strict gap between adaptive querying ($115/256$) and every randomized precommitted schedule ($7/16$) on two prompts and four comparisons (`ExampleAdaptive.premium`). Under gap-dependent preference links, a tag permits lossless compression if and only if within-fiber likelihood ratios match (`Gap.lossless_iff`), which logistic feedback violates whenever $b > a$ (`Gap.loses`).

## Assumptions and Scope

- **Shape theorem:** Finite support grouped by strictly increasing proxy score levels $s_0 < \cdots < s_m$, full-support references ($q_i > 0$), and tie resolution within equal-score blocks independent of true reward.
- **Statistical game:** Fixed deployment pressure chosen before data collection; worst-world expected unpenalized true utility averaged over raw transcripts on $\{0,1\}^d$; per-transcript hard KL constraint $D_{\mathrm{KL}}(p \,\|\, \pi_0) \le K$ (natural logarithms); known experiment parameters $(r, a, b, \sigma)$ and constant-flip comparison noise (with single-prompt gap-dependent extension in `Goodhart/Gap.lean`).
- **Limits:** The finite-sample threshold characterizes the specified forced two-orientation ranking game, not general deployed RLHF pipelines. The uniform walk constants require $c \le 2/3$ and the three-point constant-flip channel. The robustness certificate uses the specified likelihood model and provides neither frequentist coverage nor misspecification guarantees. The inverse-KL solver in Lean uses classical real-valued existence; the numerical bracketing contract in Section 7 of the paper is an algorithmic specification rather than verified code.

## Proof Map

| Area | Lean Modules | Key Symbols |
|---|---|---|
| Finite experiments & minimax | `Goodhart/Experiment.lean`, `Goodhart/Active.lean` | `Menu.Exact`, `Menu.saddle`, `adaptive_minimax`, `adaptive_strict_iff` |
| Sufficient reduction & testing | `Goodhart/Policy.lean`, `Goodhart/Feedback.lean`, `Goodhart/Testing.lean`, `Goodhart/Prompts.lean`, `Goodhart/Walk.lean` | `Source.raw_equivalent`, `test_exact`, `Survey.exact`, `Walk.error_eq`, `Walk.margin_error` |
| Gap-dependent feedback | `Goodhart/Gap.lean` | `Gap.gap_exact`, `Gap.sample_boundary`, `Gap.lossless_iff`, `Gap.same_menu`, `Gap.loses` |
| KL tilting & solver | `Goodhart/KL.lean`, `Goodhart/TiltSolver.lean` | `Reference.Tilt.constrained`, `Reference.inverse`, `Reference.solution`, `Reference.saturation_iff` |
| Ordinal ranking, KL & BoN turns | `Goodhart/Ranking.lean`, `Goodhart/Uniform.lean`, `Goodhart/Pressure.lean`, `Goodhart/Turn.lean`, `Goodhart/BestOf.lean`, `Goodhart/Transition.lean` | `Stakes.ranking_exact`, `Stakes.collapse`, `Stakes.no_collapse`, `Stakes.search_turn`, `Stakes.search_peak`, `Stakes.joint_turn` |
| Minimax pessimistic frontier | `Goodhart/Robust.lean`, `Goodhart/Threshold.lean`, `Goodhart/Plateau.lean`, `Goodhart/Dominance.lean` | `Stakes.robust_saddle`, `Stakes.robust_minimax`, `Stakes.beats_reference`, `Stakes.plateau_iff`, `Stakes.dominance_iff` |
| Uniform walk scaling & regret | `Goodhart/LazyWalk.lean`, `Goodhart/Affinity.lean`, `Goodhart/Scale.lean`, `Goodhart/Information.lean`, `Goodhart/Exponent.lean`, `Goodhart/Oracle.lean` | `Walk.universal`, `Walk.exponent`, `Menu.sharp_loss`, `Stakes.regret_bounds` |
| Active oversight & adaptivity | `Goodhart/Chosen.lean`, `Goodhart/AdaptiveCube.lean`, `Goodhart/Allocation.lean`, `Goodhart/QueryBudget.lean`, `Goodhart/Confidence.lean`, `Goodhart/Comparison.lean`, `Goodhart/PressureGain.lean`, `Goodhart/ActiveLaw.lean` | `Cube.pair_equivalence`, `Cube.program_exact`, `Stakes.active_pressure`, `Cube.noiseless_law`, `Cube.sparse` |
| Worked numerical certifications | `Goodhart/ExampleCollapse.lean`, `Goodhart/Boundary.lean`, `Goodhart/ExampleAdaptive.lean` | `ExampleCollapse.matched`, `ExampleCollapse.cutoff`, `ExampleAdaptive.premium` |
| Shape theorem & counterexample | `Goodhart/Reversals.lean`, `Goodhart/Shape.lean`, `Goodhart/Transfer.lean`, `Goodhart/BestShape.lean`, `Goodhart/Joint.lean` | `Reversals.four`, `Reversals.arbitrary_reversals`, `Shape.gibbs_transfer`, `Shape.bon_transfer`, `Shape.gibbs_sharp`, `Shape.bon_sharp`, `Shape.peak_iff` |
| Transitive axiom audit | `Audit.lean`, `Seinari/Audit.lean` | `Seinari.auditProject` |

## Inputs and Provenance

This paper is a pure mathematical study and Lean 4 formalization with no external datasets or trained model weights. The sole external software dependency is public `leanprover-community/mathlib` pinned at tag `v4.33.0` (`lake-manifest.json`, Apache-2.0, along with its locked standard Lean ecosystem dependencies). First-party code and manuscripts in this repository are governed by the root repository licenses.

## Reproduce

Prerequisites: Lean 4 toolchain `leanprover/lean4:v4.33.0` (for example via `elan`) and network access on a fresh machine to fetch pinned public `mathlib` dependencies and cache.

From this directory:

```sh
./run.sh
```

`run.sh` checks that no proof shortcuts (`sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or custom `axiom` declarations) appear in the Lean sources, runs `lake build` with `moreLeanArgs = ["--trust=0"]` on both `Seinari` and `Goodhart`, and executes `lake env lean --trust=0 --threads=2 Audit.lean`.

Verified output on Lean 4.33.0:

```text
Build completed successfully (2258 jobs).
Goodhart: 43 modules, 1431 declarations, 1034 theorems; axioms [Quot.sound, Classical.choice, propext]
```
