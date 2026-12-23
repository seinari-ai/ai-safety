# When Can a Weak-Label Majority Head Beat Its Teacher? Exact Transfer on a Frozen Partition

Standalone paper, Lean 4.33.0 formalization (`--trust=0`), and exact rational verification for transductive weak-to-strong transfer on a frozen feature partition.

- **Manuscript:** [PAPER.pdf](PAPER.pdf) · [PAPER.tex](PAPER.tex) · [PAPER.md](PAPER.md)
- **Prior art and primary citations:** [LITERATURE.md](LITERATURE.md)
- **Lean entry point and audit:** [WeakToStrong.lean](WeakToStrong.lean) · [Audit.lean](Audit.lean) · [run.sh](run.sh)

## Overview and main results

A student observes a weighted pool of items partitioned into frozen feature bins together with a weak binary label on every item. In each bin, the student fits the weak-label majority head (0–1 weak ERM). At prediction time, it deploys the fitted head in bin $i$ with a learned probability $q_i \in [0,1]$ and otherwise copies the weak label. Given an upper bound $U$ on teacher error and an approximation bound $\delta$ on the true 0–1 error of the best (unknown) bin-constant head, we prove:

1. **Lossless gating and raw ERM breakdown (Theorem A).** Under one-sided calibration ($L=0$, $e \le U$), solving a finite zero-sum game over bin gates yields deployment rates $q_i$ whose worst-case expected gain matches **every** randomized policy on `(bin, weak bit)` — including policies that flip majority votes. Among deterministic policies, a deterministic gate is likewise optimal. The ungated weak-majority ERM strictly improves uniformly if and only if the 0–1 knapsack condition
   $$2\left[\delta + \max_{S : c(S) \le U + \delta - B} b(S)\right] < B$$
   holds strictly, where $b_i$ is minority mass, $c_i = a_i - b_i$ is vote margin, and $B = \sum_i b_i$.
2. **Blind one-bit structural audit (Theorem B).** Testing $n$ teacher votes and $m$ conditionally independent within-bin truth equality pairs against fixed cutoffs $(k,l)$ satisfying $F_U(n,k) \le \alpha$ and $F_\delta(m,l) \le \alpha$ controls frequentist false-release probability at level $\alpha$ under arbitrary dependence between the two audit streams, without disclosing clean labels or the identity of a good head. We also contrast this reusable structural audit with direct flip-weighted and population single-policy tests.
3. **Sharp impurity erosion (Theorem C).** Holding viable orientations fixed, continuous anchor corruption $d$ changes the gated minimax value from $v_0$ to $v_d$ with $(v_0 - 2d)_+ \le v_d \le (v_0 - d)_+$, and both coefficients are sharp on an explicit $(k+1)$-bin family where every deterministic learner guarantees at most zero gain for $k \ge 3$.
4. **Hard-score reduction, compact pricing, and universal action closure (Lemmas 1–3, Theorem D).** For general finite cells, two-sided teacher calibration $[L,U]$, and arbitrary anchor class $H$, the minimax value over all randomized learners equals the value of a finite hard-score matrix game (proved via simultaneous chain attainment on nested cuts), and is computed equivalently by a compact two-price-per-anchor LP with $1 + |X| + 2|C| + |X||C|$ scalar variables. Across all finite chain-attaining column families, a finite action class $A$ containing copying preserves the hard-score reduction universally if and only if $A$ is closed under binary intersections and unions.
5. **Six-atom stress tests.** Holding weak observations and exact teacher error $5/11$ fixed on six atoms isolates how the minimax value shifts across four regimes: unrestricted fractional truth $(1/11 - \delta)_+$ (with deterministic obstruction on atom 0), readout convex hull $\max(0, 3/209 - 8\delta/19)$, indivisible cell truth $\mathbf{1}[\delta < 4/11]\cdot 1/11$, and refined observability splitting atom 0 (restoring deterministic attainment of $(1/11 - \delta)_+$).

## Assumptions and limits

- **Transductive fixed pool:** cell weights $w_i$ and weak votes on the target pool are known; out-of-pool distribution shift is outside the model.
- **Expected 0–1 accuracy criterion:** gain is expected accuracy improvement over the teacher integrated over the learner's private coins, with equal error costs across items. This does not give a per-instance safety guarantee, worst-case tail bound on one realized draw, or protection against high-consequence single errors.
- **One-sided calibration for world transport:** Theorem A uses $L=0$ (reducing teacher error remains feasible). With a strictly positive lower bound $L > 0$, majority reversals can help.
- **Trusted auditor and frequentist endpoint:** Theorem B assumes correct audit adjudications and preregistered $(U,\delta,n,k,m,l)$ before sampling; it bounds frequentist false-release probability in each fixed law, not posterior risk conditional on passing or unconditional expected gain outside the promised bounds (which can be strictly negative).
- **Computational complexity:** the compact LP avoids enumerating $2^{|X|}$ student rows, but its size is linear in the explicit viable anchor set $|C|$, which can itself be exponential in the number of bins.
- **Formalized vs. paper deductions:** the proof map below distinguishes statements mechanized directly in Lean 4 from algebraic reductions and numerical calculations verified in the manuscript and `verify_numbers.py`.

## Proof map

| Paper result | Lean module | Lean declarations | Scope note |
|---|---|---|---|
| Model, risk, gain, hard-score lower bound | [Model.lean](WeakToStrong/Model.lean) | `Design.World.bounds`, `Design.World.score_le`, `Design.pgr_positive_iff` | Mechanized |
| Finite simplex minimax saddle | [Game.lean](WeakToStrong/Game.lean) | `finite_saddle` | Mechanized (via Mathlib `Sion.exists_isSaddlePointOn`) |
| Lemma 1 (sharp hard score & feasibility) | [Greedy.lean](WeakToStrong/Greedy.lean), [Threshold.lean](WeakToStrong/Threshold.lean) | `Design.feasible_iff`, `Design.hard_attainment`, `Design.chain_attainment`, `Design.hard_iff`, `Design.hard_radius_iff`, `Design.exact_error_radius_iff` | Mechanized |
| Lemma 2 (exact game, PGR sign, collapse) | [Threshold.lean](WeakToStrong/Threshold.lean) | `cut_round`, `Design.dual_converse`, `Design.minimax`, `Design.Value.beats_iff`, `Design.Value.pgr_iff`, `Design.collapse_iff` | Mechanized |
| Single-anchor cap and exact value | [Training.lean](WeakToStrong/Training.lean) | `Design.one_anchor_converse`, `Design.singleton_value`, `Design.singleton_exact` | Mechanized |
| Theorem A (lossless gating, raw ERM knapsack, world transport, hard compression) | [Distill.lean](WeakToStrong/Distill.lean) | `Bins.trained`, `Bins.viable`, `Bins.gate_score`, `Bins.raw_iff`, `Bins.transport`, `Bins.learn`, `Bins.hard_compress` | Mechanized |
| Theorem B (binomial tail monotonicity, pair mismatch certificate, blind release) | [AuditBand.lean](WeakToStrong/AuditBand.lean) | `Bins.tail_anti`, `Bins.pair_certificate`, `Bins.release`, `Bins.audited_learn` | Marginal count laws taken as hypotheses in Lean; sampling recurrence and direct single-policy tests proved in paper and checked in `verify_numbers.py` |
| Theorem C (impurity erosion bounds & two-line family envelope) | [Clip.lean](WeakToStrong/Clip.lean) | `Bins.erosion`, `Bins.envelope_law` | General chord bound and two-line envelope mechanized; $(k+1)$-bin reduction, deterministic obstruction, and $k\to\infty$ sharpness limit in paper; $k=3$ audit numerics checked in `verify_numbers.py` |
| Theorem D (universal action closure & missing-cut witness) | [Restricted.lean](WeakToStrong/Restricted.lean) | `Actions.closed_cuts`, `Actions.closed_iff`, `Actions.restricted`, `Actions.spike_gap` | Closure, calibrated minimax, and missing-cut spike gap mechanized; general chain-attaining column extension and binary scaling embedding in paper |
| Lemma 3 (compact two-price characterization) | [Compact.lean](WeakToStrong/Compact.lean) | `Design.World.quote_le`, `Design.compact_attainment`, `Design.compact_iff` | Positive-part equivalence mechanized; standard LP slack linearization in paper |
| Six-atom unrestricted phase law & deterministic obstruction | [Witnesses.lean](WeakToStrong/Witnesses.lean) | `Six.geometry`, `Six.worlds`, `Six.converse`, `Six.phase_law`, `Six.hard_failure`, `Six.no_hard_rule`, `Six.pgr_phase` | Mechanized |
| Six-atom readout hull law | [Readout.lean](WeakToStrong/Readout.lean) | `Six.readout_law` | Mechanized |
| Six-atom indivisible pure truth law | [Atoms.lean](WeakToStrong/Atoms.lean) | `Six.pure_law` | Mechanized; observability refinement splitting atom 0 deduced in paper from Lemma 1 and the 5-world prior |

## Inputs and third-party provenance

- **Inputs:** no external datasets, pretrained model weights, or proprietary artifacts are required. All theorems are purely mathematical and all numerical examples in Sections 5 and 8 are self-contained exact rational calculations reproduced by [verify_numbers.py](verify_numbers.py) using only the Python 3 standard library.
- **Third-party software dependencies:** Lean 4 (`v4.33.0`, Apache-2.0) and Mathlib4 (`v4.33.0`, commit `db584cd6d46c92f209a44c0f1c829460d327499d`, Apache-2.0) with its transitive public packages pinned in [lake-manifest.json](lake-manifest.json). None are vendored; `lake` fetches them from public upstream repositories on a fresh machine.
- **Audit helper:** [Seinari/Audit.lean](Seinari/Audit.lean) is included locally so this folder builds and verifies standalone without external workspace dependencies.

## Reproduce

**Prerequisites:** Lean 4 via [elan](https://github.com/leanprover/elan) (auto-selects `leanprover/lean4:v4.33.0` from [lean-toolchain](lean-toolchain)) and Python 3.8+.

One-command full verification (fetches Mathlib prebuilt cache on a fresh checkout, builds all Lean libraries with `--trust=0`, runs the full module-of-origin and `#print axioms` audit, and checks all exact rational and binomial numbers):

```sh
./run.sh
```

Manual steps:

```sh
lake exe cache get                        # once on a fresh checkout
lake build                                # builds Seinari and WeakToStrong with --trust=0
lake env lean --trust=0 Audit.lean        # full module audit + 17 #print axioms checks
python3 verify_numbers.py                 # exact rational checks for Sections 5 and 8
```

[lakefile.toml](lakefile.toml) passes `moreLeanArgs = ["--trust=0"]` on both `Seinari` and `WeakToStrong`. Under Lean 4.33.0, [Audit.lean](Audit.lean) verifies 14 `WeakToStrong` modules (375 declarations, 254 theorem constants) with zero custom axioms, zero `sorry`, and transitive axiom dependencies restricted to `propext`, `Classical.choice`, and `Quot.sound`.
