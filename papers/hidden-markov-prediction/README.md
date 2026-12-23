# When Hidden Randomness Defeats Universal Prediction: Observable Branching, Sharp Witness Lengths, and Effective Complexity

Standalone paper, Lean 4.33.0 formalization (`--trust=0`), and exact rational verification characterizing when a computable finite-state hidden Markov source admits fixed-gap universal prediction failure, how far ahead observable branching can first appear, and the exact computability complexity of deciding it.

- **Manuscript:** [PAPER.pdf](PAPER.pdf) · [PAPER.tex](PAPER.tex) · [PAPER.md](PAPER.md)
- **Prior art and primary citations:** [LITERATURE.md](LITERATURE.md)
- **Lean entry point and audit:** [HiddenMarkovPrediction.lean](HiddenMarkovPrediction.lean) · [Audit.lean](Audit.lean) · [run.sh](run.sh)

## Overview and main results

Consider a finite-state edge-emitting hidden Markov source $c$ over a finite state space $S$ ($|S| = n \ge 1$) with computable initial distribution $\pi$ and computable joint emission-transition probabilities $P_b(s,t)$ ($\sum_{b \in \{0,1\}} \sum_{t \in S} P_b(s,t) = 1$). Let $\mu(w) = \pi P_w \mathbf{1}$ denote the observed binary output law, and let $D = \mu(\{ \alpha : \mu(\{\alpha\}) = 0 \})$ be its diffuse (nonatomic) mass. We prove:

1. **Intrinsic observable-branching dichotomy (Theorem A, Section 3).** The following four properties of $c$ are equivalent (`diffuse_iff_gap`, `gap_iff`, `branch_iff_diffuse`, `countable_support_iff`, `predictive_iff`):
   - **Observable recurrent branching (`Branch c`):** an accessible closed communicating class contains a state $s$ with two distinct positive-probability output words of equal length ($F_s(v) > 0$, $F_s(w) > 0$, $|v| = |w|$, $v \neq w$).
   - **Non-uniform recurrent exit (`¬ UniformExit c s`):** some accessible closed state has two positive outgoing edges with different output bits or predictively inequivalent successors ($F_t \neq F_u$).
   - **Positive diffuse output mass ($D > 0$):** equivalently, no countable set of infinite output records carries probability one.
   - **Fixed-gap universal prediction failure:** there exists $\varepsilon > 0$ (chosen before $M$, $b$, $\delta$, and $\alpha$) such that for every universal lower semicomputable semimeasure $M$, requested bit $b \in \{0,1\}$, and tolerance $\delta > 0$, some jointly random output history $\alpha$ (weakly 2-random, Schnorr random relative to $\emptyset'$, and passing the masked limit test) contains infinitely many positions $n$ where $\alpha_n = b$, the true conditional probability lies in $(\varepsilon, 1-\varepsilon)$, and both raw and normalized forecasts of $M$ fall below $\delta$ while undershooting the truth by more than $\varepsilon$.
   Moreover, the same $\varepsilon > 0$ works inside every positive-flow observed cylinder reaching a witnessing state (`joint_simultaneous`), and branching is invariant under changing the latent presentation while preserving the output law (`branch_congr`) and under reweighting any fixed positive-support graph (`same_branch`).
2. **Sharp finite witness lengths (Theorem B, Section 4).** On an $n$-state source ($n \ge 1$), observable splitting from a prescribed state $s$ is witnessed within length $2n-1$ (`split_iff`), and `Branch c` is witnessed from some accessible closed state within length $n$ (`branch_short`). Both bounds are simultaneously attained for every $n \ge 1$ by the irreducible $n$-state Countdown chain (`Countdown.optimal`, `Countdown.exact_length`), whose exact shortest split from state $q \in \{0,\dots,n-1\}$ has length $q + n$.
3. **Exact hitting-time decomposition and finite-horizon rate (Theorem C, Section 5).** The diffuse mass $D$ is affine over finite mixtures (`diffuse_initial`, `diffuse_step`), takes boundary values $1$ on splitting closed classes and $0$ on non-splitting closed classes (`diffuse_closed`), and equals the total first-entry probability into splitting closed classes (`diffuse_eq_hitting`, `hitBefore_tendsto`). Whenever every positive transition has weight at least $2^{-L}$, summing first entries through time $2^{L(n-1)} r (n-1)$ approximates $D$ within error $2^{-r}$ (`finite_dyadic`).
4. **Representation equivalence and exact difference-hierarchy complexity (Theorem D, Section 6).** For finite normalized rows, uniform lower-semicomputable rational offers and fast $2^{-k}$-Cauchy approximants are uniformly equivalent (`fast_iff_lower`, `fast_family`). While exact rational codes make `Branch` computable (`branch_computable`, `rational_computable`), under uniform computable-real names both `Branch` and strict diffuse-mass thresholds $D > q$ ($q \in \mathbb{Q} \cap [0,1)$) lie **exactly** at level $2n-1$ of the effective Ershov difference hierarchy (`branch_class`, `diffuse_class`, `diffuse_level`, `diffuse_sharp`), collapsing to c.e. whenever the global sink-class count is fixed (`diffuse_re`).

## Assumptions and limits

- **Finite latent state space and binary alphabet:** The Lean formalization treats finite state spaces $S$ (`Fintype S`, `Primcodable S`) and binary output alphabets `Bool`. Extending the witness lengths or effective complexity to larger finite output alphabets preserves the partition-refinement structure (at most $n-1$ refinements), while infinite state spaces fall outside the finite-support graph arguments.
- **Individual exceptional histories, not probability-one failure:** Solomonoff's measure-one convergence theorem remains true. The prediction failure theorem proves existence of an exceptional jointly random history $\alpha$ depending on $(M, b, \delta)$; on any fixed Martin-Löf random history $\alpha$, dominance bounds $M/\mu$ away from zero, so forecasts cannot approach zero along bits whose conditional probabilities stay bounded below.
- **Support oracle vs. computable-real names:** Applying the finite witness test of length $2n-1$ or $n$ requires knowing which transitions are positive. Under arbitrary computable-real approximations without a positive lower bound on nonzero transitions, deciding support is noncomputable and requires up to $2n-1$ mind changes (Theorem D).

## Proof map

| Module(s) | Role in formalization | Key verified theorems |
|---|---|---|
| `Pure.UniversalPrior.Hidden`, `HiddenLaw`, `HiddenSupport` | Edge-emitting HMM definition, finite-vector recursion, subset automaton | `future_step`, `law_step`, `source` |
| `Pure.UniversalPrior.HiddenPredictive`, `HiddenAtoms`, `HiddenDeterministic` | Predictive equivalence, non-branching atom exhaustion, deterministic convergence | `predictive_iff`, `random_iff_atom`, `deterministic` |
| `Pure.UniversalPrior.HiddenPeriod`, `HiddenBounds`, `HiddenReserve`, `HiddenSystem`, `HiddenMixture` | Period-aligned heavy bridges, exponential contraction, masked variable-rate replay | `bridge`, `lower`, `joint_mixture` |
| `Pure.UniversalPrior.ConditionalMerge` | Effective single-bit conditional merging for computable measures with zero cylinders | `Source.merge` |
| `Pure.UniversalPrior.HiddenFinal`, `HiddenIntrinsic` | Fixed-gap prediction failure, intrinsic diffuse-mass dichotomy, presentation invariance | `joint_simultaneous`, `gap_iff`, `branch_iff_diffuse`, `diffuse_iff_gap`, `countable_support_iff`, `branch_congr` |
| `Pure.UniversalPrior.HiddenRefine`, `HiddenGraph`, `HiddenSharp` | Reference-word partition refinement, $2n-1$ and $n$ witness bounds, Countdown chain | `short_origin`, `split_iff`, `branch_short`, `same_branch`, `Countdown.exact_length`, `Countdown.optimal` |
| `Pure.UniversalPrior.HiddenDiffuse`, `HiddenEntry`, `HiddenHitting`, `HiddenRate` | Mixture affinity, exact hitting-time sum for $D$, dyadic convergence rate | `diffuse_initial`, `diffuse_step`, `diffuse_closed`, `diffuse_eq_hitting`, `hitBefore_tendsto`, `finite_dyadic` |
| `Pure.UniversalPrior.HiddenRank`, `HiddenDecision`, `HiddenFast`, `HiddenLadder`, `HiddenThreshold`, `HiddenDiffuseSharp`, `HiddenClassification` | Sink-count monotone rating, lower/fast equivalence, $(2n-1)$-level Ershov classification | `fast_family`, `branch_computable`, `branch_class`, `diffuse_class`, `diffuse_level`, `diffuse_re`, `diffuse_sharp` |
| `Seinari.Audit`, `Audit.lean` | Full module-of-origin axiom checker across all 155 `Pure` modules | `Seinari.auditProject` |

## Inputs and third-party provenance

All Lean 4.33.0 source modules, Python checks, and manuscript files are original first-party work with no external datasets or weights; the only dependency is pinned Mathlib `v4.33.0` (`lake-manifest.json`). Repository licenses apply.

## Reproduce

Install [Elan](https://lean-lang.org/install/) and Python 3, then run:

```sh
./run.sh
```

`run.sh` fetches the pinned Mathlib `v4.33.0` cache if absent, builds all 155 `Pure` modules plus `Seinari.Audit` and `HiddenMarkovPrediction` under `--trust=0`, runs `Audit.lean` to verify zero custom axioms and zero `sorry`s, and executes `verify_numbers.py` to check the Countdown chain ($n=1\dots 8$), the delayed-split example, the two-state infinite-posterior example, and the dyadic hitting-time rate bound.
