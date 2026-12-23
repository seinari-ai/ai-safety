# Can Adapting the Second Question Reduce Worst-Case Error When Telling Two Causal Models Apart?

Standalone paper, Lean 4.33.0 formalization (`--trust=0`), and exact rational verification for adaptive versus nonadaptive two-world causal model identification under bounded regret and channel noise.

- **Manuscript:** [PAPER.pdf](PAPER.pdf) · [PAPER.tex](PAPER.tex) · [PAPER.md](PAPER.md)
- **Prior art and primary citations:** [LITERATURE.md](LITERATURE.md)
- **Lean entry points and audit:** [SharpRisk.lean](SharpRisk.lean) · [Audit.lean](Audit.lean) · [run.sh](run.sh)
- **Exact numerical & finite-tree check:** [verify_numbers.py](verify_numbers.py)

## Overview and main results

An evaluator has a finite budget of $n$ queries to distinguish two known causal models on binary variables $X \to Y$ whose root probabilities are $(1-s)/2$ and $(1+s)/2$ ($0 < s \le 1/8$) and whose child table is $\Pr(Y=1 \mid X=0) = 1/4$, $\Pr(Y=1 \mid X=1) = 3/4$. On each query the evaluator selects a rational mixture over the 16 binary interventions of the MAIS-A2 specification. The agent predicts $X \oplus Y$ with expected regret at most $\delta$ on each query, commits in advance to an action distribution per intervention, gives fresh draws on repeated queries, and its answer is corrupted by an independent binary flip of probability $\zeta \in [0, 1/2)$. Loss is $1$ for reporting the wrong causal graph and the largest absolute parameter error otherwise.

Write $c = 1 - 2\zeta$, $d = c\delta/s$, $p = \zeta + d$, $\gamma = 1 - 2p$, $k^2 = (1+s)/(1-s)$, $a = \zeta + \frac{1-s}{2}d$, $b = \zeta + \frac{1+s}{2}d$, and $H = \frac{1-s^2}{4}d^2$. We establish five main results:

1. **Endpoint reduction and exact finite-budget recursion (Theorem A).** For any two-world menu of closed response-probability intervals with reflection closure, a single fixed pair of nearest-endpoint laws governs worst-case risk against *every* adaptive randomized decision tree, yielding the exact recursion $R_n^* = s V_n(1/2, 1/2)$ for every finite budget $n$.
2. **Exact two-call adaptive minimax risk (Theorem B, Lean: `Recovery.Regime.exact_adaptive`).** In the active regime $0 < s \le 1/8$, $0 < \delta < s/2$, $0 \le \zeta < 1/2$, $\gamma > s$, the optimal two-call adaptive risk is
   $$\frac{R_2^*}{s} = p - \frac{d}{2}\Bigl(1 - s\gamma - \sqrt{(1-s^2)(1-\gamma^2)}\Bigr),$$
   approached arbitrarily closely by asking the balanced witness first and then tilting toward the observed answer using rational mixtures.
3. **Exact two-call nonadaptive minimax risk (Theorem C, Lean: `Recovery.Regime.unique_root`, `Recovery.Regime.exact_fixed`).** Allowing arbitrary private randomization over prearranged pairs of questions, the optimal nonadaptive risk is
   $$\frac{R_2^{\mathrm{na}}}{s} = \frac{(a+u)^2 + 2(b+H/u) - (b+H/u)^2}{2},$$
   where $u > \frac{1+s}{2}d$ is the unique root of $u^4 + au^3 - (1-b)Hu + H^2 = 0$, approached by tossing a fair coin and repeating one tilted mixture with AND or its reflection with OR.
4. **Uniform strict price of committing early (Theorem D, Lean: `Recovery.Regime.price`, `Recovery.Regime.haslam_fixed`, `Recovery.Regime.haslam_policy`).** Across the entire active regime,
   $$\frac{R_2^{\mathrm{na}}}{s} \ge \frac{R_2^*}{s} + \frac{k^2 - 1}{2}\Bigl(p - \frac{R_2^*}{s}\Bigr)^2 > \frac{R_2^*}{s}.$$
   At the benchmark instance $s = 1/8$, $\delta = 1/32$, $\zeta = 0$:
   - Adaptive two-call infimum: $(17 + 3\sqrt{21})/128 \approx 0.24021661785$.
   - Randomized nonadaptive infimum: $0.24171696387\ldots$ (checked in Lean to $(0.241716963867421, 0.241716963867422)$), approached within $4.58 \times 10^{-16}$ by rational weight $t = 0.02068842$.
   - Repeated balanced witness: $0.25000000$.
5. **Asymptotic non-adaptivity of the error exponent (Theorem E).** For every informative parameter triple ($0 < p < 1/2$),
   $$\lim_{n \to \infty} -\frac{1}{n}\ln\frac{R_n^*}{s} = -\frac{1}{2}\ln(1 - \gamma^2),$$
   attained without adaptation by repeating the balanced witness with majority decoding. Adaptation strictly improves finite-budget minimax risk without changing the asymptotic exponential rate.

## Proof map and formalization boundary

| Paper result | Status | Location |
|---|---|---|
| Theorem A (general $n$-call endpoint recursion) | Paper proof; $n=2$ mechanized | `PAPER.tex` §3; `Recovery.lean` (`lower`, `upper`, `minimax`) |
| Proposition 1 (16-intervention diamond reduction) | Mechanized in Lean 4 | `Causal.lean` (`diamond`, `ask_gaps`, `causal`, `causal_edges`) |
| Theorem B (exact two-call adaptive risk) | Mechanized in Lean 4 | `CausalRisk.lean` (`exact_adaptive`), `Recovery.lean` (`full_diamond`, `rational_diamond`) |
| Theorem C (exact two-call fixed-list quartic) | Mechanized in Lean 4 | `SharpList.lean` (`Stationary.minimax`, `Stationary.seed_lower`), `SharpRisk.lean` (`unique_root`, `exact_fixed`) |
| Theorem D (uniform strict adaptive gap & Haslam bounds) | Mechanized in Lean 4 | `FixedList.lean` (`fixed_bound`), `CausalRisk.lean` (`price`), `SharpRisk.lean` (`haslam_fixed`, `haslam_policy`) |
| Exact 5,488-tree rational enumeration & grid checks | Verified in Python | `verify_numbers.py` |
| Theorem E (asymptotic Chernoff exponent) | Paper proof | `PAPER.tex` §8 |

All six Lean modules (`Recovery`, `FixedList`, `Causal`, `CausalRisk`, `SharpList`, `SharpRisk`: 608 declarations, 342 theorems) compile under Lean 4.33.0 with `--trust=0` and depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.

## Scope and limitations

- The two candidate causal models and the agent's task utility ($X \oplus Y$) are known to the evaluator; the broader MAIS-O35 problem permits a continuum of unknown causal models.
- The agent commits to one response distribution per rational mixture in advance, and repeated calls draw fresh conditionally independent responses corrupted by independent bit flips. History-dependent strategic agents that condition on earlier evaluator queries are outside this observation contract.
- Both two-call optima are infima over rational mixtures; irrational optimal tilts are approached arbitrarily closely by rational weights without continuity assumptions on the agent's policy across mixtures.

## Quick start

Install [Elan](https://lean-lang.org/install/) (which automatically selects `leanprover/lean4:v4.33.0` from `lean-toolchain`) and Python 3, then run:

```sh
./run.sh
```

`run.sh` fetches the pinned Mathlib `v4.33.0` cache if `.lake/packages` is absent, builds all libraries under `--trust=0`, runs `Audit.lean` across every project module, and executes `verify_numbers.py`.
