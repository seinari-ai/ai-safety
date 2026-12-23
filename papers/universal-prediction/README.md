# Can a Universal Predictor Learn the 50–50 Odds on Every Random Sequence of Fair Coin Tosses?

Standalone paper and Lean 4.33.0 formalization (`--trust=0`) resolving Questions 1 and 2 of Lattimore and Hutter (2011/2014) for every universal lower semicomputable semimeasure, locating the exact randomness threshold between $0'$-Schnorr randomness and $0'$-computable randomness.

- **Manuscript:** [PAPER.pdf](PAPER.pdf) · [PAPER.tex](PAPER.tex) · [PAPER.md](PAPER.md)
- **Prior art and primary citations:** [LITERATURE.md](LITERATURE.md)
- **Lean entry points and audit:** [Published.lean](Pure/UniversalPrior/Published.lean) · [WeakFinal.lean](Pure/UniversalPrior/WeakFinal.lean) · [JumpForecast.lean](Pure/UniversalPrior/JumpForecast.lean) · [Audit.lean](Audit.lean) · [run.sh](run.sh)

## Overview and main results

Let $M$ be any universal lower semicomputable binary semimeasure: a lower semicomputable semimeasure that multiplicatively dominates every lower semicomputable semimeasure (with no requirement that $M$ be a universal mixture). For an infinite binary sequence $\alpha \in \{0,1\}^{\mathbb{N}}$ and position $n$, compare two conditional forecasts of the observed next bit $\alpha_n$ given prefix $x = \alpha_{<n}$: the raw forecast $r_M(\alpha, n) := M(x\alpha_n)/M(x)$ and the locally normalized forecast $q_M(\alpha, n) := M(x\alpha_n)/(M(x0) + M(x1))$. We prove four machine-checked theorems:

1. **Negative resolution of Question 1 with positive lower density (Theorem A; Lean: `UniversalPrior.published`, `UniversalPrior.question_one`).** For every universal $M$, there exist a left-c.e. fair-coin Martin-Löf random sequence $\alpha$ and $\varepsilon > 0$ such that on a set of positions of strictly positive lower density, *both* $r_M(\alpha, n) > \frac{1}{2} + \varepsilon$ and $q_M(\alpha, n) > \frac{1}{2} + \varepsilon$ hold simultaneously. Neither forecast converges to $\frac{1}{2}$.
2. **Negative resolution of Question 2 for weak 2-randomness and $0'$-Schnorr randomness (Theorem B; Lean: `UniversalPrior.Weak.simultaneous`, `UniversalPrior.Weak.sharp`, `UniversalPrior.Weak.question_two`, `UniversalPrior.Weak.joint_simultaneous`, `UniversalPrior.Weak.joint_sharp`, `UniversalPrior.Weak.joint_question_two`).** For every universal $M$ and every $\delta > 0$, there exists a fair-coin sequence $\alpha$ that is weakly 2-random, Schnorr random relative to $0'$, and passes every limit test (`PassLimits`), on which infinitely many common positions satisfy both $r_M(\alpha, n) < \delta$ and $q_M(\alpha, n) < \delta$. Along each individual witness both lower limits remain strictly positive, so the infimum over witnesses is $0$ and unattained.
3. **Extension to computable Bernoulli sources (Theorem C; Lean: `UniversalPrior.Weighted.bernoulli_joint`).** For every computable nondegenerate Bernoulli law $\mu_p$ ($0 < p < 1$), every universal $M$, either target bit $x \in \{0,1\}$, and every $\delta > 0$, some $\mu_p$-weakly-2-random, $\mu_p$-$0'$-Schnorr-random, limit-test-passing sequence has infinitely many occurrences of $x$ where both forecasts fall below $\delta$. The supremum of $\limsup_n \min(\mu_p(\alpha_n \mid \alpha_{<n}) - r_M(\alpha, n),\, \mu_p(\alpha_n \mid \alpha_{<n}) - q_M(\alpha, n))$ over this class equals $\max(p, 1-p)$ and is unattained.
4. **Sharp positive boundary at $0'$-computable randomness (Theorem D; Lean: `UniversalPrior.JumpRandom.forecasts`).** On every sequence $\alpha$ that is computably random relative to $0'$ (and hence on every 2-random sequence), every universal $M$ achieves finite cumulative Hellinger loss, finite cumulative squared error on both bits together, and convergence of both raw and normalized forecasts to $\frac{1}{2}$.

## Proof map and formalization boundary

All four main theorems are mechanized in Lean 4.33.0 across 113 modules under `Pure.UniversalPrior.*` (1,880 declarations, 1,345 theorems), built under `--trust=0` with strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

| Paper statement | Lean module | Main Lean constants |
|---|---|---|
| Theorem A (Question 1: left-c.e. ML-random, positive lower density) | `Pure.UniversalPrior.Published`, `LeftCE`, `Theorem` | `UniversalPrior.published`, `UniversalPrior.question_one`, `UniversalPrior.nonconvergence_leftCE` |
| Theorem B (Question 2: weak 2-random & $0'$-Schnorr simultaneous undershoot) | `Pure.UniversalPrior.WeakFinal`, `SchnorrFinal`, `MaskedFinal` | `UniversalPrior.Weak.simultaneous`, `sharp`, `question_two`, `joint_simultaneous`, `joint_sharp`, `joint_question_two` |
| Theorem C (Computable Bernoulli sharp common undershoot) | `Pure.UniversalPrior.WeightedFinal`, `WeightedExtrema` | `UniversalPrior.Weighted.bernoulli_joint`, `joint_simultaneous`, `joint_sharp`, `gap_lub` |
| Theorem D (Positive boundary: $0'$-computable randomness) | `Pure.UniversalPrior.JumpForecast`, `Hellinger`, `JumpLimit` | `UniversalPrior.JumpRandom.forecasts`, `Hellinger.completion`, `Oracle.LimitReal.computable` |

The paper additionally states the explicit numerical density/surplus bound for Question 1 using a quarter of all digits ($a < m/4$ paired with $L = m-1$), yielding lower density $\ge 1/(4km)$ and surplus $\varepsilon = 3/(16k(m+1))$; the Lean proof certifies strictly positive lower density and surplus using the single recurring pair $0L$ on disjoint block pairs.

## Scope and limitations

- In Theorems B and C, the witness sequence $\alpha$ depends on both $M$ and the threshold $\delta$. On any single random sequence $\alpha$, domination of the source and boundedness of $M/\mu$ enforce a strictly positive lower bound on $r_M(\alpha, n)$ and $q_M(\alpha, n)$ for all $n$.
- Solomonoff's probability-one convergence theorem (and its finite expected squared-error bound) remains intact; the counterexamples occupy measure-zero sets that nonetheless pass every Martin-Löf, weak 2-, Demuth, and $0'$-Schnorr randomness test.
- Universality is pointwise multiplicative domination over all lower semicomputable semimeasures; restricting to proper computable measures or adding a $0'$-computable-randomness hypothesis restores convergence (Theorem D).

## Quick start

Install [Elan](https://lean-lang.org/install/) (which automatically selects `leanprover/lean4:v4.33.0` from `lean-toolchain`), then run:

```sh
./run.sh
```

`run.sh` fetches the pinned Mathlib `v4.33.0` cache if `.lake/packages` is absent, builds all 113 `Pure.UniversalPrior` modules and `Seinari.Audit` under `--trust=0`, and runs `Audit.lean` across every module of origin.
