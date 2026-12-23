# Testing Policy Mixtures: Sharp High-Confidence Sample Complexity

Standalone paper and Lean 4.33.0 formalization (`--trust=0`, 149 modules, 2,840 declarations, 2,020 theorems) characterizing the exact minimax sample complexity of testing whether an unknown live categorical policy lies in the convex hull of $K$ unknown reference policies.

- **Manuscript:** [PAPER.pdf](PAPER.pdf) · [PAPER.tex](PAPER.tex) · [PAPER.md](PAPER.md)
- **Prior art and primary citations:** [LITERATURE.md](LITERATURE.md)
- **Lean entry point and audit:** [TestingPolicyMixtures.lean](TestingPolicyMixtures.lean) · [Audit.lean](Audit.lean) · [run.sh](run.sh)

## Overview and main results

An auditor has sample access to a live policy $y \in \Delta(D)$ and $K = |G| \ge 1$ unknown reference policies $P_g \in \Delta(D)$ ($g \in G$) over a finite alphabet $D$ of size $d = |D| \ge 2$, all evaluated at one repeatable condition ($|X| = 1$). On each query the auditor adaptively chooses which channel (live or one of the $K$ references) to sample and receives an independent draw from that channel. Given accuracy $\varepsilon \in (0, 1/4]$ and confidence $\delta \in (0, 1/4]$, the test must:

- **Accept** with probability at least $1 - \delta$ whenever $y = \sum_{g \in G} q_g P_g$ for some mixture $q \in \Delta(G)$ (`Fits`), and
- **Reject** with probability at least $1 - \delta$ whenever $\min_{q \in \Delta(G)} d_{\mathrm{TV}}\!\left(\sum_{g \in G} q_g P_g,\, y\right) \ge \varepsilon$ (`Far`).

Let $a = K \ln(1/\delta)$ and define the common query scale
$$J(K, d, \varepsilon, \delta) = \max\!\left(\frac{a}{\varepsilon^2},\;\frac{\sqrt{ad}}{\varepsilon^2},\;\frac{(a d^2)^{1/3}}{\varepsilon^{4/3}}\right).$$

Our main theorem (`TransportGame.Pool.OneRow.minimax`) establishes two matching sides up to universal constants:

1. **Adaptively stopped lower bound.** There exists a universal constant $c > 0$ such that every valid randomized sequential audit (`Audit`)—including unbounded-depth adaptive stopping rules—whose worst-case expected query count over valid inputs is at most $B$ satisfies $B \ge c \cdot J(K, d, \varepsilon, \delta)$.
2. **Fixed-depth bounded upper bound.** There exists a finite-depth randomized categorical experiment (`Experiment`) of deterministic depth $k \le 10^{17} \cdot J(K, d, \varepsilon, \delta)$ that solves the promise problem with two-sided error at most $\delta$ and uses at most $k$ queries on every sample path (`TransportGame.Pool.OneRow.capped` and `minimax`).

In particular, for a binary question ($d = 2$) at fixed accuracy $\varepsilon$ and confidence $\delta$, the optimal expected query count scales **linearly** in the number of reference policies $K$, namely $\Theta(K \ln(1/\delta)/\varepsilon^2)$, and adaptive stopping yields at most a constant-factor speedup over fixed-depth adaptive sampling in the worst case.

The formalization also establishes a multi-condition lower bound (`TransportGame.Pool.all_confidence_lower`) for any finite nonempty condition set $X$:
$$B \ge c \left(|X| \cdot J(1, d, \varepsilon, \delta) + J(K, d, \varepsilon, \delta)\right),$$
and a matching multi-condition upper bound in the reference-dense regime $|X| \cdot d \le K$ for $\ln(1/\delta) \ge 8$ (`TransportGame.Pool.goal_dense`).

## Proof map

| Layer | Key Lean modules | Role |
|---|---|---|
| Problem & audit model | `Pure.TransportTV`, `Pure.TransportCategoricalAudit`, `Pure.TransportTree`, `Pure.TransportPrice` | Categorical channels, total variation distance, bounded `Experiment`, limit-of-trees `Audit`, `Solves`, and `priceL` |
| Information-theoretic base | `Pure.ControlledExperiment`, `Pure.ControlledBandit`, `Pure.ControlledSamples`, `Pure.TransportCategoricalLower` | KL change-of-measure lower bound for adaptively stopped tests and binary-to-categorical embedding |
| Multi-regime lower bound | `Pure.TransportLower`, `Pure.TransportGoalLower`, `Pure.TransportGoalTransfer`, `Pure.TransportOdds*`, `Pure.TransportConfidentRate`, `Pure.TransportAllConfidence` | Combines binary needle-in-a-haystack ($a/\varepsilon^2$) and flattened heavy/light rare-symbol constructions ($\sqrt{ad}/\varepsilon^2$, $(ad^2)^{1/3}/\varepsilon^{4/3}$) across all $\delta \in (0, 1/4]$ |
| Online flattening & mirror learning | `Pure.TransportPooled`, `Pure.TransportMirror`, `Pure.TransportIX`, `Pure.TransportFitRegret`, `Pure.TransportReserve`, `Pure.TransportMarkedReserve`, `Pure.TransportSymbolClock` | Leave-one-out pooled flattening, square-root mirror descent with implicit exploration (EXP3-IX), and Poissonized/clocked reserve accounting |
| Crossing & capital telescope | `Pure.TransportClockGap`, `Pure.TransportClockDrift`, `Pure.TransportCapital`, `Pure.TransportCompensated`, `Pure.TransportEndpoint`, `Pure.TransportFullTail` | Compensated insertion/deletion martingale potential (`Reserve.telescope`) and uniform exponential tail control |
| Compilation & sharp theorem | `Pure.TransportLazyCompile`, `Pure.TransportCompileReserve`, `Pure.TransportOneRow`, `Pure.TransportOneRowRate`, `Pure.TransportOneRowGap`, `Pure.TransportSound`, `Pure.TransportConfidencePair`, `Pure.TransportOneRowSharp` | Compiles the ideal clocked procedure into a fixed-depth bounded experiment of depth $12T \le 10^{17} J$ and pairs both bounds in `minimax` |

## Assumptions and limits

- **Single repeatable condition for the sharp upper bound.** `TransportGame.Pool.OneRow.minimax` assumes `[Subsingleton X]` (one exactly repeatable prompt/condition). Multi-condition auditing with a single shared mixture across $|X| > 1$ conditions is covered by the lower bound `all_confidence_lower` and the reference-dense upper bound `goal_dense` ($|X|d \le K$, $\ln(1/\delta) \ge 8$); the general multi-condition upper bound for $K < |X|d$ is outside the theorem proved here.
- **Unoptimized universal constants.** The proved upper bound carries the explicit constant $10^{17}$ (`TransportPriceBound.fixed_price`), and the lower bound carries an existential constant $c > 0$. These establish exact asymptotic scaling in $(K, d, \varepsilon, \delta)$, not practical deployment sample budgets.
- **Black-box observational scope.** Passing the test certifies compatibility of the live action distribution $y$ with $\operatorname{conv}\{P_1,\dots,P_K\}$ on the tested condition up to total variation $\varepsilon$. It does not certify the agent's internal mechanism, out-of-distribution behavior, or a single mixture shared across untested prompts.
- **Exact i.i.d. resettable channels.** Each call to a channel returns a fresh independent sample from that fixed distribution on $D$. Non-stationary policies, cross-query statefulness, or correlated resets violate the channel model.
- **Third-party dependencies.** The Lean formalization depends only on Lean 4.33.0 and pinned public Mathlib (`v4.33.0`, Apache-2.0, commit `db584cd6d46c92f209a44c0f1c829460d327499d`). No external datasets, weights, or proprietary libraries are used.

## Reproducing the verification

Prerequisites: `elan` / Lean `v4.33.0` (`lean-toolchain` pins `leanprover/lean4:v4.33.0`) and internet access on a fresh machine to fetch the pinned Mathlib cache.

```bash
./run.sh
```

`run.sh` fetches the pinned Mathlib cache if `.lake/packages` is absent, builds `Seinari`, `Pure`, and `TestingPolicyMixtures` with `moreLeanArgs = ["--trust=0"]` enforced in `lakefile.toml`, and runs `lake env lean --trust=0 Audit.lean` to verify that every declaration across all 149 `Pure.*` modules (2,840 declarations, 2,020 theorems) depends solely on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
