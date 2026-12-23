# Distinguishing Finite-State Agents: Sharp Adaptive Horizons, Exact Coin Comparisons, and Arbitrarily High Detection Cost

Standalone paper, Lean 4.33.0 formalization (`--trust=0`), and exact rational verification establishing the exact adaptive distinguishing horizon $n+m-1$ for finite-state stochastic agents, proving simultaneous sharpness with arbitrarily high sequential detection cost for every pair of sizes $(n,m)$ (including an explicit $3$-state pair needing over $3.3 \times 10^{53}$ expected rounds at $5\%$ error), and deriving the exact fixed-error vanishing-signal minimax sample constant.

- **Manuscript:** [PAPER.pdf](PAPER.pdf) · [PAPER.tex](PAPER.tex) · [PAPER.md](PAPER.md)
- **Prior art and primary citations:** [LITERATURE.md](LITERATURE.md)
- **Lean entry point and audit:** [DetectingDifferentAgents.lean](DetectingDifferentAgents.lean) · [Audit.lean](Audit.lean) · [run.sh](run.sh)

## Overview and main results

Consider two controlled stochastic agents $P$ and $Q$ with finite hidden state spaces of sizes $n$ and $m$, common intervention alphabet $A$, and finite observation alphabet $B$. An adaptive evaluator executes a randomized decision tree with early stopping and independent private randomness, reporting a binary decision with worst-case error at most $\varepsilon \in (0, 1/2)$ under both hypotheses. We prove:

1. **Adaptive distinguishing horizon and single-design sufficiency (Theorem A, Section 3).** Two finite-state controlled machines $P, Q$ agree on every bounded randomized adaptive experiment of horizon $k$ if and only if they agree on every open-loop input-response word of length at most $k$ (`adaptive_iff`), and agree on all horizons if and only if they agree on all words of length at most $n+m-1$ (`horizon`, `adaptive_horizon`, tightening to $d-1$ on a shared $d$-state kernel via `same_kernel`). At any shortest witness, both machines assign the same positive mass to the proper prefix and differ in next-response conditional probability (`first_conditional`). Any full-support recorded randomized design of depth $k$ identifies the exact same equivalence class as all adaptive experiments of horizon $k$ (`design_iff`).
2. **Simultaneous sharpness and arbitrarily high detection cost for every size pair (Theorem B, Section 4).** For every $n, m \ge 1$ and every rational $R \ge 10$, there exist strictly positive rational edge-emitting binary machines $P, Q$ of sizes $n$ and $m$ with iid uniform hidden states and conditional bias $\le 1/R$ from a fair coin on every hidden edge such that (`Controlled.Sharp.joint`, `Controlled.Sharp.optimal`):
   - the shortest distinguishing adaptive experiment has exact length $n+m-1$ (every word of length $n+m-1$ has a nonzero parity discrepancy), and
   - every bounded randomized adaptive test—and every limit of convergent truncations—achieving error at most $\varepsilon \in (0,1/2)$ under both laws requires expected queries at least $\frac{1}{8}(1-2\varepsilon)\log\!\bigl(\frac{1-\varepsilon}{\varepsilon}\bigr)\,R(R-2)$ under either hypothesis.
   At $n = m = 3$, $R = 10^{27}$, and $\varepsilon = 0.05$, the laws differ by round $5$ yet require **strictly more than $3.3 \times 10^{53}$ expected responses** (`Controlled.Sharp.three`). On the original positive-pole $3$-state pair ($t = 1/21600$, first-block total variation $\tau < 9.84 \times 10^{-27}$), an exact finite posterior filter proves two-sided coin bounds (forward strength $103 \times 10^{-28}$, reverse extraction $94 \times 10^{-28}$) yielding strictly more than **$1.24 \times 10^{52}$ expected rounds** at $5\%$ error (`Controlled.Poles.finite`, `Controlled.Poles.tightened`).
3. **State-emitting mixing family and exact minimax sample constant (Theorem C, Section 5).** Even when responses depend solely on the current state and input and the latent chain refreshes from stationarity with probability at least $1/2$ ($T_{ij} \ge \pi_j/2$), exact horizon $n+m-1$ and arbitrarily high sequential detection cost hold simultaneously for all $n, m \ge 1$ (`State.optimal`, `State.joint`). Moreover, as first-block total variation $\tau \to 0$ at fixed $\varepsilon \in (0,1/2)$, the minimax expected duration $M(\varepsilon)$ satisfies the exact asymptotic law (`State.sharp_expected`):
   $$\lim_{\tau \to 0} \tau^2 M(\varepsilon) \;=\; \frac{1}{2}(1-2\varepsilon)\log\frac{1-\varepsilon}{\varepsilon}.$$
4. **History-uniform observable criterion and nonstationary obstruction (Theorem D, Section 6).** Beyond marker chains or fixed state counts, any sequence of binary controlled laws satisfying a directed KL potential budget and a sustained one-step coin extraction policy obeys the same exact limit $\tau^2 M(\varepsilon) \to \frac{1}{2}\kappa(\varepsilon)$ (`State.observable_limit`). Conversely, first-block TV $\tau$ alone cannot guarantee error below $(1-\tau)/2$: an explicit $2$-state positive-transition nonstationary pair with first-step TV $\tau$ makes every error $\varepsilon < (1-\tau)/2$ infeasible (`Once.impossible`).

## Assumptions and limits

- **Known candidate laws and black-box behavioral access:** The detection bounds concern distinguishing two specified finite-state stochastic machines from interactive input-response transcripts, without hidden-state inspection or seed access.
- **Constructive separation vs. typical models:** The $3.3 \times 10^{53}$ lower bound uses a deliberately small signal ($R = 10^{27}$) to prove that state count alone cannot bound audit sample budgets; typical deployed models may separate far faster or may share identical observable laws across different internal goals.
- **Goal identifiability premise:** Identifying an agent's objective from behavior requires that distinct goals induce distinct observable laws under permitted interventions; reward invariances and belief-utility reversals can make distinct goals indistinguishable at every horizon.

## Proof map

| Module(s) | Role in formalization | Key verified theorems |
|---|---|---|
| `Pure.ControlledHorizon`, `ControlledExperiment` | Linear-algebraic horizon $n+m-1$, adaptive decision trees, full-support designs | `horizon`, `same_kernel`, `adaptive_iff`, `adaptive_horizon`, `first_conditional`, `design_iff` |
| `Pure.ControlledCoin`, `ControlledSamples` | One-step Blackwell coin simulation/extraction, variational KL lower bound, truncation limits | `channel_iff`, `extract`, `Procedure.bound`, `Below.sample_lower`, `Below.limit_lower` |
| `Pure.ControlledMoments`, `ControlledShear`, `ControlledParity`, `ControlledPositive`, `ControlledSharp`, `ControlledCloseness` | Finite-difference signed spectra, rank-one rational shear, iid uniform realization, parity contrast | `spectra`, `interior`, `realize`, `optimal`, `Attains.adaptive`, `Close.conditional` |
| `Pure.ControlledThree`, `ControlledJoint` | All-size joint horizon-and-cost theorem; concrete $3$-state $>3.3 \times 10^{53}$ bound | `Sharp.joint`, `Sharp.three`, `Close.finite_cost`, `Below.five_percent` |
| `Pure.ControlledPoles`, `ControlledPoleFilter`, `ControlledExtract` | Positive-pole $t=1/21600$ pair, exact rational 8-coordinate posterior filter, $>1.24 \times 10^{52}$ bound | `Poles.forward`, `Poles.reverse`, `Poles.finite`, `Poles.tightened`, `Poles.original` |
| `Pure.StateMachine`, `StateModes`, `StateLift`, `StateReturn`, `StateSharp`, `StateFilter`, `StateAsymptotic`, `StateCompare`, `StateFamily`, `StateCoins`, `StateJoint`, `StateMinimax`, `StateEquivalent` | State-emitting mixing marker family, positive-lag returns, history-uniform gap, exact $\tau^2 M(\varepsilon) \to \kappa(\varepsilon)/2$ limit | `State.optimal`, `State.joint`, `State.bounds`, `State.sharp_expected` |
| `Pure.ControlledWalk`, `ControlledBoundary`, `ControlledSharpCost`, `ControlledWarm`, `ControlledBudget`, `ControlledSignal`, `ControlledObservable`, `ControlledOnce` | Bounded SPRT harmonic exit construction, directed KL budget, observable limit, first-block TV counterexample | `State.observable_limit`, `Once.gap`, `Once.impossible` |
| `Seinari.Audit`, `Audit.lean` | Full module-of-origin axiom checker across all 38 `Pure` modules | `Seinari.auditProject` |

## Inputs and third-party provenance

All Lean 4.33.0 source modules, Python checks, and manuscript files are original first-party work with no external datasets or weights; the only dependency is pinned Mathlib `v4.33.0` (`lake-manifest.json`). Repository licenses apply.

## Reproduce

Install [Elan](https://lean-lang.org/install/) and Python 3, then run:

```sh
./run.sh
```

`run.sh` fetches the pinned Mathlib `v4.33.0` cache if absent, builds all 38 `Pure` modules plus `Seinari.Audit` and `DetectingDifferentAgents` under `--trust=0`, runs `Audit.lean` (`Pure: 38 modules, 1177 declarations, 773 theorems; axioms [Quot.sound, Classical.choice, propext]`), and executes `verify_numbers.py` to check the spectral constructions, the $3.3 \times 10^{53}$ and $1.24 \times 10^{52}$ bounds, and the marker-chain return moments.
