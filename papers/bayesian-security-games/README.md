# Polynomial-Time Exact Bayes–Nash Equilibria in Bayesian Simple Security Games

Machine-checked Lean 4 resolution of Vincent Conitzer's open problem on computing exact Bayes–Nash equilibria in simultaneous Bayesian simple security games (`arXiv:2610.08796`), matching Google DeepMind's `formal-conjectures` statement `Arxiv.«2610.08796».exists_isPolyTime_bayesNash` end-to-end down to Mathlib's multi-stack Turing machine model `TM2ComputableInPolyTime` on canonical `BitstringEncoding`.

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Prior Work](LITERATURE.md) · [Lean Entry Point](BSG/Solution.lean) · [Axiom Audit](Audit.lean)

## Main Theorem

[BSG/Solution.lean](BSG/Solution.lean) proves `Arxiv.«2610.08796».exists_isPolyTime_bayesNash` with the exact upstream types, attributes, and theorem statement:

```lean
theorem exists_isPolyTime_bayesNash :
    ∃ solve : GameInput → EquilibriumOutput,
      IsPolyTime solve ∧ ∀ (g : GameInput), g.Valid → g.IsBayesNash (solve g)
```

One deterministic multi-stack Turing machine accepts any explicitly tabulated rational Bayesian simple security game `g : GameInput` (resource count $r \in \{0,\dots,m\}$, defender uncovered/covered payoff table for $m \ge 1$ targets, and $k \ge 1$ attacker types with nonnegative rational priors summing to $1$ and monotone payoff tables) and outputs exact rational coverage marginals $x \in [0,1]^m$ summing to $r$ together with an exact rational target distribution for every attacker type, including zero-prior types, boundary resource counts $r \in \{0,m\}$, negative payoffs, and vanishing payoff differences ($g_j = 0$ or $b_{ij} = 0$).

## Assumptions and Scope

- **Rational explicit input model.** All payoffs and priors are rational numbers encoded in reduced numerator/denominator binary form via `BitstringEncoding`. Running time is bounded by a fixed polynomial in the bit length of the encoded input (`ComplexityTheory.IsPolyTime`, i.e., `Nonempty (TM2ComputableInPolyTime ...)`), holding uniformly across all valid and invalid inputs.
- **Marginal coverage output.** Following Google DeepMind's `formal-conjectures` formulation and Letchford–Conitzer (2013), defender mixed strategies are represented by target coverage marginals $x \in [0,1]^m$ with $\sum_j x_j = r$. Converting rational marginals to a rational lottery over at most $m$ pure $r$-target allocations takes polynomial bit time via standard interval-splitting / Birkhoff–von Neumann decomposition (not separately formalized in Lean here).
- **Priority.** Shiva Kintali established the first pen-and-paper polynomial-time algorithms for this rational problem in November 2026 ($\tilde{O}(L^{7/2})$, $\tilde{O}(L^4)$, Las Vegas $\tilde{O}(L^{10/3})$, and a simplified $L^{O(1)}$ manuscript); see [LITERATURE.md](LITERATURE.md). Our contribution is the first complete machine-checked Lean 4 proof down to `TM2ComputableInPolyTime`, built on a regularized-market architecture with shifted-price cut comparisons, binary menu refinement, non-monotone threshold bisection, and division-free Faddeev–LeVerrier exact linear recovery.
- **Open real-RAM formulation.** `EconCSLib`'s `BayesianSecurityGameExactRealRAMQuestion` asks for arbitrary real inputs, a fixed `ExactRealController` word/real RAM, running time bounded purely in scalar count rather than bit length, and explicit sparse pure-defense lotteries. That problem remains open: both our binary grid depth and our denominator-clearing exact recovery depend on rational bit lengths.
- **Running-time exponent.** Our proof establishes polynomial bit time (`IsPolyTime`) rather than optimizing the degree of the polynomial.

## Proof Map

The Lean 4 formalization comprises 44 modules (5,138 lines, 1,073 constants, 772 theorems) organized into five layers:

| Layer | Modules | Role |
|---|---|---|
| **Game & Top-Level Bridge** | `BSG/Game.lean`, `BSG/Solver.lean`, `BSG/Solution.lean` | Byte-for-byte upstream `GameInput`/`IsBayesNash` definitions; composition of search, repair, and Turing-machine compilation (`BSG.uniform_solver`, `exists_isPolyTime_bayesNash`). |
| **Regularized Market & Finite Auction** | `BSG/Market.lean`, `BSG/AuctionSpec.lean`, `BSG/AuctionData.lean`, `BSG/AuctionState.lean`, `BSG/AuctionWalk.lean`, `BSG/AuctionPath.lean`, `BSG/AuctionStep.lean`, `BSG/AuctionProgress.lean`, `BSG/AuctionPoly.lean`, `BSG/Auction.lean` | Regularized prices $y_j = \operatorname{clip}_{[0,1]}(A(g_j u_j - t)) + u_j/A$ and asks $\operatorname{ask}_{ij}(y) = -u^0_{ij} + (b_{ij} + 1/A)y$; finite-menu clearing in $\le \text{buyers} + 2\cdot\text{bids}$ augmentations with denominators dividing a fixed input product (`BSG.exists_auction`). |
| **Shifted-Price Cuts & Menu Learning** | `BSG/Transport.lean`, `BSG/Response.lean`, `BSG/Grid.lean`, `BSG/LearnSpec.lean`, `BSG/Learn.lean`, `BSG/MenuQuery.lean` | Nested overloaded-cut induction eliminating price gaps in $m$ steps (`Assignment.cut`, `Assignment.compare`); $K = m(m+1)$ fixed reference witnesses and binary power-of-two menu refinement in $\le K \cdot \operatorname{size}(3N)$ rounds (`BSG.exists_learner`). |
| **Budget Bisection & Precision** | `BSG/Precision.lean`, `BSG/Bisect.lean`, `BSG/Near.lean` | Binary-encoded parameters $A, F, D, N$; monotonicity-free bisection on threshold grid $k/(AD)-1 \in [-1, A]$; exact cancellation of $u_j/A$ across adjacent thresholds yielding a $2^{-B}$-near profile (`Assignment.near`). |
| **Exact Linear Recovery & Bit Machine** | `BSG/RecoverMatrix.lean`, `BSG/RecoverBounds.lean`, `BSG/RecoverSpec.lean`, `BSG/RecoverAlg.lean`, `BSG/RecoverProof.lean`, `BSG/RecoverPolyMat.lean`, `BSG/RecoverPolyLoop.lean`, `BSG/RecoverPoly.lean`, `BSG/Recover.lean`, `BSG/ProfileSpec.lean`, `BSG/ProfileRows.lean`, `BSG/ProfileExact.lean`, `BSG/ProfilePoly.lean`, `BSG/Profile.lean`, `BSG/RatSize.lean`, `BSG/RatBounds.lean`, `BSG/RatEnc.lean`, `BSG/RatGcd.lean`, `BSG/RatPoly.lean`, `BSG/BitIO.lean`, `BSG/BitCodec.lean`, `BSG/BitMachine.lean` | Pigeonhole slack gap across $n+1$ geometric scales; division-free Faddeev–LeVerrier recurrence for $j!\,[X^j]\operatorname{adj}(I + X C C^\top)$ handling rank-deficient systems (`solve_near`, `BSG.exists_recovery`); exact profile filtering and zero-prior normalization (`BSG.profile_reduction`); compilation of `Groundwork.PolyT` fragments to `TM2ComputableInPolyTime` on `BitstringEncoding` (`Groundwork.PolyT.bsg_machine`). |

## Reproduce

### Prerequisites

- Bash, Git, and `elan` (configured to install or use `leanprover/lean4:v4.35.0`, recorded in [lean-toolchain](lean-toolchain)).
- Network access on the first run to fetch the pinned public upstream repositories and the prebuilt Mathlib `v4.35.0` cache.

### Toolchain Note

This formalization pins **Lean 4.35.0** (`leanprover/lean4:v4.35.0`) rather than Lean 4.33.0 because its target theorem is verified directly against upstream `google-deepmind/formal-conjectures` commit `3d02c2c4c126f5d28a9d70ca5cda6fddc3779894`, which specifies `leanprover/lean4:v4.35.0` and Mathlib `v4.35.0`.

### One-Command Verification

From this directory:

```sh
./run.sh
```

By default, `./run.sh` runs inside the git-ignored `.lake/verify/` directory with `LEAN_THREADS=2` per Lean job and executes seven checks, failing loudly on any error:

1. Sparse-checkouts the pinned public commits of `google-deepmind/formal-conjectures` and `anthropics/formal-math` and applies [ToTuring.patch](ToTuring.patch) with an exact diff check.
2. Configures `moreLeanArgs = ["--trust=0", "-j2"]` on `BSG` and all imported local libraries.
3. Fetches the public Mathlib `v4.35.0` build cache (`lake exe cache get`).
4. Verifies byte-for-byte identity of `GameInput`, `EquilibriumOutput`, `Valid`, `IsBayesNash`, attributes, and the theorem header against upstream `FormalConjectures/Arxiv/2610.08796/BayesianSecurityGames.lean`, and verifies zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `extern` in `BSG/*.lean`.
5. Runs `lake build BSG.Solution` with `--trust=0`.
6. Checks every file in `BSG/*.lean` individually under `lake env lean --trust=0 -j2` asserting zero errors and zero warnings, then runs `lake env lean --trust=0 -j2 Audit.lean` to verify all 44 `BSG.*` modules (1,073 declarations, 772 theorems, zero custom axioms, transitive axioms `[propext, Classical.choice, Quot.sound]`, and non-import of the upstream conjecture file).
7. Replays all 44 `BSG` modules through the Lean kernel via `lake env leanchecker --verbose BSG`.

## Third-Party Provenance

No proprietary data, datasets, or model weights are used or distributed. All external dependencies are fetched on demand from public repositories at pinned commits under Apache-2.0 licenses:

- **Google DeepMind `formal-conjectures`** (`https://github.com/google-deepmind/formal-conjectures`, commit `3d02c2c4c126f5d28a9d70ca5cda6fddc3779894`, Apache-2.0): supplies the problem specification (`FormalConjectures/Arxiv/2610.08796/BayesianSecurityGames.lean`), `FormalConjecturesForMathlib.Computability.Complexity` / `BitstringEncoding`, and `FormalConjecturesUtil`. `BSG/Game.lean` and `BSG/Solution.lean` retain the original Apache-2.0 copyright headers for the verbatim problem statement.
- **Anthropic `formal-math`** (`https://github.com/anthropics/formal-math`, commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`, Apache-2.0): supplies `eth/proof/machines/ToTuring`, `StepMachines/Prog`, `Groundwork/Net`, and `statements` for the `Groundwork.PolyT` polynomial-time fragment framework. [ToTuring.patch](ToTuring.patch) contains six minimal proof-script adaptations to Lean 4.35.0 / Mathlib `v4.35.0` (preserving all definitions and theorem statements).
- **Mathlib4** (`https://github.com/leanprover-community/mathlib4`, `v4.35.0`, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, Apache-2.0) and transitive dependencies declared in `formal-conjectures`'s manifest (including `TauCeti` `v4.35.0`, Apache-2.0).
