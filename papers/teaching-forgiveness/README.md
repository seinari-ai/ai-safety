# Exact State and Edit Costs of Protected Forgiveness in an Evolved Four-State Prisoner's Dilemma Controller

Standalone paper, Lean 4.33.0 formalization (`--trust=0`, zero external dependencies), and exhaustive finite-state verification for protected $k$-forgiveness repairs of Marc Harper's published four-state Iterated Prisoner's Dilemma controller (`Evolved FSM 4`).

- **Manuscript:** [PAPER.pdf](PAPER.pdf) · [PAPER.tex](PAPER.tex) · [PAPER.md](PAPER.md)
- **Prior art and primary citations:** [LITERATURE.md](LITERATURE.md)
- **Lean entry point, audit, and check:** [TeachingForgiveness.lean](TeachingForgiveness.lean) · [Audit.lean](Audit.lean) · [check.mjs](check.mjs) · [run.sh](run.sh)

## Overview and main results

Take Marc Harper's published four-state deterministic Mealy machine `Evolved FSM 4` for the Iterated Prisoner's Dilemma (Harper et al., 2017; Axelrod-Python commit `d535a7471ef4565495653d2cfc10e3c5ce04cfc6`), which opens with `C` in state `0` and updates by a fixed 8-cell transition-and-output table over $\{C, D\}$. For any integer threshold $k \ge 1$, the **protected $k$-forgiveness specification** $F_k$ keeps the opening move `C`, requires replying `C` on every nonempty opponent history ending in at least $k$ consecutive `C` moves, and preserves `Evolved FSM 4`'s exact original reply on every other history.

Across all deterministic finite-state replacements starting fresh and reading one opponent symbol per step without external clocks or history access, we prove:

1. **Zero conserved live-state bits and complete 8-bit operational quotient (Theorem A).** All four states of `Evolved FSM 4` are reachable from state `0`, and `CDCD` is a shortest synchronizing (reset) word, driving every state to state `1` in four observations (no word of length $\le 3$ synchronizes the machine). Consequently, every conserved function on live states is constant: a mid-match memory edit is erased in at most four steps. Holding transitions fixed and allowing arbitrary 8-bit output tables, the eight probes $\texttt{CDCD}\cdot w_s\cdot x$ with $(w_0, w_1, w_2, w_3) = (D, \varepsilon, DD, C)$ and $x \in \{C, D\}$ read out every output bit from any unknown cut, separating all $2^8 = 256$ installations. At $k=1$, flipping the three `C`-outputs in states `1, 2, 3` is the unique output-table solution on the original transition graph.
2. **Exact minimum state count $N(k) = \max(4, 2k + 1)$ (Theorem B).** For $k = 1$, four states suffice. For every $k \ge 2$, even an unrestricted rewrite of all four-state tables fails: the exact minimum state count is $2k + 1$ (so **five** states for $k = 2$, **seven** for $k = 3$, etc.). Necessity follows from a Myhill–Nerode witness family of size $\max(4, 2k+1)$ separated across parent states by protected `DDD` signatures and within states `2` and `3` by cooperation runs $C^{k-j}$. Sufficiency is established by an explicit $(2k+1)$-state construction carrying parent states `0, 1` without a counter and tracking the trailing `C` count capped at $k-1$ on states `2` ($2_0, \dots, 2_{k-1}$) and `3` ($3_1, \dots, 3_{k-1}$). Furthermore, original state `2` merges `D` and `DC`, obstructing mid-match repair from state `2` alone without auxiliary trailing-cooperation state (one bit at $k=2$; $k$ auxiliary labels in general).
3. **Exact memory–write Pareto frontier (Theorem C).** Pricing each modified legacy `(state, input)` cell in $\{0,1,2,3\} \times \{C, D\}$ as one write (keeping initial state `0`, while newly allocated states $\ge 4$ cost capacity rather than writes):
   - Zero writes are impossible for every $k \ge 1$.
   - A **single write** is feasible if and only if total capacity satisfies $m \ge \max(4, 2k+1) + 3$ (8 states at $k=2$; 7 states at $k=1$). The unique edited legacy cell is forced to be `(0, D)`, rendering legacy states `1, 2, 3` unreachable dead slots.
   - For every $k \ge 2$, **two writes**—modifying only `(2, C)` and `(3, C)`—attain the minimum state count $2k+1$. Thus the exact Pareto frontier for $k \ge 2$ is: impossible for $m < 2k+1$, minimum 2 writes for $2k+1 \le m \le 2k+3$, and 1 write for $m \ge 2k+4$.
   - For $k = 1$, capacity `4` requires **3 writes** (`(1, C), (2, C), (3, C)`), capacities `5` and `6` require **2 writes** (cloning state `3` into slot `4`), and capacity $m \ge 7$ allows **1 write**.

## Assumptions and limits

- **Behavioral specification, not payoff or motive attribution:** "Forgiveness" names the exact formal input–output contract $F_k$. Whether $F_k$ improves tournament payoffs against a given opponent population or corresponds to an internal motive is outside this specification.
- **Same-history behavioral comparison:** Policies are compared as deterministic transducers on identical opponent histories $w \in \{C, D\}^+$. Against an adaptive live opponent, changing an emitted move can alter subsequent opponent moves.
- **Deterministic finite-state model without side channels:** Lower bounds assume a deterministic Mealy machine starting fresh in a single initial state and observing one symbol per step, with no external clock, history tape, or auxiliary memory.
- **Specific published controller:** The exact formula $\max(4, 2k+1)$ and write–capacity frontier pertain to Marc Harper's `Evolved FSM 4`. The proof method (synchronizing-word reset analysis, protected-suffix Myhill–Nerode separation, and legacy-cell dead-slot accounting) generalizes to other finite-state controllers, but exact state and edit constants depend on the controller's transition graph.

## Theorem-to-Lean map

| Paper result | Lean module | Key declarations | Status |
| --- | --- | --- | --- |
| Theorem A (reachability, shortest sync word `CDCD`, zero conserved bits, 8-bit operational quotient, unique `k=1` fixed-graph flips) | [Model.lean](TeachingForgiveness/Model.lean) | `fsm4_reachable`, `cdcd_synchronizes`, `no_shorter_sync_word`, `zero_conserved_bits`, `operational_quotient_readout`, `operational_quotient_injective`, `k1_fixed_graph_realizes`, `k1_fixed_graph_unique` | Mechanized (`--trust=0`) |
| Theorem B (exact minimum state count `max(4, 2k+1)` for all `k ≥ 1`, plus mid-match state-2 obstruction) | [MinimalState.lean](TeachingForgiveness/MinimalState.lean) | `fin_le_of_inj`, `min_states_lower_bound`, `minRepair_realizes`, `exact_min_states`, `mid_match_state2_obstruction` | Mechanized (`--trust=0`) |
| Theorem C (zero-write impossibility, exact 1-write capacity `N(k)+3`, 2-write realization at `2k+1` for `k ≥ 2`, `k=1` 3-write and 2-write frontier, `k=2` headline) | [EditTradeoff.lean](TeachingForgiveness/EditTradeoff.lean) | `zero_edits_impossible`, `one_edit_capacity_lower_bound`, `one_edit_exact_capacity`, `minRepair_editCount`, `k1_capacity4_requires_three_edits`, `k1TwoEdit_correct`, `k2_headline` | Mechanized (`--trust=0`) |
| Exhaustive finite-graph cross-check (`k = 1..64`, 4,225 minimal states, 25,740 transitions, 0 disagreements) | [check.mjs](check.mjs) | Partition-refinement Mealy minimization + product bisimulation | Verified (Node.js) |

## Inputs and third-party provenance

- **Inputs:** No external datasets, neural weights, or proprietary files are required. The transition table of `Evolved FSM 4` is reproduced verbatim from the public MIT-licensed Axelrod-Python repository (commit `d535a7471ef4565495653d2cfc10e3c5ce04cfc6`, `axelrod/strategies/finite_state_machines.py`, lines 672–705) and Harper et al. (PLoS ONE, 2017, Table 2).
- **Third-party software dependencies:** Lean 4 (`v4.33.0`, Apache-2.0; zero Mathlib or external Lean packages required) and Node.js 20+ (standard library `node:assert/strict` only).

## Reproduce

**Prerequisites:** Lean 4 via [elan](https://github.com/leanprover/elan) (`leanprover/lean4:v4.33.0` from [lean-toolchain](lean-toolchain)) and Node.js 20+.

One-command full verification (builds all Lean modules under `--trust=0`, runs the module-of-origin and `#print axioms` audit, kernel-replays with `leanchecker`, and runs `check.mjs` across $k = 1 \dots 64$):

```sh
./run.sh
```

Manual steps:

```sh
lake build                                        # builds TeachingForgiveness with --trust=0
lake env lean --trust=0 Audit.lean                # full module audit + 17 #print axioms checks
lake env leanchecker --verbose TeachingForgiveness # stock Lean kernel replay
node check.mjs                                    # checks k=1..64: 4,225 states, 25,740 edges, 0 disagreements
```

Under Lean 4.33.0 (`--trust=0`), [Audit.lean](Audit.lean) verifies 4 `TeachingForgiveness` modules (425 declarations, 331 theorem declarations) with zero custom axioms, zero `sorry`, and transitive axiom dependencies restricted to `propext`, `Classical.choice`, and `Quot.sound`.
