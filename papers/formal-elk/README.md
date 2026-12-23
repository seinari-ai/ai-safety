# What Grounds a Binary Fact?

**Identification under a bounded physical nuisance mechanism, and the cost of adaptive experiments with persistent faults**

*Seinari Research — December 2026*

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Literature Review](LITERATURE.md) · [Lean Umbrella](ELK.lean) · [Verification Script](run.sh)

## Overview

A camera predictor is certified on labeled reference settings and on the baseline image of a fresh setting, while its forecasts under interventions at the fresh setting are uncertified. A reporter may acquire physical observations at the fresh setting across sensor panels, one of which may lie persistently across every test, and must output the correct binary fact in **every** consistent world. The underlying fact and a hidden nuisance state remain fixed as an intervention action changes, and the nuisance mechanism admits at most $k$ distinct response functions.

This repository contains the standalone manuscript and a self-contained Lean 4.33.0 formalization (with zero external package dependencies beyond stock Lean 4.33.0) verifying all theorems under `--trust=0`, an axiom audit, and stock `leanchecker` kernel replay.

## Main Theorems

- **Complete-response identification (`Theorem 1`, [`ELK/Grounding.lean`](ELK/Grounding.lean)).** For an observed action-response table $Y(x,a) = Z(x) \oplus F(\mathrm{state}(x), a)$ with $|\mathrm{range}(\mathrm{state})| \le k$ and trusted training labels, let $S_x(a) = Y(x,0) \oplus Y(x,a)$ be the public signature, $A_s$ the set of training orientations $L(y) \oplus Y(y,0)$ at signature $s$, and $D = \sum_s \max(1, |A_s|)$. A world exists iff $D \le k$ (`Table.minimum`). At any untrained setting $x$ of signature $s$, the feasible orientations $Z(x) \oplus Y(x,0)$ are both bits when $D < k$ or $A_s = \varnothing$, and precisely $A_s$ otherwise (`Table.spectrum`). Identification holds iff $D = k$ and $|A_s| = 1$ (`Table.identifies`). An infinite multiplexer circuit family (`Family.basis`, `Family.forced`, `Family.faithful`, `Family.no_wire`) exhibits saturation-forced identification at $k = 4$ (and breakdown at $k = 5$ or without active interventions) where every individual wire at every action and polarity fails on the anchors alone.
- **Exact adaptive acquisition (`Theorem A`, [`ELK/Acquisition.lean`](ELK/Acquisition.lean)).** When active target rows are uncertified and observations arrive as raw uncalibrated cell endpoints across three panels (one possibly persistently dishonest), the distinct reference masks $P$ of size $d = |P|$ determine the exact surviving target mask pool (`Study.projection`), free cell biases eliminate to within-cell parities (`Study.eliminate`), one spare state $k > d$ defeats every budget even if all target actions are certified (`Study.slack`), and a correct raw adaptive decision tree of syntactic depth at most $h$ exists iff a finite profile-and-fault recursion wins in $\lfloor h/2 \rfloor$ comparison steps (`Study.adaptive`).
- **Observable quotient and surgery obstruction (`Theorem 2`, [`ELK/Observable.lean`](ELK/Observable.lean)).** On an arbitrary world fiber $W$ with unknown persistent channel biases and at most $r$ overlapping fault incidents, a universal reporter exists iff every pair of opposite-truth worlds retains a same-channel contrast after every deletion of at most $2r$ incidents (`Experiment.quotient`, `Experiment.gauge`, `Experiment.collision`). Any oracle factoring through circuit syntax, the full simultaneous-surgery table, training labels, and the baseline camera fails whenever two pre-experiment candidates disagree at the target (`Design.public_impossible`). Mask readers and truth readers are equivalent via a public involution (`mask_equivalence`, `Experiment.recode_iff`), while single-use channels admit every tape (`Experiment.single_use`).
- **Grounded three-panel reduction (`Theorem 3`, [`ELK/Reduction.lean`](ELK/Reduction.lean), [`ELK/Coloring.lean`](ELK/Coloring.lean)).** For every graph $G$ on $n$ vertices and every public vertex offset vector $g$, an explicit eight-wire predictor in the physical model of Theorem A at saturation satisfies: $G$ is $3$-colorable iff a correct raw adaptive tree of syntactic depth at most $12n + 4$ exists (`Network.reduction`, `Chromatic.reduction`). Varying $g$ preserves references, labels, target forecasts, state capacity (`Network.capacity`), and optimal depth (`Network.transfer`), yet flips the forced answer on the all-zero tape (`Network.predictor_needed`, `Network.unique`).
- **Sharp damage-indexed price and fixed-vs.-adaptive gap (`Theorem 4`, [`ELK/Prices.lean`](ELK/Prices.lean), [`ELK/Panels.lean`](ELK/Panels.lean), [`ELK/Gap.lean`](ELK/Gap.lean)).** Among raw trees over $2r+1$ panels (at most $r$ persistently dishonest) solving a problem of ideal comparison depth $m > 0$ satisfying a multicover hardness condition at one pristine world, a single expulsion-based tree achieves $2(m(r+1)+e)$ raw queries at every realized damage level $0 \le e \le r$, matching a lower bound proved against even $e$ individual cell corruptions and competitors required to tolerate only $r$ individual faults (`Panels.frontier`, `Panels.simulate`). For at-most-one defect over $n \ge 1$ sites, adaptive cost is $2(n(r+1)+e)$ (`One.adaptive`) whereas any fixed-list raw design requires and achieves $2n(2r+1)$ (`One.fixed`), saving $2r(n-1)$ queries at $e = r$.
- **Executable finite specialization, full-view collapse, and boundary examples (`Theorem 5`, [`ELK/Obstruction.lean`](ELK/Obstruction.lean), [`ELK/Extraction.lean`](ELK/Extraction.lean), [`ELK/Robust.lean`](ELK/Robust.lean), [`ELK/Collapse.lean`](ELK/Collapse.lean), [`ELK/Vault.lean`](ELK/Vault.lean), [`ELK/Queries.lean`](ELK/Queries.lean), [`ELK/Bridge.lean`](ELK/Bridge.lean)).** Under a candidate-view prior with clean training, exact pre-experiment identifiability reduces to GF(2) elimination on paired view-fault forks (`Design.elicitation_iff`, `Design.test_iff`, `Design.acceptance`, `Design.minimax`, `certify_spec`). Admitting arbitrary decoding of the full activation vector collapses identifiability to activation-channel reachability from training anchors after deleting every pair of allowed fault patterns (`Design.subsumes`, `Design.collapse`, `Design.fresh_collision`). Explicit boundary models (`Vault`, `Bridge`) demonstrate the diagonal single-view trap, exact $2r < n$ channel phase transition, $4r+2$ adaptive raw query price, indirect four-exposure transport with all measured facts ambiguous, and ablation breakdowns.

## Proof Map

| Module | Role | Key Declarations |
|---|---|---|
| [`ELK/Graph.lean`](ELK/Graph.lean) | Circuits, predictors, worlds, surgical overrides | `Circuit.surgery`, `World.paired`, `Matched`, `Invariant` |
| [`ELK/Transport.lean`](ELK/Transport.lean) | Verified GF(2) elimination and odd-constant certificates | `certify`, `certify_spec`, `check_iff`, `solve_iff`, `odd_iff` |
| [`ELK/Grounding.lean`](ELK/Grounding.lean) | Complete-response physical model & multiplexer family | `Table.structural`, `Table.minimum`, `Table.spectrum`, `Table.identifies`, `Family.forced`, `Family.no_wire` |
| [`ELK/Acquisition.lean`](ELK/Acquisition.lean) | Missing-row adaptive acquisition under one lying panel | `Study.projection`, `Study.eliminate`, `Study.slack`, `Study.adaptive` |
| [`ELK/Observable.lean`](ELK/Observable.lean) | Observable quotient, recoding, surgery impossibility | `Experiment.gauge`, `Experiment.collision`, `Experiment.quotient`, `mask_equivalence`, `Design.public_impossible` |
| [`ELK/Panels.lean`](ELK/Panels.lean) | Raw-endpoint compression/expansion & quorum expulsion | `Plan.compress_spec`, `Plan.expand_spec`, `Panels.simulate` |
| [`ELK/Prices.lean`](ELK/Prices.lean) | Damage-indexed price frontier & delay lemma | `Plan.prefix_eq`, `Plan.delay`, `Panels.sparse_shared`, `Panels.frontier` |
| [`ELK/Gap.lean`](ELK/Gap.lean) | At-most-one defect adaptive vs. static separation | `One.hard`, `One.adaptive`, `One.fixed` |
| [`ELK/Coloring.lean`](ELK/Coloring.lean) | Three-panel covering bounds & 3-colorability gadget | `Chromatic.necessary`, `Chromatic.sufficient`, `Chromatic.reduction` |
| [`ELK/Reduction.lean`](ELK/Reduction.lean) | Eight-wire physical realization & behavioral dependence | `Network.records`, `Network.capacity`, `Network.unique`, `Network.predictor_needed`, `Network.transfer`, `Network.reduction` |
| [`ELK/Design.lean`](ELK/Design.lean) | Candidate-view design semantics & realization | `Design.Possible`, `Design.Elicits`, `Design.Collision`, `Design.bayes` |
| [`ELK/Obstruction.lean`](ELK/Obstruction.lean) | Paired-fork GF(2) obstruction & twin construction | `Design.twin_coloring`, `Design.coloring_twin`, `Design.certified_iff`, `Design.test_iff` |
| [`ELK/Extraction.lean`](ELK/Extraction.lean) | Executable total & selective reporters | `Design.elicitation_iff`, `Design.sharp`, `Design.selective_iff`, `Design.failed_test` |
| [`ELK/Robust.lean`](ELK/Robust.lean) | Nonvacuous acceptance, minimax lottery, incident budgets | `Design.acceptance`, `Design.minimax`, `Policy.splice`, `Design.threshold` |
| [`ELK/Collapse.lean`](ELK/Collapse.lean) | Full-activation closure & reachability collapse | `Design.subsumes`, `Design.collapse`, `Design.fresh_collision`, `Bridge.full_collision` |
| [`ELK/Vault.lean`](ELK/Vault.lean) | SmartVault-inspired boundary model & ablations | `Vault.diagonal_trap`, `Vault.phase`, `Vault.deceptive_pair`, `Vault.ablations`, `Vault.syntax_gap` |
| [`ELK/Queries.lean`](ELK/Queries.lean) | Adaptive raw query price on Vault ($4r+2$) | `Vault.price` |
| [`ELK/Bridge.lean`](ELK/Bridge.lean) | Indirect four-exposure transport & ablations | `Bridge.exact_transport`, `Bridge.indispensable`, `Bridge.ambiguous_inputs`, `Bridge.prior_ablations` |
| [`ELK.lean`](ELK.lean) | Umbrella module re-exporting all 18 library modules | — |
| [`Audit.lean`](Audit.lean) | Transitive axiom & custom-axiom auditor | Audits all 19 `ELK` modules under `--trust=0` |

## Prerequisites and Reproduction

**Prerequisites:** Stock Lean `4.33.0` (`elan` + `lake`, matching [`lean-toolchain`](lean-toolchain)). No Mathlib, no external Lean packages (`lake-manifest.json` has an empty package list), no datasets, and no model weights are required.

From this directory:

```sh
./run.sh
```

This single script executes:
1. `LEAN_NUM_THREADS=2 lake build` (all modules compiled with `moreLeanArgs = ["--trust=0"]` in [`lakefile.toml`](lakefile.toml)).
2. `lake env lean --trust=0 --threads=2 Audit.lean` (verifies every declaration across all 19 `ELK` modules has zero custom axioms and depends only on standard Lean axioms `propext`, `Quot.sound`, `Classical.choice`).
3. `lake env leanchecker --verbose ELK` (replays all 19 compiled modules through Lean's standalone kernel checker).

**Verified counts (Lean 4.33.0, `--trust=0`):** 19 modules, 1,290 declarations, 650 theorem declarations (184 explicit source theorems: 153 public, 31 private, plus generated proofs), 0 proof holes, 0 custom axioms; dependency union `[propext, Quot.sound, Classical.choice]`.

## Provenance and Licensing

All Lean 4 sources, scripts, and manuscripts in this directory are original first-party work by Seinari Research with no vendored third-party code, external datasets, or model weights. Root repository licenses govern first-party code and manuscripts.

## Scope and Limitations

These theorems characterize worst-case universal recovery inside explicitly specified classes of consistent worlds. They do **not** solve general Eliciting Latent Knowledge (ELK) and supply no empirical evidence that a trained neural network or physical camera satisfies the state-capacity cap $k$, exact action-response certification, calibration persistence across channel uses, or membership of the true fact in a candidate-view family. Complexity-class consequences (polynomial encoding size and NP-hardness in sparse adjacency representation) and literature comparisons are mathematical commentary outside the Lean kernel.
