# When One Binding Reply Beats Disclosure of the Move

**Information and detection in pure commitment games**

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Prior work and comparisons](LITERATURE.md) · [Lean import root](MultiAgent.lean) · [Audit driver](Audit.lean)

A settlement device receives source programs, detects replacements relative to a reference profile, and publishes selected fields of binding plans at fixed role deadlines. An implementation must simultaneously deter every strict coalition gain and exclude a specified pattern of exposure to costly posted sanctions, using the same outsider responses.

## Headline Theorems

- **Two-role dominance of ordinary disclosure** (`MultiAgent.Inspection.two_roles`, `MultiAgent.Inspection.purge` in [Supports.lean](MultiAgent/Supports.lean)): For two roles under any fixed settlement deadlines, publishing the ordinary move implements every target and game implemented by any binding-plan field.
- **Three-role threshold reversal** (`MultiAgent.Crossing.efficient`, `MultiAgent.Crossing.required`, `MultiAgent.Crossing.reversal` in [Supports.lean](MultiAgent/Supports.lean)): With three roles and staggered deadlines (`A` before `B, L`), a single bit computed from one posted refusal reply implements an efficient strong, exposure-free target where publishing every ordinary move fails.
- **Four-role sharp alphabet cost and source-detection boundary** (`MultiAgent.Checksum.sharp`, `MultiAgent.Checksum.lower`, `MultiAgent.Checksum.upper`, `MultiAgent.Checksum.blind_clauses`, `MultiAgent.Checksum.last_mover` in [Distributed.lean](MultiAgent/Distributed.lean)): For every $q \ge 2$, there is a four-role efficient target where deterrence alone and exposure exclusion alone each require zero plan information, yet their conjunction holds if and only if $C_A < C_L$, $C_A < C_R$, and $C_B < C_R$, forcing $q$ distinguishable symbols on each of $A \to L$, $A \to R$, and $B \to R$ (achieved by two $q$-symbol broadcasts). Whenever $C_L \le C_B$, every implementing profile at this reference play depends on $R$'s source through a non-wire channel regardless of the published field.
- **Normal form and finite economic comparison** (`MultiAgent.Inspection.implementation_iff`, `MultiAgent.Inspection.deadline_iff`, `MultiAgent.Inspection.economic_comparison`, `MultiAgent.Inspection.ordinary_comparison` in [Inspection.lean](MultiAgent/Inspection.lean), [Economics.lean](MultiAgent/Economics.lean), [Supports.lean](MultiAgent/Supports.lean)): Existence of an implementing profile under fixed deadlines reduces to a finite local-table condition, uniform across all calibrated realizations. Across integer payoff tables at a fixed efficient target, failure of protocol $A$ to dominate protocol $B$ is equivalent to a finite directed-graph edge certificate producing a bounded witness game. For deterrence alone across all efficient targets and utilities, dominance is equivalent to cellwise containment of projected ordinary-move supports with binary witnesses.
- **Unbounded-rank characterization and executable synthesis** (`MultiAgent.master_iff`, `MultiAgent.obstruction_iff`, `MultiAgent.Blind.capped_iff`, `MultiAgent.Solver.sound`, `MultiAgent.Solver.complete` in [Equilibrium.lean](MultiAgent/Equilibrium.lean), [Blind.lean](MultiAgent/Blind.lean), [Solver.lean](MultiAgent/Solver.lean)): Both the unbounded-rank source game and any common hard rank cap collapse to the same finite action-level stability condition, decided by a verified executable synthesizer.
- **Causal controls separating exposure from induced compliance** (`MultiAgent.Examples.insensitive` in [Separation.lean](MultiAgent/Separation.lean); `MultiAgent.Controls.passes`, `MultiAgent.Controls.realized`, `MultiAgent.Controls.induced` in [Controls.lean](MultiAgent/Controls.lean)): Exposure can flip while ordinary play is unchanged, and a zero-incremental-cost sanction can pass the exposure-free equilibrium test while shifting an outsider's unique optimal move and lowering its payoff.

## Assumptions and Scope

- **Deterministic settlement device:** Finite normal-form stage games with $N$ roles, common finite move alphabet $A = \mathrm{Fin}(w+1)$, and arbitrary integer utilities $u_i : A^N \to \mathbb{Z}$. Each plan specifies an ordinary move plus one binding reply for each forced single-outsider refusal $(i, r)$.
- **Program evaluator:** Source programs carry a natural-number rank and finite branching scripts testing literal equality of submitted sources, compiling to reactive gate networks or modal provability tables. Reactive sensing ports test equality of each submitted source to the querying program's own source and wire equality to a move. Under deadline schedules, role $i$ settles at $\min(\mathrm{rank}_i, C_i)$ and publishes the protocol field $\varphi_i(\mathrm{plan}_i)$.
- **Realizations:** Calibrated solutions of the monotone-plus-negative-diagonal query network (`MultiAgent/Oracle.lean`); positive results are uniform across all realizations.
- **Scope limits:** These are deterministic commitment-design theorems inside the specified evaluator, not claims about physical embedded agency, voluntary refusal incentives, credibility of threats, repeated games with drifting objectives, or mixed/correlated challenges (Appendix B exhibits a cardinal common-coin counterexample `MultiAgent.Mediation.coin_gap`). The exposure test is a structural property of posted menus and payoffs, distinct from causal compliance.

## Proof Map

| Module (`MultiAgent/`) | Contents |
|---|---|
| [Oracle.lean](MultiAgent/Oracle.lean), [Realizations.lean](MultiAgent/Realizations.lean) | Calibrated query-network fixed points, diagonal liar, echo multiplicity |
| [Language.lean](MultiAgent/Language.lean), [Machine.lean](MultiAgent/Machine.lean) | Source syntax, modal iteration, wire schedule, oracle wiring |
| [Enforcement.lean](MultiAgent/Enforcement.lean), [Blind.lean](MultiAgent/Blind.lean) | Uniform source guard, uniform late attack, hard rank-cap collapse |
| [Equilibrium.lean](MultiAgent/Equilibrium.lean), [Preservation.lean](MultiAgent/Preservation.lean), [Coalitions.lean](MultiAgent/Coalitions.lean) | Master equivalence `master_iff`, approved chains, recursive BPW consequence |
| [Inspection.lean](MultiAgent/Inspection.lean), [Boundary.lean](MultiAgent/Boundary.lean) | Deadline normal form `implementation_iff`, partition comparison, trace minimality `device_iff`, source blindness `hidden_deviation` |
| [Economics.lean](MultiAgent/Economics.lean) | Deadline bridge `deadline_iff`, graph edge certificate `economic_comparison`, bounded separating witness |
| [Supports.lean](MultiAgent/Supports.lean) | Ordinary-support characterization `ordinary_comparison`, menu transfer, two-role dominance `two_roles`, three-role reversal `Crossing.reversal` |
| [Distributed.lean](MultiAgent/Distributed.lean) | Four-role modular-sum family: sharp deadlines `Checksum.sharp`, $q$-symbol lower/upper bounds, blind single clauses, forced last mover `Checksum.last_mover` |
| [Controls.lean](MultiAgent/Controls.lean), [Separation.lean](MultiAgent/Separation.lean) | Exact fork bit criterion, causal controls (`insensitive`, `induced`), policy gap |
| [Mediation.lean](MultiAgent/Mediation.lean) | Point-mass $\beta$-core / minimal mediator equivalence, fork gap, common-coin lottery gap |
| [FairBot.lean](MultiAgent/FairBot.lean), [Applications.lean](MultiAgent/Applications.lean) | Modal Prisoner's Dilemma, heterogeneous $N$-player public good, single-agent frontier |
| [Edits.lean](MultiAgent/Edits.lean), [Succession.lean](MultiAgent/Succession.lean) | Nonconstant enforcement, two-step loss under mixed editors, exact mixed-editor preservation |
| [Solver.lean](MultiAgent/Solver.lean), [Sharpness.lean](MultiAgent/Sharpness.lean) | Executable synthesis (`Solver.sound`, `Solver.complete`) and four-axiom independence |

## Inputs and Third-Party Provenance

- **Inputs:** Pure mathematical Lean 4.33.0 formalization. No external datasets, checkpoints, or binary weights are used or redistributed.
- **Dependencies:** Lean `4.33.0` (`lean-toolchain`) and pinned public Mathlib4 `v4.33.0` (`db584cd6d46c92f209a44c0f1c829460d327499d`, Apache-2.0) plus its standard transitive Lake packages pinned in [lake-manifest.json](lake-manifest.json).
- **Audit helper:** [Seinari/Audit.lean](Seinari/Audit.lean) is first-party Lean audit code checking transitive axioms across all modules in the `MultiAgent` namespace.

## Reproduce

**Prerequisites:** Lean 4.33.0 / Lake 5.0 (via `elan` or direct install). On a fresh machine with internet access, `./run.sh` automatically fetches the pinned public Mathlib `v4.33.0` `.olean` cache before building.

```sh
./run.sh
```

What `./run.sh` verifies (all checks fail loudly, capped to `LEAN_JOBS=2` threads by default):
1. Builds `MultiAgent` (24 modules) and `Seinari.Audit` with `moreLeanArgs = ["--trust=0"]` in [lakefile.toml](lakefile.toml).
2. Runs `lake env lean --trust=0 Audit.lean`, executing `Seinari.auditProject `MultiAgent`, verifying all 24 library modules (1,008 declarations, 526 theorem constants), checking zero `sorry`/`admit`/`native_decide`/`axiom`/`unsafe`/`implemented_by`/`extern` tokens, confirming zero custom axioms, and printing `#print axioms` for the headline theorems (exact transitive axiom set: `propext`, `Classical.choice`, `Quot.sound`).
3. Runs executable synthesis assertions for `Examples.fork` (returns `none`) and a Prisoner's Dilemma instance (returns cooperative target `(0, 0)`).

To rebuild `PAPER.pdf` from `PAPER.tex` (requires `pdflatex` with standard TeX Live packages `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `lmodern`, `microtype`, `hyperref`):

```sh
pdflatex -interaction=nonstopmode PAPER.tex && pdflatex -interaction=nonstopmode PAPER.tex
```
