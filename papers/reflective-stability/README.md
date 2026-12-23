# Proof-Carrying Delegation and Sharp Terminal Loss under Noisy Comparisons

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Prior work and comparisons](LITERATURE.md) · [Lean import root](Reflection.lean) · [Audit driver](Audit.lean)

How can a parent authorize a replacement whose own reasoning selects further replacements, and how much utility above a certified minimum can those replacements lose when their payouts depend on noisy installation comparisons? This formalization establishes a finite certificate rule for installed checkers (including cyclic delegation), an axiom-free cubical cochain proof of reflective oracle extension, a separation between abstract calibrated probability laws and oracle step machines, and sharp finite- and all-horizon terminal-loss characterizations.

## Headline Theorems

- **License elimination and arbitrary-gate obstruction** (`Reflection.Calculus.license_iff`, `no_blanket`, `true_obstruction` in [Lob.lean](Reflection/Lob.lean); `arbitrary` in [Delegation.lean](Reflection/Delegation.lean)): Under internal proof containment $T \vdash \Box p \to Np$, a license $T \vdash Np \to p$ holds if and only if $T \vdash p$; without grounding the contract and execution semantics, an abstract proof gate admits arbitrary (even noncomputable) permission predicates.
- **Proof-carrying delegation for installed checkers** (`transport`, `trace_safe`, `semantics`, `proof_transfer`, `delegate`, `preservation`, `collapse`, `licenses_not_closed`, `useful_and_override` in [Delegation.lean](Reflection/Delegation.lean)): A finite region certificate allowing exits to checkers with requirement $\ge b$ guarantees the target score on every future oracle answer stream (including cycles). For any fixed permission predicate, execution follows a single deterministic orbit with random delays (`collapse`), and enabling all originally licensed edges can invalidate the continuation justifying a parent's license (`licenses_not_closed`). A five-program market (`useful_and_override`) gains $1/2$ in two trials under the checked refusal while overriding one refusal loses $1/4$.
- **Axiom-free reflective extension and machine separation** (`Requests.exists_solution` in [Oracle.lean](Reflection/Oracle.lean); `crossing` in [Cube.lean](Reflection/Cube.lean); `reflective_extension` in [Program.lean](Reflection/Program.lean); `calibrated_iff` in [Calibration.lean](Reflection/Calibration.lean); `Program.compile`, `Switch.machine_iff`, `Endpoint.law_not_machine` in [Instruments.lean](Reflection/Instruments.lean)): An $\mathbb{F}_2$ cubical cochain crossing proof and compactness yield reflective fixed points and prescribed-coordinate extensions over arbitrary index sets. Pointwise calibration error $\varepsilon$ is equivalent to exact reflection under uniformly accurate continuous total laws, yet strictly weaker than `Step`-machine realizability: at threshold $1$, error $1/4$, and response $3/4$, a valid total law exists while no uniformly accurate `Step` machine can reflect there.
- **Simultaneous profile extremizer, fixed-horizon recurrence, and retry boundary** (`feasible_iff`, `Solvent.attain` in [Network.lean](Reflection/Network.lean); `robust_iff`, `finite_boundary`, `reflective_boundary` in [Trust.lean](Reflection/Trust.lean)): A response profile is realizable if and only if its signed evidence graph is solvent; one payoff table attains the worst loss $D_o(v)$ simultaneously across all destinations $v$ and fixed trees. At finite horizon $H$, sharp worst regret is given by the exact recurrence $U_{n+1}(u_e) \ge r_e U_n(v_e) + (1 - r_e) U_n(u_e)$; over all finite horizons, support of licensed positive-rate edges suffices (`reflective_boundary`).
- **Compulsory feedback frontiers and four-name separation** (`residual_optimal`, `feedback_optimal`, `strict_gap` in [Feedback.lean](Reflection/Feedback.lean); `sharp_iff`, `simultaneous`, `Family.machines` in [Bridge.lean](Reflection/Bridge.lean); `constrained`, `relaxed`, `without_evidence` in [Separation.lean](Reflection/Separation.lean)):
  - In a one-offer market with fair incumbent, half-mass negation, and residual coin bias $c \in [a, 1]$ ($0 \le a \le 1/2$), exact worst regret at rate $q$ and horizon $H$ is $[1 - (1-q)^H]\min(1/4, \max(0, (q-a)/2))$, strictly below the unrestricted bound $[1 - (1-q)^H]/4$ for $a = 1/2$ and every mixed $q$ (while $a=0$ recovers the unrestricted bound for $q \ge 1/2$).
  - For installed checkers with compulsory half-mass negation and residual coins funding certified score minima, propagating payoff intervals through the evidence graph yields a necessary and sufficient loss test attained simultaneously across all horizons by one table and compiled comparison instruments (`sharp_iff`, `simultaneous`).
  - In a four-name market at rate $3/4$, the sharp two-trial loss is **$21/128$**; bypassing the successor's refusal raises it to **$39/128$**; relaxing the feedback branch instead raises it to **$48/128$**; dropping calibration raises the checked value to **$27/128$**.
- **Pre-observation sharp error law** (`uniform_boundary`, `stable_iff` in [Sharp.lean](Reflection/Sharp.lean)): Before observing a profile, under threshold $t \ge 1/2$, probability error $\varepsilon$, and acceptance cap $p$, sharp worst expected regret in $H$ trials over unrestricted markets is $\mathbb{E}\min\{1, [2\varepsilon - (2t-1)]_+ K\}$ with $K \sim \mathrm{Binomial}(H, p)$, attained by one population at every horizon; uniform value preservation holds for $H, p > 0$ if and only if $2\varepsilon \le 2t - 1$.

## Assumptions and Scope

- **Fixed verifier and common utility:** In the installed-checker model, the concrete checker rule and normalized cardinal utility interpretation $V_x(s) \in [0, 1]$ remain fixed across replacements; local scores, requirements, proposal priorities, and proof lists vary.
- **Fresh independent oracle draws:** Repeated reads of any oracle coordinate return fresh independent Bernoulli draws of parameter $x_i$ without refusal charges or world resampling after switches.
- **Existence vs. computability:** Reflective extension (`Requests.exists_solution`) is proved by compactness over arbitrary index sets and provides no algorithm for computing an equilibrium; compiled comparison instruments in `Bridge.lean` and `Instruments.lean` are profile-specific (fixing balancing coins for the target profile).
- **Scope limits:** This work does not resolve trust in arbitrary stronger proof systems, guarantee progress or termination, or learn exact oracle probabilities from finite bit logs.

## Proof Map

| Module (`Reflection/`) | Contents |
|---|---|
| [Lob.lean](Reflection/Lob.lean) | Abstract Löb calculus, `license_iff`, `no_blanket`, `true_obstruction`, sound `Depth` model |
| [Delegation.lean](Reflection/Delegation.lean) | Installed checkers, region certificate invariant (`delegate`, `preservation`), `arbitrary`, `collapse`, `licenses_not_closed`, five-program market (`useful_and_override`) |
| [Cube.lean](Reflection/Cube.lean), [Oracle.lean](Reflection/Oracle.lean) | $\mathbb{F}_2$ cubical cochain crossing, arbitrary-product compactness, `Requests.exists_solution`, `cube_fixed` |
| [Program.lean](Reflection/Program.lean), [Calibration.lean](Reflection/Calibration.lean) | Probabilistic programs, `Step` machines, `reflective_extension`, `calibrated_iff` |
| [Instruments.lean](Reflection/Instruments.lean) | `Program.compile`, balancing-coin machine at ties (`Switch.machine_iff`), threshold-1 endpoint obstruction (`Endpoint.law_not_machine`) |
| [Network.lean](Reflection/Network.lean), [Examples.lean](Reflection/Examples.lean) | Evidence graph, `feasible_iff`, simultaneous extremizer `Solvent.attain`, worked self-reading switch |
| [Trust.lean](Reflection/Trust.lean) | Execution trees, `robust_iff`, finite-horizon envelope `finite_boundary`, all-horizon `reflective_boundary` |
| [Feedback.lean](Reflection/Feedback.lean) | Support-discontinuity (`jump`), fair-incumbent feedback frontier (`residual_optimal`, `feedback_optimal`, `strict_gap`) |
| [Bridge.lean](Reflection/Bridge.lean) | Installed-checker feedback frontier (`Potential.enclose`, `Compatible.attain`, `Family.machines`, `simultaneous`, `sharp_iff`) |
| [Separation.lean](Reflection/Separation.lean) | Four-name market sharp two-trial maxima: `21/128`, `39/128`, `48/128`, `27/128` |
| [Sharp.lean](Reflection/Sharp.lean) | Pre-observation truncated-binomial law (`uniform_boundary`, `stable_iff`) |

## Inputs and Third-Party Provenance

- **Inputs:** Pure mathematical Lean 4.33.0 formalization. No external datasets, checkpoints, or binary weights are used or redistributed.
- **Dependencies:** Lean `4.33.0` (`lean-toolchain`) and pinned public Mathlib4 `v4.33.0` (`db584cd6d46c92f209a44c0f1c829460d327499d`, Apache-2.0) plus its standard transitive Lake packages pinned in [lake-manifest.json](lake-manifest.json).
- **Audit helper:** [Seinari/Audit.lean](Seinari/Audit.lean) is first-party Lean audit code checking transitive axioms across all modules in the `Reflection` namespace.

## Reproduce

**Prerequisites:** Lean 4.33.0 / Lake 5.0. On a fresh machine with internet access, `./run.sh` automatically fetches the pinned public Mathlib `v4.33.0` `.olean` cache before building.

```sh
./run.sh
```

What `./run.sh` verifies (all checks fail loudly, capped to `LEAN_JOBS=2` threads by default):
1. Builds `Reflection` (15 library modules) and `Seinari.Audit` with `moreLeanArgs = ["--trust=0"]` in [lakefile.toml](lakefile.toml).
2. Runs `lake env lean --trust=0 Audit.lean`, executing `Seinari.auditProject `Reflection`, verifying all 15 library modules (1,112 declarations, 574 theorem constants), checking zero `sorry`/`admit`/`native_decide`/`axiom`/`unsafe`/`implemented_by`/`extern` tokens, confirming zero custom axioms, and printing `#print axioms` for the headline theorems (exact transitive axiom set: `propext`, `Classical.choice`, `Quot.sound`).

To rebuild `PAPER.pdf` from `PAPER.tex`:

```sh
pdflatex -interaction=nonstopmode PAPER.tex && pdflatex -interaction=nonstopmode PAPER.tex
```
