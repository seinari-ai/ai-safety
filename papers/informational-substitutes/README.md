# Local Pooling Characterizations and Certification Complexity for Informational Substitutes and Complements

[Paper (Markdown)](PAPER.md) · [Paper (PDF)](PAPER.pdf) · [Paper (LaTeX)](PAPER.tex) · [Prior Art and Comparisons](LITERATURE.md) · [Main Lean Proof](EconCSLib/OpenProblem/New/InformationalSubstitutesComplements/Problem.lean)

We characterize all six finite-source informational substitute and complement properties of Chen and Waggoner (weak, moderate, and strong substitutes and complements) via a local single-column pooling test on the unnormalized joint prior, without assuming differentiability, strict convexity, full support, or signal independence. We further settle the explicit rational-witness size dichotomy across all six labels, prove an unconditional exponential lower bound against polynomial certification for both strong labels under the fixed rational-expression Word-RAM contract, and factor fixed-verifier certification for the four remaining labels into range, selection, and refutation.

## Main Theorems and Proof Map

All theorems are machine-checked in Lean 4.33.0 under `--trust=0` in [Problem.lean](EconCSLib/OpenProblem/New/InformationalSubstitutesComplements/Problem.lean) against the upstream problem contracts in [Definitions.lean](EconCSLib/OpenProblem/New/InformationalSubstitutesComplements/Definitions.lean) and [Supporting.lean](EconCSLib/OpenProblem/New/InformationalSubstitutesComplements/Supporting.lean).

| Result | Lean Identifier | Summary |
|---|---|---|
| **Local structural characterization** | `structuralCharacterization`, `LocalTest.cloud_iff` | Exact necessary-and-sufficient test (`LocalTest.structural`) for all six properties on every finite Bayesian source and convex simplex score (including boundary-discontinuous scores and arbitrary measurable report spaces for the strong labels). Weak reduces to two-coordinate squares; moderate and strong reduce to single-column pooling stencils `L(t)` with binary (moderate) or rational (strong) weights inside one `A ∩ B`-cell. |
| **Posterior-geometry transport** | `posteriorCharacterization`, `LocalTest.full_ray` | Direct transport of `structuralCharacterization` (`LocalTest.geometric`): reconstructs the raw joint prior rays via `wholeMass univ * wholePosterior univ` and delegates to `cloudTest`. Not an independent Bregman or subset-posterior characterization. |
| **Special-case transport** | `specialCaseCharacterization` | Direct transport of `structuralCharacterization` across every `SourceScope`, matching the upstream definition `SpecialCaseClassificationQuestion = StructuralCharacterizationQuestion`. Does not derive closed-form simplifications for restricted subclasses. |
| **Rational negative completeness** | `LocalTest.rational_negative_iff`, `LocalTest.normal_negative` | Explicit finite rational counterexamples (`weakViolation` or single-pool `RationalGarbling`) are sound and complete for all six properties, including arbitrary-output strong violations. |
| **Negative-witness size dichotomy** | `Size.short`, `Size.dichotomy` | Polynomially bounded negative witnesses exist for **exactly four** labels (weak and moderate) and fail for both strong labels. For input bit-length `N`, checked negative outputs fit in `30(N+1)` bits (weak) and `60(N+1)²` bits (moderate). |
| **Strong certification impossibility** | `Needle.strong_impossible`, `Audit.no_strong_refuter`, `noFamily` | Unconditional `False` for both `strongSubstitutes` and `strongComplements` under every sound positive verifier (even with a distinct verifier per label). On 3 states and 2 fair signal bits with `x log x + 2^n x` scores (input length `≤ C + 2n + 16`), every valid rational counterexample exceeds `2^n` bits and every halting Word-RAM execution costs `> 2^n` steps. |
| **Fixed-verifier factorization & transfer** | `algorithmicCertification`, `Audit.split_iff`, `Link.link`, `Audit.change_verifier` | For a fixed positive verifier on any weak or moderate label, polynomial checked certification is equivalent to `ExactRange ∧ Selector ∧ Refuter`. Composed directly on the 24-opcode bounded Word-RAM (`Link.link`, width factor `a+b+1`, clock bound `4(T₁+T₂)+9N+25`). `Audit.change_verifier` gives exact verifier transfer. |
| **Auxiliary mistake-bound equivalence** | `Audit.bounded_iff`, `Audit.unbounded_iff` | Infinitary enumeration-learner mistake-bound characterization over surjective `Ticket` indexing (auxiliary; does not enter `certificationTest` or the four target theorems). |

## Assumptions and Input Model

- **Information source (`FiniteBayesianInformation`).** Finite nonempty state space `E`, finite signal index set `I`, finite nonempty signal alphabets `X_i`, joint prior `P ∈ Δ(E × ∏_i X_i)`, and convex expected-score function `G : Δ(E) → ℝ`. No smoothness, strict convexity, full support, or conditional independence is assumed; boundary discontinuities of `G` on `∂Δ(E)` are permitted.
- **Disclosures.** Weak properties quantify over subsets of whole signals. Moderate properties quantify over finite-output deterministic summaries between `A ∩ B` and `A` (in the support-relative Blackwell order). Strong properties quantify over arbitrary measurable-space Markov kernels (`GeneralSignalDisclosure`) between `A ∩ B` and `A`.
- **Certification contract (`CheckedRationalExpressionCertificationQuestion`).** Inputs are prefix-coded rational prior tables plus syntax trees in `ScoreExpression` (`constant`, `coordinate`, `add`, `multiply`, `maximum`, `xlogx`) with convexity as an input promise. Outputs must carry either a verifier-accepted positive certificate (`true :: cert`) or an explicit rational counterexample (`false :: counterexample.code`) produced by a single polynomial-time Word-RAM machine whose actual interpreter step cost includes emitting the output words.

## Limits and Open Questions

- **Direct transports.** `posteriorCharacterization` and `specialCaseCharacterization` reuse `LocalTest.structural` without deriving an independent Bregman/subset-posterior geometry or closed-form subclass formulas (binary, independent, logarithmic, or quadratic).
- **Scope of the exponential obstruction.** `Needle.strong_impossible` and `Audit.no_strong_refuter` isolate a precision-and-representation barrier driven jointly by `ScoreExpression.xlogx` (forcing an exponentially small negative region `(0, exp(-2^n))` in `O(n)` input bits) and the explicit binary-denominator serialization of `RationalGarbling`. They do not establish hardness for bare Boolean decision without explicit witnesses, succinct floating-point or symbolic output grammars, or `xlogx`-free score fragments (such as piecewise-linear or quadratic scores).
- **Open existence for the four remaining labels.** Whether a polynomial-time certifying verifier exists for any of the four weak or moderate labels remains open. As detailed in [PAPER.md](PAPER.md) (Section 7), the two levels face distinct bottlenecks: weak labels reduce to `O(N log² N)` squares where `xlogx`-free evaluation is exact polynomial-time rational arithmetic (leaving exact real sign comparison of `x log x` sums as the sole barrier), whereas moderate labels quantify over `2^k` binary stencils inside an `A ∩ B`-cell of size `k = Θ(N)` even without `xlogx`.

## Reproduce

### Prerequisites

- Lean 4 toolchain manager (`elan`), automatically installing `leanprover/lean4:v4.33.0` from [lean-toolchain](lean-toolchain)
- Python 3 (standard library only, used for the static source check in [run.sh](run.sh))
- Internet access on a fresh machine to fetch pinned public Mathlib v4.33.0 prebuilt artifacts via `lake exe cache get` (if `.lake/packages` is not already present)

### One-Command Verification

From this directory:

```sh
./run.sh
```

This script:
1. Fetches pinned public Mathlib v4.33.0 cache if `.lake/packages` is absent.
2. Builds `Seinari` and `EconCSLib` under `--trust=0` with two Lean threads (`lake build -- -j2`).
3. Runs [Audit.lean](Audit.lean) under `--trust=0`, verifying all 19 `EconCSLib` modules (3,409 declarations, 1,684 theorems), confirming zero custom axioms and strictly standard transitive axioms (`Quot.sound`, `Classical.choice`, `propext`).
4. Runs a static code check verifying zero occurrences of `sorry`, `admit`, `sorryAx`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, or `extern` across all 19 Lean source files under `EconCSLib/`.

To recompile the PDF manuscript locally (requires `pdflatex` with standard TeX Live packages `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `array`, `geometry`, `lmodern`, `microtype`, `hyperref`):

```sh
pdflatex -interaction=nonstopmode PAPER.tex && pdflatex -interaction=nonstopmode PAPER.tex
```

## Third-Party Provenance

First-party manuscripts, proofs, and scripts in this folder are governed by the repository root licenses (`LICENSE` and `LICENSE-PAPERS`). This folder vendors the minimal 18-module upstream dependency closure (plus `Problem.lean`, 19 modules total) of upstream third-party Lean definitions and lemmas required for standalone Lean 4.33.0 verification:

- **EconCSLib** (`https://github.com/gametheoryinlean/EconCSLib`, commit `343df1d29c8339bb51f633c035992c53131f04cf`, Apache License 2.0): vendored under `EconCSLib/` together with its verbatim [LICENSE](EconCSLib/LICENSE) and [NOTICE](EconCSLib/NOTICE). Sixteen support modules (`Foundation/Utility/Lottery.lean`, `Math/Simplex.lean`, and `OpenProblem/New/Complexity/*.lean`) are included verbatim (the unused upstream `OpenProblem/Util/{Answer,AnswerSyntax}.lean` placeholder elaborator is omitted; `Problem.lean` uses a one-line pure-identity local `answer(...)` macro so zero `sorry` tokens appear anywhere in the tree). Three problem-specific files carry prominent modification notices in their file headers per Apache-2.0 §4(b): `Definitions.lean` extracts lines 1–1,075 of upstream `Problem.lean` to break the upstream circular import with `Supporting.lean`; `Supporting.lean` redirects that single import to `Definitions` and updates two `Measure.map_smul` calls for Mathlib v4.33.0; `Problem.lean` retains the exact four upstream theorem headers while supplying Seinari Research's complete Lean 4.33.0 proofs.
- **Lean 4 & Mathlib4** (`leanprover/lean4:v4.33.0` and `leanprover-community/mathlib` `v4.33.0`, Apache License 2.0): fetched at build time from public pinned revisions in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json).
- No third-party datasets, model weights, or proprietary/non-commercial artifacts are used or redistributed.
