# Elicitation by Cancellation: Geometric Characterizations and a Sharp Finite-to-Countable Obstruction

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Literature & Priority](LITERATURE.md)

This directory contains the standalone manuscript and Lean 4 (`--trust=0`) formalization addressing Question 1 of Frongillo, Kash, and Becker ([COLT 2016, PMLR 49:1655–1658](https://proceedings.mlr.press/v49/frongillo16.pdf#page=3)): characterizing elicitable properties $\Gamma : P \to R$ geometrically from their level sets $L_r = \{p \in P : \Gamma(p) = r\}$.

## Main Results

A wrong report transfers a copy of a law $p$ from its true cell $L_{\Gamma(p)}$ to a competing cell $L_s$. All six theorems below are formalized in Lean 4 without proof holes, custom axioms, or regularity assumptions on the report dependence of the loss.

| Theorem | Regime | Geometric Criterion / Result | Lean Declaration |
|---|---|---|---|
| **Theorem 1** | Arbitrary $(Y, \mathcal{A})$, $P$, $R$ (including $R = \mathbb{R}^k$) | $\Gamma$ is elicitable iff for a preassigned basis of integrable tests, some finite coordinate supports $S_r$ and positive integers $a_r, n_d$ keep $0$ outside the $\ell^1$-closed convex hull of dilated transfers. Every eliciting loss is reconstructed pointwise from a separator. | `Elicitation.question_one`, `Elicitation.elicitable_iff_noCancellation`, `Elicitation.elicits_iff_separator` ([Proof.lean](Proof.lean)) |
| **Theorem 2** | Finite $P$; arbitrary $(Y, \mathcal{A})$ and $R$ | $\Gamma$ is elicitable iff $0 \notin \operatorname{conv} D$ in event coordinates (no probability mixture of moves preserves every cell's measure). | `Elicitation.finite_laws` ([Geometry.lean](Geometry.lean)) |
| **Theorem 3** | Arbitrary $P$ with finite transfer rank (e.g., finite $Y$ and finite $R$) | $\Gamma$ is elicitable iff $-d \notin \overline{\operatorname{cone}} D$ for every active move $d \in D$ in the pointwise event topology. | `Elicitation.finite_rank`, `Elicitation.finite_alphabets` ([Geometry.lean](Geometry.lean)) |
| **Theorem 4A** | Countable $P$; arbitrary $(Y, \mathcal{A})$ and $R$ | $\Gamma$ is elicitable iff $-d \notin \overline{\operatorname{cone}}^{\,w} D$ for every $d \in D$ in the weak topology pairing report-labelled signed measures against all integrable test arrays $V^R$. | `Elicitation.countable_laws` ([Countable.lean](Countable.lean)) |
| **Theorem 4B** | Uncountable $P$ and $R$; finite nonempty $Y$ with open convex mass cone (in particular, the open probability simplex) | $\Gamma$ is elicitable iff $-d \notin \overline{\operatorname{cone}}^{\,w} D$ for every $d \in D$. Equivalently, if every individual wrong report can be made strictly worse by some weakly truthful loss, a single real loss makes all of them strictly worse simultaneously. | `Elicitation.open_laws`, `Elicitation.open_simplex` ([Continuum.lean](Continuum.lean)) |
| **Theorem 5** | Affine scores on $\mathbb{R}^3$ for $(x + f(z)y, z)$ | For arbitrary $f : \mathbb{R} \to \mathbb{R}$ and arbitrary (possibly discontinuous) score coefficients, affine elicitability holds iff $f$ is constant, removing the smoothness assumptions of Frongillo–Kash (COLT 2015, Example 1). Proved locally on bounded fibers via midpoint bisection. | `Elicitation.Twist.rigid`, `Elicitation.Twist.affine_twist_iff` ([Twist.lean](Twist.lean)) |
| **Theorem 6** | Four-outcome simplex and a countable interior grid $G$ (all masses $\ge 1/20$) | For $\Gamma(p) = (x + zy, z)$ with $(x,y,z) = 20(p_0,p_1,p_2) - (5,5,5)$, every finite restriction is elicitable (`NoExactBalance`), yet on any $P \supseteq G$ every weakly truthful real loss must tie $(1,0)$ with $(0,0)$ at $(6,5,5,4)/20$, placing the negative move in $\overline{\operatorname{cone}}^{\,w} D$. | `Elicitation.Twist.simplex_rigid`, `Elicitation.Twist.finite_vs_all`, `Elicitation.Twist.expected_loss_tie`, `Elicitation.Twist.reverse_move`, `Elicitation.Twist.grid_dichotomy`, `Elicitation.Twist.grid_interior`, `Elicitation.Twist.grid_infinite` ([Simplex.lean](Simplex.lean), [Grid.lean](Grid.lean)) |

## Assumptions and Scope

- **Singleton argmin and integrability:** Following Frongillo and Kash ([Biometrika 2021, §2.1, Def. 2](https://arxiv.org/pdf/1506.07212#page=3)), a loss $L : R \times Y \to \mathbb{R}$ elicits $\Gamma : P \to R$ iff each section $L(r, \cdot)$ is measurable and $p$-integrable for every $p \in P$, and for every $p \in P$ the set of minimizers of $\mathbb{E}_p[L(r, Y)]$ is the singleton $\{\Gamma(p)\}$.
- **No regularity on reports:** $R$ is an arbitrary type with no topology, $\sigma$-algebra, continuity, or boundedness imposed on $r \mapsto L(r, y)$. Empty cells are permitted and all reports participate in the argmin.
- **Priority and boundaries:** Strict inelicitation of $(x + zy, z)$ on the full four-outcome simplex already follows from Jia ([arXiv:2610.24009v1, Theorem 2](https://arxiv.org/pdf/2610.24009v1#page=3)) via an explicit affine transport detailed in [LITERATURE.md](LITERATURE.md) and Section 7 of [PAPER.md](PAPER.md). Theorem 6 establishes the stronger finite-to-countable separation on the countable, nonconvex, empty-interior grid $G$ with a prescribed tie for every weakly truthful loss.
- **Limits of this paper:** Theorem 1 pays for full generality with discrete auxiliary choices $(S_r, a_r, n_d)$. Theorem 4B requires openness of the positive mass cone for continuity of concave Bayes risks and two-sided coordinate secants; the closed finite-alphabet simplex is outside Theorem 4B. A companion paper in this repository ([`../../elicitation/01-universal-elicitation/`](../../elicitation/01-universal-elicitation/)) builds directly on seven of the Lean modules here to resolve the closed-simplex boundary question via an evenly convex hull criterion and a nine-outcome closed-simplex separation.
- **Formalized vs. prose-only material:** All six numbered theorems and the auxiliary grid statements listed in the table above are machine-checked in Lean 4. Illustrative Bernoulli examples, the full-line shortcut for Theorem 5, smoothness/identification remarks, the compact-cube minimax derivation of Theorem 1, the affine transport from Jia's Theorem 2, the tied-boundary discussion, and the sharp $3/20$ grid mass refinement are mathematical prose explanations outside the Lean statements.

## Proof and Module Map

| File | Declarations | Theorem Constants | Source Theorems (public + private) | Role |
|---|---:|---:|---:|---|
| [Statement.lean](Statement.lean) | 52 | 11 | 0 + 0 | Verbatim COLT 2016 Q1 setup, `Tests`, `Elicits`, `Elicitable`, `Move`, `Panel`, `NoCancellation`, `Geometry`, `QuestionOne` |
| [Proof.lean](Proof.lean) | 21 | 19 | 9 + 1 | Hahn–Banach separation with pointwise gaps (`unbalanced_iff`), $\ell^1$ representation (`represent`, `expect_realize`), Theorem 1 (`elicits_iff_separator`, `elicitable_iff_noCancellation`, `question_one`) |
| [Geometry.lean](Geometry.lean) | 35 | 26 | 7 + 9 | Event-coordinate transfers (`drift`), `NoExactBalance`, `lexicographic`, `extend_active`, Theorem 2 (`finite_laws`), closed-cone irreversibility (`Irreversible`), Theorem 3 (`finite_rank`, `finite_alphabets`) |
| [Countable.lean](Countable.lean) | 12 | 11 | 6 + 3 | Weak transfer topology (`weakDrift`), individual exposure (`expose`), diagonal $L^1$ damping (`damp`, `positive_sum`), witness combination (`combine_witnesses`), Theorem 4A (`countable_laws`) |
| [Continuum.lean](Continuum.lean) | 24 | 19 | 3 + 14 | Open mass cone (`massCone`, `interiorLaws`), concave Bayes risks (`continuousRisk`), strict Jensen-gap open cover (`bend`, `cover`), compact-cover weights and two-sided secant sandwich (`weight`, `row`, `realize`), Theorem 4B (`open_laws`, `open_simplex`) |
| [Twist.lean](Twist.lean) | 46 | 21 | 3 + 13 | Arbitrary affine scores (`Scores`), midpoint bisection (`freeze`), three-comparison fiber slope bound (`bound`), Theorem 5 (`Scores.rigid`, `affine_twist_iff`), grid tie lemma (`Scores.forced_tie`) |
| [Simplex.lean](Simplex.lean) | 35 | 28 | 8 + 2 | Four-outcome simplex chart (`coord`, `twisted`, `in_simplex`, `fromLoss`), full-simplex rigidity (`simplex_rigid`, `full_simplex`), lexicographic no-trade (`no_finite_trade`), `finite_vs_all` |
| [Grid.lean](Grid.lean) | 17 | 14 | 6 + 6 | Rational interior grid (`mesh`, `grid`, `grid_countable`, `grid_interior`, `grid_infinite`), Theorem 6 (`expected_loss_tie`, `reverse_move`, `grid_dichotomy`) |
| [Audit.lean](Audit.lean) | — | — | — | Driver verifying all 8 modules, zero forbidden tokens, zero custom axioms, transitive axioms in `{propext, Classical.choice, Quot.sound}`, plus `#check` and `#print axioms` |
| **Total (8 modules)** | **242** | **149** | **42 + 48 = 90** | **0 custom axioms; 0 `sorry`/`admit`/`native_decide`** |

## Reproduce

### Prerequisites

- `elan` / Lean `v4.33.0` (pinned in [lean-toolchain](lean-toolchain))
- Git and network access on a fresh machine to fetch pinned public Mathlib `v4.33.0` (`db584cd6d46c92f209a44c0f1c829460d327499d`) and its precompiled `.olean` cache via `lake exe cache get` (if `.lake/packages/mathlib` is already populated, no network fetch is required)
- No GPU, no external datasets, and no model weights are used

### One-Command Verification

From this directory:

```sh
./run.sh
```

`./run.sh` prints the Lean toolchain version, scans all eight proof modules for forbidden constructs (`sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `@[extern]`), fetches the pinned public Mathlib cache if `.lake/packages/mathlib` is absent, builds all eight local modules from source with `--trust=0 -j2` via [lakefile.toml](lakefile.toml), and runs `lake env lean --trust=0 -j 2 Audit.lean` to verify every declaration and print axioms for all headline theorems.

### Rebuilding the PDF

With a standard TeX Live installation (`pdflatex` and `amsmath`/`amssymb`/`amsthm`/`mathtools`/`booktabs`/`lmodern`/`microtype`/`hyperref`):

```sh
pdflatex -interaction=nonstopmode PAPER.tex
pdflatex -interaction=nonstopmode PAPER.tex
```

## Third-Party Dependency Provenance

This project uses no third-party datasets, benchmarks, or model weights. All formal verification dependencies are pinned public open-source Lean 4 packages specified in [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml), and [lake-manifest.json](lake-manifest.json):

- **Lean 4** (`leanprover/lean4`, tag `v4.33.0`, Apache-2.0)
- **Mathlib4** (`leanprover-community/mathlib4`, `v4.33.0`, commit `db584cd6d46c92f209a44c0f1c829460d327499d`, Apache-2.0) and its eight pinned transitive dependencies (`batteries`, `aesop`, `Qq`, `proofwidgets`, `importGraph`, `LeanSearchClient`, `plausible`, `Cli`; all Apache-2.0)

First-party code and manuscripts in this directory are governed by the repository's top-level license files.
