# Smoothness, Uniqueness, and the Prediction Dimension of Regret Transfer

**Smoothness can be free. Uniqueness can cost the whole simplex.** For every ordinal quantile on $K \ge 2$ labels, one real output suffices for a globally smooth convex calibrated loss with linear regret transfer. Require strong convexity and the minimum report dimension becomes $K-1$, with a sharp square-root transfer rate. Require strict convexity instead and two outputs suffice for linear transfer, with every conditional risk attaining no minimum at any distribution.

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Proof Note](PROOF_NOTE.md) · [Literature Audit](LITERATURE.md) · [Lean Entry Point](SmoothRates.lean) · [Seven Exact Lean Minima](SmoothRates/Results.lean) · [Axiom Audit](Audit.lean)

## Main Results

Below, $e$ denotes conditional surrogate excess risk and dimensions count real prediction coordinates. *Smooth* means differentiable with globally Lipschitz gradient. All losses are finite-valued with convex outcome sections on the entire Euclidean report space unless stated otherwise.

| Experiment and requirement | Exact dimension | Transfer rate |
|---|---:|---|
| Ordinal quantile ($K \ge 2$), full simplex, polyhedral or smooth convex | $1$ | linear |
| Same, strictly convex, with or without smoothness | $\min(2, K-1)$ | calibration |
| Same, strictly convex, with or without smoothness | $2$ | linear |
| Same, unique optimum whenever attained, attained at either extreme label | $K-1$ | calibration |
| Same, strongly convex, with or without smoothness | $K-1$ | $O(\sqrt{e})$; sharp |
| Tagged confidence shells ($K \ge 1$ binary questions), smooth strongly convex | $1$ | $O(\sqrt{e})$ |
| Same restricted experiment, finite polyhedral | $K$ | calibration or linear |
| Same restricted experiment, convex or smooth convex | $K$ | linear |

- **Same-dimension polyhedral smoothing (Theorem 1).** Applying a sufficiently narrow sectionwise Moreau envelope to any finite polyhedral loss yields a globally smooth convex surrogate in the exact same dimension, with a single rounding map preserving every conditional excess-risk lower bound up to any factor $\alpha \in (0, 1)$.
- **Strict +1 dimension law and strong-convexity floor (Theorems 2–3).** For every finite loss matrix with no universally optimal action on the full simplex, the linear-transfer dimension under strict convexity equals the convex linear-transfer dimension plus one, with or without smoothness, and every such strict surrogate fails to attain its infimum at every law. Strong convexity rules out linear transfer at every finite dimension (even without differentiability) and enforces an $\Omega(\sqrt{e})$ conditional transfer floor.
- **Ordinal quantile hierarchy (Theorem 4).** On the full simplex over $K \ge 2$ labels, the minimum report dimension separates cleanly across smoothness ($1$), strict calibration ($\min(2, K-1)$), strict linear transfer ($2$), uniqueness with single-endpoint attainment ($K-1$), and strong convexity ($K-1$, sharp $O(\sqrt{e})$).
- **Inverse-scale tangent obstructions and tagged confidence shells (Theorems 5–7).** An off-promise inverse-scale tangent rank test (valid on arbitrary convex report domains) and a finite-winner-list polyhedral test produce a restricted full-support family of $K$-question laws where smooth strongly convex square-root dimension is $1$ while both convex linear-transfer dimension and finite polyhedral calibration dimension are $K$.
- **Curvature-constrained geometric characterization and finite-law collapse (Theorems 8–10).** Bipartite quadratic interpolation combined with Helly affine panel systems characterizes calibration, attained indirect elicitation, and prescribed regret rates under any curvature window $0 \le m < M$. For finitely many laws, convex, finite polyhedral, smooth, and smooth strongly convex calibration dimensions coincide.

## Proof Map

| Component | Lean Modules (`SmoothRates/`) | Key Declarations |
|---|---|---|
| Polyhedral slack rounding & Moreau smoothing (Thm. 1) | `Projection.lean`, `Round.lean`, `Moreau.lean`, `Polyhedral.lean` | `Projection.round`, `Polyhedral.shrink`, `Polyhedral.robust`, `Moreau.formula`, `Polyhedral.smooth` |
| Strict convexity +1 law & recession quotient (Thm. 2) | `Unique.lean`, `Tie.lean`, `Escape.lean`, `Limit.lean`, `Bump.lean`, `Quotient.lean`, `Strict.lean` | `Single.localize`, `Tie.no_unique`, `Escape.escape_support`, `Limit.Recedes.transfer`, `Bump.lift_transfer`, `Quotient.nowhere`, `Model.plus_one`, `Model.smooth_plus_one` |
| Nonsmooth strong-convexity floor (Thm. 3) | `Power.lean`, `Strong.lean`, `Quotient.lean` | `Power.root_floor`, `Strong.strong_min`, `Quotient.no_strong` |
| Ordinal quantile flag & constructions (Thm. 4) | `Flags.lean`, `Endpoints.lean`, `Ordinal.lean`, `OrdinalStrict.lean`, `Pinball.lean`, `Strong.lean`, `Results.lean` | `Single.flag`, `Ordinal.lower`, `OrdinalStrict.one_endpoint`, `OrdinalStrict.single_lower`, `OrdinalStrict.strict_fast_lower`, `Pinball.scalar_smooth`, `Strong.Ordinal.sharp`, `Ordinal.dimensions` |
| Inverse-scale tangent & polyhedral list bounds (Thms. 5–6) | `Tangent.lean`, `Fan.lean`, `PolyRank.lean` | `Tangent.clash`, `Tangent.rank`, `Polyhedral.list`, `Tangent.list_rank` |
| Tagged confidence shells separation (Thm. 7) | `Shells.lean`, `Scalar.lean`, `Linear.lean`, `ShellRank.lean`, `Results.lean` | `Shells.lower`, `Shells.root_rate`, `Shells.linear_rate`, `Shells.poly_lower`, `Shells.dimensions` |
| Curvature interpolation, programs & finite collapse (Thms. 8–10) | `Geometry.lean`, `Quadratic.lean`, `Envelope.lean`, `Interpolation.lean`, `Programs.lean`, `Finite.lean` | `Interpolation.window_iff`, `Interpolation.iff_loss`, `Interpolation.pairwise`, `Programs.test_iff`, `Programs.rate_iff`, `Finite.finite_iff`, `Finite.finite_transfer` |

## Prerequisites and Reproduction

**Inputs and dependencies.** This paper is purely mathematical and has no external datasets or trained model weights. The Lean 4 formalization depends on:
- Lean 4 toolchain `leanprover/lean4:v4.33.0` (`lean-toolchain`),
- Pinned public `mathlib4` at tag `v4.33.0` (`lake-manifest.json`, Apache-2.0, `leanprover-community/mathlib4`, plus its pinned public dependencies `batteries`, `aesop`, `Qq`, `proofwidgets`, `importGraph`, `LeanSearchClient`, `plausible`, `Cli`),
- Local companion source library `ConvexReports` at `../../elicitation/06-convex-surrogate-complexity` (read-only source import; build artifacts remain local to this folder),
- Local audit module `Seinari/Audit.lean` (verifying every declaration in every imported project module transitively against standard axioms only).

**One-command verification:**

```sh
./run.sh
```

`run.sh` fetches the pinned Mathlib4 cache (`lake exe cache get`) if not already present, prints the Lean toolchain version, compiles `Seinari`, the imported `ConvexReports` modules, and all `SmoothRates` modules under `--trust=0` (configured in `lakefile.toml`), and executes `lake env lean --trust=0 Audit.lean`.

**Manual verification commands:**

```sh
lake exe cache get
lake env lean --version
lake build
lake env lean --trust=0 Audit.lean
```

**Rebuilding the PDF from LaTeX:**

```sh
pdflatex -interaction=nonstopmode PAPER.tex
pdflatex -interaction=nonstopmode PAPER.tex
```

## Limitations and Scope

- All theorems are conditional (pointwise in distribution) decision-theoretic statements. Statistical estimation additionally requires measurable decision rules and control of hypothesis-class approximation and estimation errors.
- Theorem 1 starts from a finite polyhedral loss and permits the smoothness constant $2M$ to grow as $\alpha \uparrow 1$; extending same-dimension smoothing to arbitrary non-polyhedral convex losses remains open.
- Theorem 7 uses a restricted family of full-support distributions with an excluded center and a scale-sensitive decoder; whether changing the transfer exponent alone forces a larger unrestricted convex dimension on a full finite simplex is a separate open question.
- Dimensions count real prediction coordinates, not decoder runtime or sample complexity.

## Licensing and Provenance

First-party code and Lean 4 formalizations in this directory are governed by the repository's root `LICENSE`, and first-party manuscripts and documentation (`PAPER.pdf`, `PAPER.tex`, `PAPER.md`, `README.md`, `PROOF_NOTE.md`, `LITERATURE.md`) are governed by the repository's root `LICENSE-PAPERS`. Third-party Lean dependencies fetched via `lake-manifest.json` (Lean 4 and Mathlib4 `v4.33.0` and transitive libraries) are public upstream packages under their respective open-source licenses (predominantly Apache-2.0). No third-party datasets or weights are included.
