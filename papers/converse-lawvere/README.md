# Topological Obstructions, Filter-Probe Models, and Sharpness for the Converse Lawvere Problem

Does there exist a topological space $X$ and a jointly continuous map $f : X \times X \to [0, 1]$ whose rows $\{f(x, \cdot) : x \in X\}$ exhaust $C(X, [0, 1])$? Posed by Scott Garrabrant (2017) following Qiaochu Yuan (2013, 2017), the **Converse Lawvere Problem** (`MainConjecture` / `HasLawvereDomain unitInterval`) remains **open in ZFC**.

This standalone release provides a machine-checked Lean 4.33.0 (`--trust=0`) formalization of six groups of results narrowing the topological frontier—an exact filter-probe equivalence, clopen-separation obstructions, a countably compact obstruction, a paracompact Hausdorff obstruction (covering all metric spaces and Lindelöf regular Hausdorff spaces), a product-retract/$C^*$-embedding obstruction, and a sharpness witness showing that diagonal joint continuity is achievable once the Hausdorff hypothesis is dropped.

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Prior art & literature](LITERATURE.md) · [Lean entry point](ConverseLawvere.lean)

## Main Results

All results below are formalized in Lean 4.33.0 under `--trust=0` using only the standard axioms `[propext, Classical.choice, Quot.sound]`. Throughout, $I = [0, 1]$ carries its standard Euclidean topology, `ContinuousDiag f` is continuity of $x \mapsto f(x, x)$, `JointlyContinuousDiag f` is continuity of $(x, y) \mapsto f(x, y)$ at every diagonal point $(x, x)$, `JointlyContinuous f` is continuity on all of $X \times X$, and `SurjectivityCondition f` is $\forall h \in C(X, I),\, \exists x \in X,\, f(x, \cdot) = h$.

1. **Centered filter-probe equivalence (`hasLawvereDomain_iff_nonempty_model`, `Model.realize`).** `MainConjecture` holds in $\mathbf{Top}$ if and only if there exists a type $A$ carrying a centered filter-probe `Model A` (probes `(pt, lim)` with `pure pt ≤ lim` containing all principal probes, pairwise joint convergence of `eval`, and scalar coverage). The realized topology on `m.test` is always $T_0$ and fails $T_1$ whenever any non-principal probe exists.
2. **Clopen-separation obstructions (`not_clopenSep_diag` and six corollaries).** No space admitting a clopen separator between $\{x : f(x,x) \le 1/3\}$ and $\{x : f(x,x) \ge 2/3\}$ satisfies `SurjectivityCondition f` (no continuity assumption needed). Under `ContinuousDiag f`, this rules out extremally disconnected spaces (`not_extremallyDisconnected`), $P$-spaces (`not_pSpace`), strongly zero-dimensional spaces (`not_stronglyZeroDimensional`), Lindelöf spaces with a clopen basis (`not_lindelof_clopenBasis`), Baire space $\mathbb{N}^\mathbb{N}$ (`not_baireSpace`), and every Cantor cube $\{0, 1\}^\iota$ (`not_cantorCube`).
3. **Countably compact obstruction (`not_countablyCompact`).** No countably compact space $X$ (with zero separation axioms and assuming only separate continuity of $f$) admits a surjection onto $C(X, I)$. This rules out all compact spaces, all $\Sigma$-products of compact or countably compact spaces, $\omega_1$, and the long line, and is strictly incomparable with the upstream $\sigma$-compact obstruction.
4. **Paracompact Hausdorff, metric, and Lindelöf regular obstructions (`not_paracompact_t2`, `not_metricSpace`, `not_lindelof_regular_t2`).** Under only `JointlyContinuousDiag f` and `SurjectivityCondition f`, no paracompact Hausdorff space admits a witness. By Stone's theorem this rules out every metric space of arbitrary cardinality; by a self-contained Lean proof of Morita's theorem (`paracompactSpace_of_lindelof_regular`) it rules out every Lindelöf regular Hausdorff ($T_3$) space, and hence every paracompact Hausdorff manifold and every CW complex.
5. **Product-retract and $C^*$-embedding obstructions (`not_cStar_embed_unitInterval`, `not_retract_prod_unitInterval`).** No Lawvere domain $X$ for $I$ admits a continuous $s : X \times I \to X$ with $s^* : C(X, I) \to C(X \times I, I)$ surjective; in particular, $X \times I$ is never a retract of $X$. The proof constructs an explicit fixed-point-free continuous self-map `shiftNoFix : C(I, I) → C(I, I)` (`continuous_shiftNoFix`, `shiftNoFix_ne`).
6. **Sharpness of diagonal joint continuity (`exists_jointlyContinuousDiag`).** Dropping the paracompact Hausdorff hypothesis in Theorem 4 makes `JointlyContinuousDiag f`, right-factor continuity $\forall x,\, \mathrm{Continuous}(f(x, \cdot))$, `ContinuousDiag f`, and `SurjectivityCondition f` simultaneously achievable on a non-$T_1$ topology on $X = C(I, I)$ with $f(h, k) = h(\mathrm{fp}(k))$.

## Proof Map

| Paper result | Lean file | Lean declaration(s) |
|---|---|---|
| 1D fixed-point property on $I$ | [ConverseLawvere/Defs.lean](ConverseLawvere/Defs.lean) | `hasFixedPoints_unitInterval` |
| Theorem 1 (Filter-probe equivalence) | [ConverseLawvere/NewObstructions.lean](ConverseLawvere/NewObstructions.lean) | `Model.embed_lim`, `Model.forget_lim`, `Model.realize`, `hasLawvereDomain_iff_nonempty_model` |
| Theorem 2 & Corollary 1 (Clopen separation) | [ConverseLawvere/NewObstructions.lean](ConverseLawvere/NewObstructions.lean) | `not_clopenSep_diag`, `not_extremallyDisconnected`, `not_pSpace`, `not_stronglyZeroDimensional`, `not_lindelof_clopenBasis`, `not_baireSpace`, `not_cantorCube` |
| Theorem 3 (Countably compact obstruction) | [ConverseLawvere/NewObstructions.lean](ConverseLawvere/NewObstructions.lean) | `not_countablyCompact` |
| Lemma 1 (Point-finite SDR) | [ConverseLawvere/NewObstructions.lean](ConverseLawvere/NewObstructions.lean) | `exists_injective_mem_of_pointFinite_infinite` |
| Theorem 4, Lemma 2 & Corollary 2 (Paracompact $T_2$, metric, Lindelöf $T_3$) | [ConverseLawvere/NewObstructions.lean](ConverseLawvere/NewObstructions.lean) | `jointlyContinuousDiag_of_jointlyContinuous`, `not_paracompact_t2`, `not_metricSpace`, `paracompactSpace_of_lindelof_regular`, `not_lindelof_regular_t2` |
| Lemma 3, Theorem 5 & Corollary 3 (Product / retract obstruction) | [ConverseLawvere/NewObstructions.lean](ConverseLawvere/NewObstructions.lean) | `continuous_shiftNoFix`, `shiftNoFix_ne`, `not_cStar_embed_unitInterval`, `not_retract_prod_unitInterval` |
| Theorem 6 (Sharpness witness) | [ConverseLawvere/NewObstructions.lean](ConverseLawvere/NewObstructions.lean) | `exists_jointlyContinuousDiag` |
| Project-wide axiom audit | [Audit.lean](Audit.lean) | `Seinari.auditProject \`ConverseLawvere` + `#print axioms` |

## Reproduce

**Prerequisites:** [elan](https://github.com/leanprover/elan) (which automatically installs the pinned toolchain `leanprover/lean4:v4.33.0` from [lean-toolchain](lean-toolchain)) and network access on first run to fetch the pinned public Mathlib v4.33.0 binary cache via `lake exe cache get`. No private infrastructure, external workspace, or data files are required.

From this directory:

```sh
./run.sh
```

`./run.sh` fetches the pinned Mathlib v4.33.0 cache if `.lake/packages/mathlib/.lake/build` is absent, builds `Seinari` and `ConverseLawvere` with `moreLeanArgs = ["--trust=0"]` (configured in [lakefile.toml](lakefile.toml)), and runs `lake env lean --trust=0 Audit.lean`. The audit verifies every declaration in the `ConverseLawvere` import closure (3 modules, 119 declarations, 70 theorems) and prints the axioms of all 24 public theorems and lemmas (`[propext, Classical.choice, Quot.sound]` only).

To rebuild `PAPER.pdf` from `PAPER.tex` (requires `pdflatex` with standard TeX Live packages `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `array`, `lmodern`, `microtype`, `hyperref`, `geometry`):

```sh
pdflatex -interaction=nonstopmode PAPER.tex && pdflatex -interaction=nonstopmode PAPER.tex
```

## Limits and Open Frontier

- `MainConjecture` (`HasLawvereDomain unitInterval`) remains open in ZFC. Neither a positive solution nor a general refutation is claimed.
- Combining the upstream $\sigma$-compact obstruction with Theorems 1–6 shows any witness $(X, f)$ must be non-$\sigma$-compact, non-countably-compact, non-paracompact-Hausdorff, non-extremally-disconnected, non-$P$-space, non-strongly-zero-dimensional, and cannot admit $X \times I$ as a retract. Surviving candidate classes include non-paracompact non-countably-compact Hausdorff manifolds (such as the Prüfer surface) and non-$T_1$ spaces.
- The categorical comparison with convergence spaces ($\mathbf{Conv}$) and Choquet/pseudotopological spaces ($\mathbf{PsTop}$) in Section 3 is mathematical prose; those categories are not formalized in Lean.
- No empirical experiments, datasets, or model weights are used in this paper.

## Provenance and Third-Party Dependencies

- **Lean 4 & Mathlib4 (`v4.33.0`):** Public dependencies pinned by commit hash in [lake-manifest.json](lake-manifest.json) (`leanprover-community/mathlib4` at `db584cd6d46c92f209a44c0f1c829460d327499d`, Apache-2.0) and fetched on demand by Lake. No third-party proof files, datasets, or weights are vendored.
- **Problem statement provenance:** The mathematical problem is due to Scott Garrabrant (2017) following Qiaochu Yuan (2013, 2017). The Lean 4 target predicates in [ConverseLawvere/Defs.lean](ConverseLawvere/Defs.lean) follow the standard mathematical formulation and match the target signatures of [`harfe/ai-safety-math-lean4`](https://github.com/harfe/ai-safety-math-lean4) (commit `ceb3d544122acca3ccf027df9d3f35303b482901`); no code from `harfe/ai-safety-math-lean4` is copied or vendored.
