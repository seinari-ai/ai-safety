# Galois Invariance, Relational Reconstruction, and Proxy-Invisible KL Tilts

**Research Note (Formalization Package)** · Seinari Research · December 2026

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Prior Art](LITERATURE.md) · [Lean Root](Drift.lean) · [Audit](Audit.lean)

## Scope

This package is a **formal research note** rather than a completed benchmark or end-to-end alignment manuscript. It preserves and verifies four standalone Lean 4.33.0 (`--trust=0`) modules establishing:

1. **Action-groupoid Galois characterization and $k$-local hulls** ([`Drift/Action.lean`](Drift/Action.lean)): for any set $S \subseteq \mathrm{Perm}(X)$ of invertible updates, exact-value preservation along forward runs equals invariance along arrows of the action groupoid $\mathrm{DriftGroupoid}(S)$ (`galois`); all-arity stable relations stand in a contravariant Galois correspondence with generated subgroups (`antitone_iff`); and preserving all stable relations of arity at most $k$ is equivalent to $k$-local agreement with the generated group (`respects_iff`), yielding a descent criterion (`program_of_descent`, `subobject_generators`).
2. **Categorical automorphism reconstruction** ([`Drift/Reconstruction.lean`](Drift/Reconstruction.lean)): for any arity predicate $A : \mathrm{Type} \to \mathrm{Prop}$ containing `Unit`, the category `View S A` of $A$-arity stable relations with coordinate-substitution morphisms and its faithful forgetful functor `fibre S A : View S A ⥤ Type` reconstruct the observable hull as a genuine group isomorphism `hull S A ≃* Aut (fibre S A)` (`View.reconstruction`), and unbounded arities recover `Programs S ≃* Aut (fibre S (fun _ => True))` (`View.fullReconstruction`).
3. **Coarse-verifier hidden-policy model and KL-regularized tilts** ([`Drift/Policy.lean`](Drift/Policy.lean)): in a three-logit state $(x, u, z)$ with acceptance probability $\sigma(x)$, shifted-subpopulation exposure $\sigma(x)\sigma(u)$, and harmful-response logit $z$, the unique global maximizer of the exposed KL-regularized Bernoulli objective is the logit shift `tilt r : Perm State` (`unique_KL_update`, `reweight`, `tilt_optimal`), which leaves the observable pass/fail and routine probabilities unchanged (`tilt_invisible`) while strictly increasing true harm whenever $r(x,u) > 0$ (`tilt_harms`).
4. **Finite-width descent for odds-polynomial scores** ([`Drift/Interpolation.lean`](Drift/Interpolation.lean)): polynomials in acceptance odds $p(e^x)$ are identifiable from their induced functions (`score_injective`), interpolate arbitrary values on any finite node set $A$ with degree strictly below $|A|$ (`interpolate_on`), and satisfy a $(d+1)$-local-to-global descent theorem over arbitrary (possibly infinite) index types with repeated node values (`anchors`, `polynomial_descent`).

## Explicit Assumptions and Limits

- **Invertible generators and exact-value preservation.** `Drift.Action` models primitive updates as permutations `S : Set (Perm X)`. For predicates `P : X → Prop`, `PreservedUnder S P` requires exact truth-value preservation (`P y = P x`), not merely forward implication (`P x → P y`), which need not be constant along group inverses. Non-invertible optimization steps (such as projection, clipping, or general gradient descent on non-bijective maps) are outside the group-completion model.
- **Unlinked bridge between abstract Galois theory and concrete tilts.** The four modules compile together cleanly, and `Drift.Policy` and `Drift.Interpolation` build on `Drift.Action`, but the formalization does **not yet** instantiate a concrete `S : Ops State` of odds-polynomial `tilt` updates, prove that `polynomial_descent` implies `hull S (width (d+1)) = Programs S`, or compute explicit drift groupoids for additional optimizer families (such as SGD/min-norm ERM or iterated self-modification).
- **Single-conditional Bernoulli model.** `Drift.Policy` analyzes a four-outcome probability law parameterized by three scalar logits $(x, u, z)$ and an additive score $r(x,u)$ independent of $z$. Extending this to multi-action sequential MDPs or state-coupled dynamics is left open.
- **No empirical experiments or weights.** This package is purely formal mathematics; there are no datasets, trained weights, or empirical benchmarks.

## Proof Map

| Module | Key definitions and theorems | Role |
|---|---|---|
| [`Drift/Action.lean`](Drift/Action.lean) | `Forward`, `Programs`, `DriftGroupoid`, `reversible`, `preserved_iff_programs`, `galois`, `factor`, `Stable`, `Orbit`, `orbit_iff`, `antitone_iff`, `Local`, `Respects`, `respects_iff`, `program_of_descent`, `subobject_generators` | Action groupoid, Galois invariance, $k$-local hull, and descent |
| [`Drift/Reconstruction.lean`](Drift/Reconstruction.lean) | `hull`, `mem_width`, `hull_full`, `View`, `View.fibre`, `View.act`, `View.reconstruction`, `View.fullReconstruction` | Group isomorphism `hull S A ≃* Aut (fibre S A)` |
| [`Drift/Policy.lean`](Drift/Policy.lean) | `State`, `State.law`, `State.obs`, `State.harm_identifies`, `kl`, `kl_strict`, `gibbs_gap`, `unique_KL_update`, `reweight`, `tilt`, `tilt_optimal`, `tilt_invisible`, `tilt_harms` | Coarse verifier, variational KL update, proxy-invisible harmful tilts |
| [`Drift/Interpolation.lean`](Drift/Interpolation.lean) | `Poly`, `score`, `score_injective`, `compile_poly`, `interpolate_on`, `anchors`, `polynomial_descent` | Odds-polynomial interpolation and $(d+1)$-local descent |
| [`Drift.lean`](Drift.lean) | Root import aggregating all four modules | Library entry point |
| [`Seinari/Audit.lean`](Seinari/Audit.lean), [`Audit.lean`](Audit.lean) | `Seinari.auditProject` | Transitive axiom and module-count audit |

## Reproduce

### Prerequisites

- Lean 4 toolchain `leanprover/lean4:v4.33.0` (managed automatically by `elan` via [`lean-toolchain`](lean-toolchain))
- Network access on a fresh machine to fetch pinned public `mathlib` `v4.33.0` prebuilt cache via `lake exe cache get` (dependencies pinned in [`lake-manifest.json`](lake-manifest.json))

### One-Command Verification

```sh
./run.sh
```

`run.sh` fetches the pinned public Mathlib cache if `.lake/packages/mathlib` is absent, builds all local libraries (`Seinari`, `Drift`) with `moreLeanArgs = ["--trust=0"]` as configured in [`lakefile.toml`](lakefile.toml), and executes `lake env lean --trust=0 Audit.lean`.

### Verified Audit Output

```text
Drift: 5 modules, 176 declarations, 108 theorems; axioms [Quot.sound, Classical.choice, propext]
```

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, and zero `unsafe` escapes.

## Provenance and Third-Party Dependencies

All Lean proof files in `Drift/` and the companion manuscript are original first-party work by Seinari Research. Third-party dependencies are fetched from public upstream repositories pinned in [`lake-manifest.json`](lake-manifest.json): Lean 4 and Mathlib `v4.33.0` (Apache-2.0) and their standard Mathlib dependencies (`batteries`, `Qq`, `aesop`, `proofwidgets`, `importGraph`, `LeanSearchClient`, `plausible`, `Cli`). Repository-level licenses govern all first-party content.
