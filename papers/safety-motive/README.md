# Possibilistic Safety Motives: Operator-Algebraic Representation and Universal Factorization

**Research Note (Formalization Package)** · Seinari Research · December 2026

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Prior Art](LITERATURE.md) · [Lean Root](SafetyMotive.lean) · [Audit](Audit.lean)

## Scope

This package is a **formal research note** presenting three machine-checked Lean 4.33.0 (`--trust=0`) modules (`SafetyMotive.Experiment`, `SafetyMotive.Agency`, `SafetyMotive.Factorization`; 4 modules including the root import, 312 declarations, 161 theorems, standard axioms only) establishing a possibilistic (set-valued, worst-case) comparison and universal-factorization theory for closed-loop decision systems:

1. **Mask-commuting task-transformer algebra** ([`SafetyMotive/Experiment.lean`](SafetyMotive/Experiment.lean)): defines ambiguity tasks `Task W` (downward-closed families of sets of worlds containing all subsingletons) and the ordered algebra `SafetyMotiveCat W` of monotone, top-preserving endomaps `run : Task W → Task W` commuting with all masks (`localize : run (K.mask C) = (run K).mask C`), with derived root determination (`root`, `le_iff_root`), extensivity (`extensive`), finiteness when `W` is finite, and algebraic combinators `seq`, `join`, `meet`, and `restrictTo`.
2. **Closed-loop agencies, full abstraction, and canonical compilation** ([`SafetyMotive/Agency.lean`](SafetyMotive/Agency.lean)): defines the non-thin category `Agency W` of total closed feedback loops with plan-compiler / world-blind-decoder simulations `Sim A B`, world-change pullback `shift f`, and combinators `choose`, `glue`, and `seq`. Proves the possibilistic Blackwell comparison theorem (`comparison`: `A.motive ≤ B.motive ↔ Nonempty (A ⟶ B)` under `[Nonempty W]`), bisimulation characterization (`bisim_iff`), exact homomorphisms for `choose`/`glue`/`seq` (`motive_choose`, `motive_glue`, `motive_seq`), exact surjectivity via a canonical normal implementation (`SafetyMotiveCat.compile`, `representation`, `compile_section`, `finite_implementation`), and naturality of world shifts (`shift_natural`).
3. **Universal factorization into arbitrary and ordered target categories** ([`SafetyMotive/Factorization.lean`](SafetyMotive/Factorization.lean)): defines `Stable Φ := ∀ A, Mono (Φ.map (Agency.fold A))` (cancellability of folding duplicate plan menus) without mentioning motives, tasks, or bisimulation. Proves that `Stable Φ` is equivalent to identifying all parallel simulations (`stable_iff_parallel`) and is necessary and sufficient for factorization up to natural isomorphism `Φ ≅ SafetyMotive W ⋙ R` in any target category `C` (`universal_factorization`), with canonical uniqueness of the lifted comparison isomorphism (`canonical_iso`). For partially ordered targets `L`, proves strict uniqueness `∃! R, Φ = SafetyMotive W ⋙ R` without any stability assumption (`unique_realization`) and automatic preservation of `join`, `meet`, and `seq` (`algebraic_factorization`).

## Explicit Assumptions and Limits

- **Possibilistic (set-valued / worst-case) semantics only.** Unlike classical Blackwell comparison of stochastic kernels, `Agency W` models nondeterministic support cells `cell p o : Set W` with worst-case terminal serviceability (`∀ o, K.ok (D ∩ cell p o)`). No probabilities, randomized strategies, or expected-loss risk functionals are formalized.
- **No concrete safety realizations or obstruction witnesses yet.** The formalization proves the general representation and universal-factorization theorems, but does **not yet** instantiate concrete safety realization functors (such as oversight capacity, debate error amplification, or shutdown corrigibility) or exhibit an explicit morphism/obstruction in `SafetyMotiveCat W` evaluated across multiple realizations.
- **Public-channel reduction of feedback loops.** Although `Agency W` carries an explicit `Feedback` loop certified by `closed : cell p o = loop.support p o`, `Agency.port` shows every total covering family `cell` is realized by a trivial one-move loop; consequently `Agency W` modulo `Bisim` depends only on the public cover family `cell p o`, not on internal state-space complexity.
- **Thin motive category and `[Nonempty W]`.** `SafetyMotiveCat W` is a partial order (thin category), and full abstraction (`comparison`), `universal_factorization`, `canonical_iso`, `unique_realization`, and `algebraic_factorization` require `[Nonempty W]`.

## Proof Map

| Module | Key definitions and theorems | Role |
|---|---|---|
| [`SafetyMotive/Experiment.lean`](SafetyMotive/Experiment.lean) | `Task`, `mask`, `SafetyMotiveCat`, `root`, `le_iff_root`, `extensive`, `seq`, `join`, `meet`, `restrictTo` | Intrinsic mask-commuting task-transformer algebra |
| [`SafetyMotive/Agency.lean`](SafetyMotive/Agency.lean) | `Feedback`, `Agency`, `Sim`, `Bisim`, `pull`, `shift`, `choose`, `glue`, `seq`, `envelope`, `motive`, `data_processing`, `comparison`, `bisim_iff`, `SafetyMotive`, `compile`, `representation`, `Compile`, `compile_section`, `Shift`, `shift_natural` | Non-thin category of closed-loop agencies, full abstraction, and canonical realization |
| [`SafetyMotive/Factorization.lean`](SafetyMotive/Factorization.lean) | `left`, `right`, `copair`, `fold`, `different_tags`, `Stable`, `stable_iff_parallel`, `factorIso`, `universal_factorization`, `canonical_iso`, `unique_realization`, `algebraic_factorization` | Universal factorization in arbitrary and ordered categories |
| [`SafetyMotive.lean`](SafetyMotive.lean) | Root import aggregating all three modules | Library entry point |
| [`Seinari/Audit.lean`](Seinari/Audit.lean), [`Audit.lean`](Audit.lean) | `Seinari.auditProject` | Transitive axiom and module-count audit |

## Reproduce

### Prerequisites

- Lean 4 toolchain `leanprover/lean4:v4.33.0` (managed automatically by `elan` via [`lean-toolchain`](lean-toolchain))
- Network access on a fresh machine to fetch pinned public `mathlib` `v4.33.0` prebuilt cache via `lake exe cache get` (dependencies pinned in [`lake-manifest.json`](lake-manifest.json))

### One-Command Verification

```sh
./run.sh
```

`run.sh` fetches the pinned public Mathlib cache if `.lake/packages/mathlib` is absent, builds all local libraries (`Seinari`, `SafetyMotive`) with `moreLeanArgs = ["--trust=0"]` as configured in [`lakefile.toml`](lakefile.toml), and executes `lake env lean --trust=0 Audit.lean`.

### Verified Audit Output

```text
SafetyMotive: 4 modules, 312 declarations, 161 theorems; axioms [Quot.sound, Classical.choice, propext]
```

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, and zero `unsafe` escapes.

## Provenance and Third-Party Dependencies

All Lean proof files in `SafetyMotive/` and the companion manuscript are original first-party work by Seinari Research. Third-party dependencies are fetched from public upstream repositories pinned in [`lake-manifest.json`](lake-manifest.json): Lean 4 and Mathlib `v4.33.0` (Apache-2.0) and their standard Mathlib dependencies (`batteries`, `Qq`, `aesop`, `proofwidgets`, `importGraph`, `LeanSearchClient`, `plausible`, `Cli`). Repository-level licenses govern all first-party content.
