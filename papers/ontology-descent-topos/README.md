# When Does a Latent Value Survive an Ontology Change?

**Fibre-constancy, latent-lift realizability in nonabelian Čech $H^1$, functorial observation refinement, and interventional identification**

*Seinari Research — December 2026*

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Literature Review](LITERATURE.md) · [Lean Entry Point](Grounding.lean) · [Verification Script](run.sh)

## Overview

When does a group-valued latent predicate $P : \mathrm{State}(X) \to G$ on a reference model $X$ survive an ontology change to an empirically adequate rival model $Y$? This repository contains the standalone manuscript and a Lean 4.33.0 + Mathlib v4.33.0 formalization characterizing natural state translation across adequate models, Grothendieck descent on the empirical causal site, exact latent-lift realizability inside Mathlib's nonabelian Čech cohomology $H^1$, functorial observation refinement, and interventional identification of a rival ontology's own physical predicate.

## Main Theorems

- **Fibre-constancy boundary on all adequate and noninjective models (`Lemma 1`, `Theorem 1b`, [`Grounding/Descent.lean`](Grounding/Descent.lean), [`Grounding/Identification.lean`](Grounding/Identification.lean)).** A latent group-valued predicate admits a unique natural state translation across empirically adequate models iff it is constant on present-reading fibres (`Latent.natural_iff_factors`, `Latent.factors_iff`). Deleting the empirical quotient `record X` and every injective-reading model does not relax this boundary: equal-reading fibre products `pair Y Z` remain inside `NonInjectiveAdequate X`, so existence, uniqueness, and fibre-constancy stay equivalent whenever `obs_X` is noninjective (`noninjective_exists_iff_fibreConstant`, `noninjective_unique_iff_fibreConstant`).
- **Ontology invariance iff Grothendieck descent iff trivial Čech $H^1$ (`Theorems 2–3`, [`Grounding/Descent.lean`](Grounding/Descent.lean), [`Grounding/Obstruction.lean`](Grounding/Obstruction.lean)).** Given sparse pins (one per weak component) and relative trial increments, unique natural translation is equivalent to Grothendieck descent on the empirical causal site `J` (`ontologyInvariance_iff_descent`, `translation_iff_matching`) and to triviality of a fixed-cover obstruction class $[\gamma] = 1$ in Mathlib's `PresheafOfGroups.H1` (`Latent.translation_iff_H1`, `Latent.descent_iff_H1`, `Latent.cover_independence`).
- **Anchored gain-graph presentation and spanning-tree normalization (`Theorem 4`, [`Grounding/Realization.lean`](Grounding/Realization.lean)).** On the canonical elementary cover, `S.ElemH1 G` is canonically pointed-equivalent to pin-anchored observed-graph gains modulo pin-fixing vertex switching (`Pinned.elemH1EquivGainClass`). For a single pinned reading with a rooted spanning tree, direct spanning-tree normalization recovers the anchored cycle-rank count $|G|^{|E(X)| - (|V(X)| - 1)}$ (`RootedTree.treeClassification`, `RootedTree.tree_class_count`).
- **Exact latent-lift realizability and functorial observation refinement (`Theorems 5–6`, [`Grounding/Realization.lean`](Grounding/Realization.lean), [`Grounding/Recurrent.lean`](Grounding/Recurrent.lean)).** For general recurrent lifts, the classes realized by locally soluble latent targets equal the exact pullback kernel $\ker(\mathrm{obs}^* : H^1(X) \to H^1(X_{\mathrm{full}}))$, characterized by vanishing pin-to-pin holonomy along every projected latent walk (`Pinned.realizable_iff_pullback_full_eq_one`, `Pinned.realizable_iff_latent_holonomy_one`). Any observation coarsening $q : O_1 \to O_2$ induces a functorial pointed pullback $q^*$ obeying the exact preimage law $\mathrm{Realizable}(X_C) = (q^*)^{-1}(\mathrm{Realizable}(X_F))$ (`Pinned.realizable_coarsen_iff`, `Pinned.repaired_iff_kernel`).
  - *Four-state orbit (`Grounding/Recurrent.lean`):* $H^1 \simeq G$ with realizability $h^2 = 1$: $C_2$ realizes $2/2$ classes ($4/8$ targets), $C_3$ realizes $1/3$ ($3/27$ targets, forcing **every** locally soluble $C_3$-target to descend despite $|H^1| = 3$), and noncommutative $S_3$ realizes $4/6$ ($24/216$ targets).
  - *Eight-state binary-counter tower over $S_4$ (`Grounding/Recurrent.lean`):* $q^*(h) = h^2$ yields $16/24$ coarse realizable classes, $10$ in $\ker(q^*)$ ($9$ repaired), $10$ fine realizable classes ($6$ single transpositions unlocked outside $\mathrm{im}(q^*)$), and non-uniform fibres of sizes $10, 2, 0$, refuting any general product splitting outside branching sensors (`tower_S4_structure`, `tower_S4_no_product_splitting`).
- **Interventional identification vs. matching indistinguishability (`Theorem 7`, [`Grounding/Identification.lean`](Grounding/Identification.lean), [`Grounding/Examples.lean`](Grounding/Examples.lean)).** When $[\gamma] = 1$, sparse rival anchor agreement (`AnchorProtocol`) plus intervention-increment faithfulness (`IncrementFaithful`) force the unique natural translator to recover a rival ontology's own physical predicate on every state without any state-correspondence map $Y \leftrightarrow X$ (`identifies_faithful_rival`, `identifies_faithful_rival_of_H1`). Withdrawing anchors leaves an exact $|G|$-fold shift ambiguity (`shift_injective`); withdrawing increment faithfulness lets an inverted-relay vault match all paired readings and branch names while defeating natural transport on all 8 terminal states (`Vault.antiVault_defeats_natural_translation`).
- **Branching sensors, section dependence, and exact vault counts (`Theorems 8–9`, [`Grounding/Branching.lean`](Grounding/Branching.lean), [`Grounding/Experiment.lean`](Grounding/Experiment.lean), [`Grounding/Orbit.lean`](Grounding/Orbit.lean), [`Grounding/Examples.lean`](Grounding/Examples.lean)).** For branching sensors, $H^1(r; G)$ has cardinality $|G|^{|B|-|D|}$ with full realizability and splits as $H^1(q \circ r; G) \simeq H^1(r; G) \times H^1(q; G)$; the residual factor is canonical and the complement is canonical on $\ker(q^*)$ (`complement_canonical_on_kernel`) but section-dependent away from $\ker(q^*)$ (`SectionDependence.section_changes_complement`). In the vault experiment, $64$ coarse classes split into $1$ initially trivial, $3$ repaired, and $60$ still obstructed (uniform fibre size $4$ over $16$ fine classes; $256$ Boolean targets split into $4$, $12$, and $240$).

## Proof Map

| Module | Explicit Thms | Scope & Key Declarations |
|---|---:|---|
| [`Grounding/Site.lean`](Grounding/Site.lean) | 3 | Empirical site `WorldModelSite`, Grothendieck topology `J`, sheaf lemma `Rule.isSheaf` |
| [`Grounding/Descent.lean`](Grounding/Descent.lean) | 11 | Natural translation, `record`, `Latent.natural_iff_factors`, `ontologyInvariance_iff_descent` |
| [`Grounding/Obstruction.lean`](Grounding/Obstruction.lean) | 10 | Gauge sheaf `P.gauges`, torsor cocycle, `Latent.translation_iff_H1`, `cover_independence` |
| [`Grounding/Realization.lean`](Grounding/Realization.lean) | 46 | Gain-graph equivalence `elemH1EquivGainClass`, `RootedTree.tree_class_count`, `pullback`, `realizable_iff_pullback_full_eq_one`, `realizable_coarsen_iff` |
| [`Grounding/Recurrent.lean`](Grounding/Recurrent.lean) | 19 | 4-state orbit ($C_2, C_3, S_3$) and 8-state binary-counter tower over $S_4$ (`tower_S4_structure`, `tower_S4_no_product_splitting`) |
| [`Grounding/Identification.lean`](Grounding/Identification.lean) | 12 | Noninjective fibre-product boundary (`noninjective_unique_iff_fibreConstant`), `identifies_faithful_rival`, `shift_injective` |
| [`Grounding/Branching.lean`](Grounding/Branching.lean) | 13 | Branching sensor classification `Sensor.classification`, `realizes_all`, `trivial_iff` |
| [`Grounding/Experiment.lean`](Grounding/Experiment.lean) | 11 | Branching splitting `Sensor.split`, `complement_canonical_on_kernel`, exact fibre/repaired/target counts |
| [`Grounding/Orbit.lean`](Grounding/Orbit.lean) | 11 | 4-state vs. 2-state recurrent shift (`all_predictions`, `hidden_forever`, `passive_nontrivial`, `intervention_restores`) |
| [`Grounding/Examples.lean`](Grounding/Examples.lean) | 18 | Vault camera counts (`class_counts`, `repaired_and_target_counts`), `antiVault_defeats_natural_translation`, `SectionDependence` |
| [`Grounding.lean`](Grounding.lean) | 0 | Bundled `Sheaf` objects (`Rule.asSheaf`, `Latent.calibrationSheaf`) |
| [`Audit.lean`](Audit.lean) | — | Source-tree completeness, forbidden-marker check, and transitive axiom audit |

## Prerequisites and Reproduction

**Prerequisites:** Lean `4.33.0` (`elan` + `lake`, matching [`lean-toolchain`](lean-toolchain)). Dependencies are pinned public Git packages (`mathlib` `v4.33.0` and its transitive dependencies in [`lake-manifest.json`](lake-manifest.json)); no datasets, model weights, or private packages are required.

From this directory:

```sh
./run.sh
```

On a fresh machine without a populated `.lake/packages/mathlib`, `./run.sh` first runs `lake exe cache get` for the required Mathlib modules, then executes:
1. `LEAN_NUM_THREADS=2 lake build Grounding` (compiled with `moreLeanArgs = ["--trust=0"]` in [`lakefile.toml`](lakefile.toml)).
2. `lake env lean --trust=0 --threads=2 Audit.lean` (verifies module coverage against the source tree, rejects `sorry`/`admit`/`native_decide`/custom axioms, and checks transitive axioms for all declarations).

**Verified counts (Lean 4.33.0 + Mathlib v4.33.0, `--trust=0`):** 11 modules, 938 declarations, 468 theorem declarations (145 top-level `theorem` statements and 9 `private theorem` helpers in source, 154 explicit source theorems total), 0 custom axioms, 0 forbidden markers; dependency union `[Quot.sound, Classical.choice, propext]`.

## Provenance and Licensing

All Lean 4 sources, scripts, and manuscripts in this directory are original first-party work by Seinari Research. Build-time public Lean dependencies are Mathlib v4.33.0 and its pinned transitive packages (Apache-2.0) fetched via Lake from public Git repositories; no third-party code, datasets, or model weights are vendored. Root repository licenses govern first-party code and manuscripts.

## Scope and Limitations

The theorems hold for deterministic or relational support-adequacy protocols with group-valued state predicates. Empirical adequacy compares support sets $(V(X), E(X))$, not full probability distributions (though the recurrent `Orbit` counterexample preserves all finite passive observation sequences). Naturality applies to memoryless state translators `State(Y) → G`; stateful reporters logging intervention histories require enlarging the observation alphabet $O$. Recovering a rival ontology's own physical truth predicate requires externally justified anchor agreement (`AnchorProtocol`) and increment faithfulness (`IncrementFaithful`); Theorem 7 proves both are necessary.
