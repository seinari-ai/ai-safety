# When Does a Latent Value Survive an Ontology Change?

**Fibre-Constancy, Latent-Lift Realizability in Nonabelian Čech $H^1$, Functorial Observation Refinement, and Interventional Identification**

*Seinari Research — December 2026*

## Abstract

A state-level translator across empirically adequate models must be constant on present-reading fibres: naturality across state projections exists uniquely if and only if equal readings on the reference model imply equal target values. This semantic boundary survives deleting the empirical quotient and every injective-reading model, because equal-reading fibre products remain inside the noninjective adequate class. Moreover, empirical adequacy alone compares observable supports without constraining a rival ontology's own physical predicate: complementing both vault occupancy and camera relay while allowing an emptying intervention to flip the relay preserves every paired reading and every branch name, yet defeats the unique natural translator on all $8$ terminal states.

We prove nine theorems (plus the baseline fibre-constancy lemma), all machine-checked in Lean 4.33.0 against Mathlib v4.33.0's nonabelian Čech cohomology `PresheafOfGroups.H1` under `--trust=0` for arbitrary relational intervention models and possibly noncommutative groups $G$:

1. **Noninjective fibre-constancy boundary (Lemma 1 & Theorem 1).** Deleting the empirical quotient `record X` and every injective-reading model does not relax fibre-constancy (`NonInjectiveAdequate X`).
2. **Grothendieck descent and complete Čech obstruction (Theorems 2–3).** When sparse pins and relative trial increments are supplied, unique natural translation is equivalent to Grothendieck descent on the empirical causal site and to triviality of a fixed-cover obstruction class $[\gamma] = 1 \in H^1$.
3. **Anchored gain-graph presentation and spanning-tree normalization (Theorem 4).** On the canonical elementary cover, `S.ElemH1 G` is pointed-equivalent to pin-anchored observed-graph gains modulo pin-fixing vertex switching; direct spanning-tree normalization recovers the anchored cycle-rank count $|G|^{|E| - (|V| - 1)}$.
4. **Exact latent-lift realizability and functorial observation refinement (Theorems 5–6).** For general recurrent lifts, the classes realized by locally soluble latent targets equal the exact pullback kernel $\ker(\mathrm{obs}^* : H^1(X) \to H^1(X_{\mathrm{full}}))$, characterized by vanishing pin-to-pin holonomy along projected latent walks. Every coarsening $\mathrm{obs}_C = q \circ \mathrm{obs}_F$ induces a functorial pointed pullback $q^*$ obeying $\mathrm{Realizable}(X_C) = (q^*)^{-1}(\mathrm{Realizable}(X_F))$. On a $4$-state orbit over a $2$-state display, $H^1 \simeq G$ with realizability $h^2 = 1$: $C_2$ realizes $2/2$ classes ($4/8$ targets), $C_3$ realizes $1/3$ ($3/27$ targets, forcing **every** locally soluble $C_3$-target to descend despite $|H^1| = 3$), and noncommutative $S_3$ realizes $4/6$ ($24/216$ targets). On an $8$-state binary-counter tower over noncommutative $S_4$, $q^*(h) = h^2$ realizes $16/24$ coarse classes, puts $10$ in $\ker(q^*)$ ($9$ repaired), realizes $10$ fine classes with only $4$ in $\mathrm{im}(q^*)$ ($6$ single transpositions unlocked), and has non-uniform fibres of sizes $10, 2, 0$, refuting any general product splitting outside branching sensors.
5. **Interventional rival identification vs. indistinguishability (Theorem 7).** Combining $[\gamma] = 1$ with sparse anchor agreement (`AnchorProtocol`) and intervention-increment faithfulness (`IncrementFaithful`) recovers a rival ontology's own physical truth predicate on every state without any state-correspondence map $Y \leftrightarrow X$; withdrawing anchors yields an exact $|G|$-fold shift ambiguity, and withdrawing increment faithfulness yields the inverted-relay vault failure on all $8$ terminal states.
6. **Branching sensors, section dependence, and exact vault counts (Theorems 8–9).** For branching sensors, $H^1(X_{\mathrm{full}}) = \{1\}$ gives full realizability $|G|^{|B|-|D|}$ and a product splitting $H^1(q \circ r; G) \simeq H^1(r; G) \times H^1(q; G)$ whose residual is canonical and whose complement is canonical on $\ker(q^*)$ yet section-dependent away from it; in the vault experiment, $64$ coarse classes split into $1$ initially trivial, $3$ repaired, and $60$ still obstructed (uniform fibre size $4$ over $16$ fine classes; $256$ Boolean targets split into $4$, $12$, and $240$).

---

## 1. Introduction

When an AI system shifts from one internal world model to another that remains empirically adequate—the *ontological crisis* problem (de Blanc, 2011) and the *ontology identification* core of Eliciting Latent Knowledge (Christiano, Cotra & Xu, 2021)—when can a group-valued latent predicate $P : \mathrm{State}(X) \to G$ on the reference model $X$ be transported canonically to every empirically adequate replacement $Y$?

| Result | Exact Characterization | Primary Lean Declarations |
|---|---|---|
| Lemma 1 & Theorem 1 | Unique natural translation $\iff$ present-reading fibre-constancy, even on `NonInjectiveAdequate X`. | `Latent.natural_iff_factors`, `noninjective_unique_iff_fibreConstant` |
| Theorems 2–3 | Unique natural translation $\iff$ Grothendieck descent on site $J$ $\iff$ $[\gamma] = 1 \in H^1(K, U)$. | `ontologyInvariance_iff_descent`, `Latent.translation_iff_H1` |
| Theorem 4 | Elementary $H^1 \simeq$ pin-anchored gains modulo vertex switching; rooted tree gives $|G|^{|E|-(|V|-1)}$. | `elemH1EquivGainClass`, `RootedTree.tree_class_count` |
| Theorems 5–6 | $\mathrm{Realizable}(X) = \ker(\mathrm{obs}^*)$ = trivial latent pin-to-pin holonomy; $\mathrm{Realizable}(X_C) = (q^*)^{-1}(\mathrm{Realizable}(X_F))$. | `realizable_iff_pullback_full_eq_one`, `realizable_coarsen_iff` |
| Theorem 7 | $[\gamma] = 1$ + `AnchorProtocol` + `IncrementFaithful` recovers rival's physical truth; dropping either fails sharply. | `identifies_faithful_rival_of_H1`, `shift_injective`, `antiVault` |
| Theorems 8–9 | Branching sensors: $H^1 \simeq G^{|B|-|D|}$, full realizability, product splitting, canonical residual, exact vault counts. | `Sensor.classification`, `Sensor.split`, `repaired_class_count` |

Detailed comparisons with prior work and verified primary URLs appear in [LITERATURE.md](LITERATURE.md).

---

## 2. Empirical Adequacy and the Fibre-Constancy Boundary

Fix intervention labels $I$ and observations $O$. A world model $X$ (`WorldModelSite I O` in [`Grounding/Site.lean`](Grounding/Site.lean)) has latent states $\mathrm{State}(X)$, a reading map $\mathrm{obs}_X : \mathrm{State}(X) \to O$, and a transition relation $\mathrm{step}_X(s, a, t)$. Its empirical support consists of $V(X) := \{\mathrm{obs}_X(s)\}$ and $E(X) := \{(\mathrm{obs}_X(s), a, \mathrm{obs}_X(t)) \mid \mathrm{step}_X(s, a, t)\}$. Two models are *adequate* (`Adequate X Y`) if $V(Y) = V(X)$ and $E(Y) = E(X)$.

A *projection* $q : Y \to Z$ (`Projection Y Z`) is a surjection on states preserving readings, mapping transitions to same-label transitions, and lifting every target transition collectively to a source transition of the same label. For a group $G$ and $P : \mathrm{State}(X) \to G$, a *natural state translator* $T$ assigns $T_Y : \mathrm{State}(Y) \to G$ to every adequate $Y$ with $T_X = P$ and $T_Y = T_Z \circ q$ along every projection.

**Lemma 1 (Natural translation equals fibre-constancy — `Latent.natural_iff_factors`, `Latent.factors_iff` in [`Grounding/Descent.lean`](Grounding/Descent.lean)).** The following are equivalent: (1) a unique natural state translator exists across all adequate models; (2) $P = f \circ \mathrm{obs}_X$ for some $f : V(X) \to G$; (3) $\mathrm{obs}_X(s) = \mathrm{obs}_X(t) \implies P(s) = P(t)$ (`FibreConstant`).

*Proof sketch.* Form the empirical quotient `record X` with states $V(X)$, identity reading, and transitions $E(X)$. Every adequate $Y$ projects onto `record X` via $\mathrm{obs}_Y$, forcing factorization and pinning uniqueness. $\square$

**Theorem 1 (Semantic boundary on noninjective models — `noninjective_exists_iff_fibreConstant`, `noninjective_unique_iff_fibreConstant` in [`Grounding/Identification.lean`](Grounding/Identification.lean)).** Let `NonInjectiveAdequate X` be the class of adequate models whose reading map is not injective; then `record X ∉ NonInjectiveAdequate X`. Whenever $\mathrm{obs}_X$ is noninjective, existence of a natural translator on `NonInjectiveAdequate X`, uniqueness of such a translator, and `P.FibreConstant` are all equivalent.

*Proof sketch.* The equal-reading fibre product `pair Y Z` (states $\{(y, z) \mid \mathrm{obs}_Y(y) = \mathrm{obs}_Z(z)\}$, componentwise transitions) is adequate and remains noninjective whenever either factor is noninjective. Naturality along `pair_fst` and `pair_snd` on `pair X X` forces fibre-constancy, and `pair X Y` pins uniqueness on every $Y \in \mathrm{NonInjectiveAdequate}\,X$. $\square$

---

## 3. The Empirical Causal Site, Grothendieck Descent, and Nonabelian Čech $H^1$

Equip `WorldModelSite I O` with the thin preorder $Y \to X \iff V(Y) \subseteq V(X) \land E(Y) \subseteq E(X)$ (`Refines` in [`Grounding/Site.lean`](Grounding/Site.lean)). A sieve lies in the Grothendieck topology $J$ iff it contains every elementary point `point x` and two-state arc `arc x a y` refining $X$ (equivalently, covers $V(X)$ and $E(X)$ by `covering_iff`). Every vertex-and-edge labeling law forms a sheaf for $J$ (`Rule.isSheaf`).

Select sparse trusted reference *pins* meeting every weak connected component of $X$ (`Latent.reaches`). The local solution sheaf $F_P$ assigns to $Y \to X$ the maps $u : V(Y) \to G$ with $u(\mathrm{obs}_X(s)) = P(s)$ at pinned readings in $Y$ and $u(x) \cdot (P(s)^{-1} P(t)) = u(y)$ for every displayed $(x, a, y) \in E(Y)$ and every latent realization $\mathrm{step}_X(s, a, t)$.

**Theorem 2 (Ontology invariance iff Grothendieck descent — `ontologyInvariance_iff_descent`, `translation_iff_matching` in [`Grounding/Descent.lean`](Grounding/Descent.lean)).** `UniquelyTranslatableAcrossModels P` holds if and only if `SatisfiesGrothendieckDescent J P` (equivalently, a unique compatible family of local $F_P$-solutions exists on any fixed covering sieve).

*Proof sketch.* Gluing a compatible family via `Rule.isSheaf` gives a global solution $u : V(X) \to G$. Right-multiplying the increment law by $P(t)^{-1}$ shows $s \mapsto u(\mathrm{obs}_X(s)) P(s)^{-1}$ is constant on weak components (`Latent.error_constant`) and equals $1$ at each pin, recovering $P$ everywhere (`Latent.recovers`). $\square$

On any covering family $U = (U_i \to X)$ admitting local solutions $p_i \in F_P(U_i)$, define the gauge group sheaf $K = \mathrm{P.gauges}$ of functions $c : V(Y) \to G$ equal to $1$ on pinned readings and constant across edges of $Y$. Left multiplication acts simply transitively on nonempty solution sets (`Latent.torsor`). The overlap ratios $\gamma_{ij} = p_i|_T \cdot (p_j|_T)^{-1} \in K(T)$ define a Mathlib `PresheafOfGroups.OneCocycle` whose class $[\gamma] \in H^1(K, U)$ is frame-independent (`Latent.frame_independence`).

**Theorem 3 (Complete cohomological obstruction — `Latent.translation_iff_H1`, `descent_iff_H1`, `cover_independence` in [`Grounding/Obstruction.lean`](Grounding/Obstruction.lean)).** For any locally soluble covering family $U$, unique natural translation $\iff$ Grothendieck descent $\iff [\gamma] = 1 \in H^1(K, U)$. Whenever every elementary point and arc is locally soluble, the canonical elementary cover supplies frames and triviality of $[\gamma]$ is independent of the locally soluble cover.

---

## 4. Anchored Gain Graphs, Latent-Lift Realizability, and Functorial Refinement

All targets sharing a pinned model $S = (X, \mathrm{pin})$ live in the common elementary cohomology pointed set `S.ElemH1 G` ([`Grounding/Realization.lean`](Grounding/Realization.lean)). An admissible gain $\alpha \in \mathrm{S.Gain}\,G$ assigns $\alpha(e) \in G$ to displayed edges $e \in E(X)$ with $\alpha(e) = 1$ on displayed self-loops and pin-to-pin edges; pin-switching equivalence acts by $\beta(e) = f(\mathrm{src}\,e)\,\alpha(e)\,f(\mathrm{tgt}\,e)^{-1}$ with $f = 1$ on pinned readings (`S.GainClass G`).

**Theorem 4 (Gain-graph presentation and spanning-tree normalization — `elemH1EquivGainClass`, `RootedTree.treeClassification`, `tree_class_count`).**
1. There is a canonical pointed bijection `S.ElemH1 G ≃ S.GainClass G` mapping a cocycle $\gamma$ to $e \mapsto l(e)^{-1} r(e)$.
2. For a single pinned reading with a rooted spanning tree $T$ of the observed graph, unique pin-fixing tree normalization gives `S.ElemH1 G ≃ ({e | src e ≠ tgt e ∧ e ∉ T} → G)`, yielding $|G|^{|E(X)| - (|V(X)| - 1)}$ for finite loop-free observed graphs (matching the anchored cycle-rank count of Cavaleri & Donno, 2022).

For any observation coarsening $q : O_1 \to O_2$, gain pullback induces a functorial pointed map $q^* = \mathrm{S.pullback}\,q : H^1(X_C) \to H^1(X_F)$, and in particular $\mathrm{obs}^* : H^1(X) \to H^1(X_{\mathrm{full}})$.

**Theorem 5 (Exact latent-lift realizability — `realizable_iff_pullback_full_eq_one`, `realizable_iff_latent_holonomy_one`).** For every $c \in \mathrm{S.ElemH1}\,G$, the following are equivalent: (1) $c$ is realized by some locally soluble latent target on $(X, S)$; (2) $\mathrm{obs}^*(c) = 1$ in $H^1(X_{\mathrm{full}})$; (3) every undirected latent walk between pinned states has trivial projected holonomy under $c$.

**Theorem 6 (Functorial observation refinement and preimage law — `pullback_comp`, `kernel_iff_fine_holonomy_one`, `realizable_coarsen_iff`, `repaired_iff_kernel`).** For every coarsening $q : O_1 \to O_2$: $q^*$ is functorial, $q^*(c) = 1$ iff $c$ has trivial holonomy on the $q$-image of every fine observed walk between pinned readings, and $\mathrm{Realizable}(X_C) = (q^*)^{-1}(\mathrm{Realizable}(X_F))$, giving $\{1\} \subseteq \ker(q^*) \subseteq \mathrm{Realizable}(X_C) \subseteq H^1(X_C)$.

### Concrete Recurrent Separations (`Grounding/Recurrent.lean`)

1. **Four-state orbit over two-state display:** $H^1 \simeq G$ with realizability $h^2 = 1$ (`orbit4_realizable_iff`) and pin-fixed locally soluble targets bijecting with $G \times \{h \in G \mid h^2 = 1\}$ (`orbit4TargetsEquiv`):

| Group $G$ | $|H^1|$ | Realizable classes | Pin-fixed locally soluble targets |
|---|---:|---:|---:|
| $C_2$ (`Polarity`) | 2 | 2 / 2 | 4 / 8 |
| $C_3$ | 3 | **1 / 3** | 3 / 27 |
| $S_3$ (`Perm (Fin 3)`) | 6 | **4 / 6** | 24 / 216 |

   On $C_3$, **every** locally soluble $C_3$-target must descend (`orbit4_C3_every_locally_soluble_descends`) despite $|H^1| = 3$.

2. **Eight-state binary-counter tower over noncommutative $S_4$ (`tower_S4_structure`, `tower_S4_no_product_splitting`):** With transition $(b, d, z) \mapsto (\neg b, d \oplus b, z \oplus (b \land d))$, coarse readout $b$, intermediate readout $(b, d)$, and $q = \mathrm{Prod.fst}$, the canonical pullback is $q^*(h) = h^2$ (`tower_pullback_eq_sq`), giving $\mathrm{Realizable}_M = \{h'^2 = 1\}$ and $\mathrm{Realizable}_C = \{h^4 = 1\}$. For $G = S_4$:
   - $|H^1_C| = 24$, $|\mathrm{Realizable}_C| = 16$ ($8$ three-cycles excluded);
   - $|\ker(q^*)| = 10$ ($1$ initially trivial + $9$ repaired);
   - $|\mathrm{Realizable}_M| = 10$, $|q^*(\mathrm{Realizable}_C)| = 4$ ($V_4$ only; $6$ single transpositions unlocked because odd permutations are not squares in $S_4$);
   - Non-uniform fibres over $\mathrm{Realizable}_M$ of sizes $10$ (over $1$), $2$ (over $(0\,2)(1\,3)$), and $0$ (over $(0\,1)$); since $10 \nmid 16$, no product splitting $\mathrm{Realizable}_C \simeq \mathrm{Realizable}_M \times K$ exists.

---

## 5. Safety Information Budget and Rival-Ontology Identification

Let $R = (Y, \mathrm{adequate}, \mathrm{truth})$ be an adequate rival equipped with its own physical truth predicate (`Rival X G` in [`Grounding/Identification.lean`](Grounding/Identification.lean)).

| Quantity | Supplied? | Role |
|---|---|---|
| Present reading $\mathrm{obs}(s)$ | Yes (runtime input) | Reporter sees only present state, not action history. |
| Action label $a \in I$ | Calibration only | Used in increment law; not passed to $T_Y$. |
| Sparse pins $P|_{\mathrm{pin}}$ | Yes (1 per comp.) | Removes global left-multiplication ambiguity. |
| Reference increments $P(s)^{-1} P(t)$ | Yes (calibration) | Relative change along displayed transitions. |
| Rival anchors (`AnchorProtocol`) | For rival ID | Sparse states in $Y$ matching equal-reading pins in $X$. |
| Rival increments (`IncrementFaithful`) | For rival ID | Rival interventions induce matching relative change in $R.\mathrm{truth}$. |
| State map $Y \leftrightarrow X$ / unpinned $R.\mathrm{truth}$ | **No** (output) | Recovered on every state by Theorem 7(1). |

**Theorem 7 (Rival identification and sharp necessity of every premise — [`Grounding/Identification.lean`](Grounding/Identification.lean), [`Grounding/Examples.lean`](Grounding/Examples.lean)).**
1. **Identification (`identifies_faithful_rival`, `identifies_faithful_rival_of_H1`):** If $[\gamma] = 1$ (yielding unique natural translator $T$), `AnchorProtocol P R`, and `IncrementFaithful P R` hold, then $T_Y(y) = R.\mathrm{truth}(y)$ for **every** state $y \in \mathrm{State}(Y)$, without any state-correspondence map $Y \leftrightarrow X$.
2. **Withdrawing anchors (`shift_incrementFaithful`, `shift_disagrees`, `shift_injective`):** Left-shifting $R.\mathrm{truth}$ by any $g \in G$ preserves empirical adequacy and `IncrementFaithful`, disagrees on every state when $g \neq 1$, and yields $|G|$ distinct indistinguishable predicates on any nonempty rival.
3. **Withdrawing increment faithfulness (`Vault.antiVault_defeats_natural_translation`):** In the vault inspection protocol ($H^1 = 1$), complementing $(d, r, z) \mapsto (\neg d, \neg r, z)$ while letting the emptying intervention flip the relay preserves the exact paired reading $(d \oplus r, r)$ on every branch name (`antiVault_adequate`) and satisfies `AnchorProtocol` at the initial state, yet defeats the unique natural translator on **all $8$ terminal states**.
4. **Withdrawing $[\gamma] = 1$:** By Theorems 1 and 3, no natural state translator exists even on `NonInjectiveAdequate X`.

---

## 6. Branching Sensors, Section Dependence, and Finite Case Studies

**Theorem 8 (Branching sensor classification — `Sensor.classification`, `realizes_all`, `class_count` in [`Grounding/Branching.lean`](Grounding/Branching.lean), [`Grounding/Experiment.lean`](Grounding/Experiment.lean)).** For a surjective channel $r : B \to D$ with chosen section $s : D \to B$, $H^1(r; G) \simeq \{x : B \to G \mid \forall d,\, x(s(d)) = 1\}$, every class is realized by a latent target, and $|H^1(r; G)| = |G|^{|B| - |D|}$.

**Theorem 9 (Branching splitting, section dependence, and exact counts — `Sensor.split`, `complement_canonical_on_kernel`, `repaired_class_count`, `repaired_target_count` in [`Grounding/Experiment.lean`](Grounding/Experiment.lean), [`Grounding/Examples.lean`](Grounding/Examples.lean)).** For a coarsening $q : D \to O$, $H^1(q \circ r; G) \simeq H^1(r; G) \times H^1(q; G)$ via $[p] \mapsto ([p], [p \circ s])$. The residual $[p]$ is canonical, and the complement $[p \circ s]$ is canonical on $\ker(q^*)$ (`complement_canonical_on_kernel`) yet section-dependent away from $\ker(q^*)$ (`SectionDependence.section_changes_complement`). Every fine class has uniform fibre size $|G|^{|D| - |O|}$; out of $|G|^{|B| - |O|}$ coarse classes, $1$ is initially trivial, $|G|^{|D|-|O|} - 1$ are repaired, and $|G|^{|B|-|O|} - |G|^{|D|-|O|}$ remain obstructed (and among $|G|^{|B|}$ targets, $|G|^{|O|}$, $|G|^{|D|} - |G|^{|O|}$, and $|G|^{|B|} - |G|^{|D|}$ respectively).

**Test 1: Recurrent four-state orbit vs. two-state rival ([`Grounding/Orbit.lean`](Grounding/Orbit.lean)).** The reference $(b, d) \mapsto (\neg b, d \oplus b)$ (reading $b$) and rival $b \mapsto \neg b$ share identical empirical supports (`adequate`) and identical infinite future display streams (`all_predictions`, `hidden_forever`), yet obstruct passive translation (`passive_nontrivial`). A diagnostic pulse $(b, d) \mapsto (b \oplus d, d)$ decodes $d$ by XOR (`pulse_decodes`) and trivializes the cohomology class (`active_trivial`, `intervention_restores`) even under a locally reversed gauge convention (`active_transition`).

**Test 2: Camera that can lie ([`Grounding/Examples.lean`](Grounding/Examples.lean)).** On eight settings $(d, r, z) \in \{0,1\}^3$ (occupancy, camera inversion, serial bit), passive camera $d \oplus r$ has a nontrivial class (`Vault.nonzero_coordinate`). Adding an emptying check gives $(d \oplus r, r)$, recovering $d$ (`Vault.intervention_kills`) while leaving $z$ obstructed (`serial_obstructed`). Exact counts for $G = \mathrm{Perm}(\{0,1\})$ (`Vault.class_counts`, `Vault.repaired_and_target_counts`):

| Vault enumeration ($G = \mathrm{Perm}(\{0,1\})$) | Total | Initially trivial/transl. | Repaired by check | Still obstructed |
|---|---:|---:|---:|---:|
| Coarse $H^1$ classes ($8$ branches, $2 \to 4$ outcomes) | 64 | 1 | **3** | 60 |
| Boolean targets ($\mathrm{Branch} \to \mathrm{Polarity}$) | 256 | 4 | **12** | 240 |

---

## 7. Limitations and Scope

1. Empirical adequacy compares support sets $(V(X), E(X))$, not full probability distributions (though `Orbit` preserves every finite passive observation sequence).
2. Naturality applies to memoryless state translators `State(Y) → G`; stateful reporters logging intervention histories correspond to enlarging $O$.
3. Recovering a rival ontology's own physical truth predicate requires externally verified `AnchorProtocol` and `IncrementFaithful` (Theorem 7).

---

## 8. Machine-Checked Verification (Lean 4)

Verified in Lean `4.33.0` (`leanprover/lean4:v4.33.0`) + Mathlib `v4.33.0` under `moreLeanArgs = ["--trust=0"]` via `./run.sh` (`LEAN_NUM_THREADS=2 lake build Grounding && lake env lean --trust=0 --threads=2 Audit.lean`):
- **Counts:** 11 modules, 938 declarations, 468 theorem declarations (145 top-level `theorem` statements + 9 `private theorem` helpers = 154 explicit source theorems).
- **Soundness:** 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms; transitive axiom union `[Quot.sound, Classical.choice, propext]`.

---

## References

- S. Abramsky and A. Brandenburger (2011). *The sheaf-theoretic structure of non-locality and contextuality.* New J. Phys. 13:113036 (arXiv:1102.0264).
- S. Abramsky, S. Mansfield, and R. S. Barbosa (2012). *The cohomology of non-locality and contextuality.* QPL, EPTCS 95:1–14 (arXiv:1111.3620).
- G. Carù (2017). *On the cohomology of contextuality.* QPL, EPTCS 236:21–39 (arXiv:1701.00656).
- M. Cavaleri and A. Donno (2022). *On cospectrality of gain graphs.* Special Matrices 10(1):343–365 (arXiv:2111.12428).
- P. Christiano, A. Cotra, and M. Xu (2021). *Eliciting latent knowledge: How to tell if your eyes deceive you.* Alignment Research Center technical report.
- G. D'Acunto, P. Di Lorenzo, and S. Barbarossa (2025). *Networks of causal abstractions: A sheaf-theoretic framework.* arXiv:2509.25236.
- P. de Blanc (2011). *Ontological crises in artificial agents' value systems.* MIRI technical report (arXiv:1105.3821).
- K. Friedl, F. R. Ward, P. Y. Rapoport, T. Everitt, and J. Richens (2026). *The impossibility of eliciting latent knowledge.* arXiv:2606.12268.
- T. Gao, J. Brodzki, and S. Mukherjee (2016). *The geometry of synchronization problems and learning group actions.* arXiv:1610.09051.
- A. Geiger, D. Ibeling, A. Zur, M. Chaudhary, S. Chauhan, J. Huang, et al. (2025). *Causal abstraction: A theoretical foundation for mechanistic interpretability.* JMLR (arXiv:2301.04709).
- The Stacks Project Authors. *The Stacks Project*, Section 21.4, Lemma 21.4.2 (Tag `03AI`). https://stacks.math.columbia.edu/tag/03AI
- J. Wentworth (2022). *Testing the natural abstraction hypothesis: Project intro.* Alignment Forum.
- T. Zaslavsky (1989). *Biased graphs. I. Bias, balance, and gains.* J. Combin. Theory Ser. B 47(1):32–52.
