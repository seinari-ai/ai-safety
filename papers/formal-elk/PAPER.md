# What Grounds a Binary Fact?

**Identification Under Bounded Physical Nuisance Mechanisms and the Cost of Adaptive Experiments With Persistent Faults**

*Seinari Research — December 2026*

## Abstract

A camera predictor is certified on labeled reference settings and on the baseline image of a fresh target setting, while its forecasts under physical interventions at the fresh setting remain uncertified. A reporter may buy raw physical observations of the fresh setting across sensor panels, one or more of which may lie persistently across every test, and must output the correct binary fact in **every** world consistent with the evidence. We analyze worst-case identification under a bounded physical nuisance mechanism: the target fact and a hidden nuisance state remain fixed as the intervention action varies, and the nuisance mechanism admits at most $k$ distinct action-response masks.

We prove five main theorems and a unified adaptive acquisition theorem, all machine-checked in standalone Lean 4.33.0 under `--trust=0` with zero external packages:

1. **Complete-response identification (Theorem 1).** For complete response tables, feasibility holds if and only if a public slot count $D \le k$, and an untrained target is uniquely identified if and only if capacity is saturated ($D = k$) and its public signature carries a unique training orientation.
2. **Exact adaptive acquisition (Theorem A).** When active target rows are uncertified and observations arrive as raw uncalibrated cell endpoints across three panels with at most one persistently dishonest panel, exact raw adaptive depth $h$ is characterized by a finite profile-and-fault recursion $\mathrm{Win}(\lfloor h/2 \rfloor, S_0)$ needing at most three hypotheses per distinct reference mask at saturation, whereas a single spare state ($k > d$) defeats every budget even if all target actions are certified.
3. **Observable quotient and surgery obstruction (Theorem 2).** On an arbitrary world fiber with persistent unknown channel biases and overlapping fault footprints, universal recovery holds if and only if every opposite-answer pair retains a same-channel contrast after every deletion of at most $2r$ incidents, while any oracle factoring through circuit syntax, the full simultaneous-surgery table, training labels, and baseline camera fails whenever two pre-experiment candidates disagree.
4. **Grounded three-panel reduction (Theorem 3).** At saturation in the physical model of Theorem A, an explicit eight-wire predictor with arbitrary vertex offsets $g$ reduces $3$-colorability of an $n$-vertex graph to raw adaptive depth at most $12n + 4$ under one lying panel, even though the noiseless optimum is graph-independent ($8n$) and varying $g$ preserves labels, target forecasts, capacity, and optimal depth while flipping the forced answer on the all-zero tape.
5. **Sharp damage-indexed prices and fixed-vs.-adaptive gap (Theorem 4).** Across $2r+1$ panels with at most $r$ persistently dishonest, a single quorum-expulsion tree achieves raw query cost $2(m(r+1)+e)$ at every realized damage level $0 \le e \le r$ under a multicover condition, matching a lower bound proved against $e$ individual cell faults and yielding an exact adaptive-versus-static saving of $2r(n-1)$ queries for at-most-one defect.
6. **Paired-fork elimination and full-view collapse (Theorem 5).** Under a candidate-view prior with clean training, exact pre-experiment identifiability reduces to finite $\mathbb{F}_2$ elimination on paired view-fault forks, collapsing to activation-channel reachability from training anchors when arbitrary decoding of the full activation vector is admitted.

Explicit boundary models (`Family`, `Vault`, `Bridge`) demonstrate saturation-forced decoding where every single wire fails, diagonal single-view traps, exact channel-count phase transitions, and indirect transport where every measured intermediate fact remains ambiguous.

---

## 1. Introduction

The problem of Eliciting Latent Knowledge (ELK) (Christiano, Cotra & Xu, 2021) asks how to extract a true physical fact $Z(x) \in \{0,1\}$ from a predictor that accurately forecasts an observable camera $Y(x)$ even when tampering or nuisance mechanisms can decouple the camera from the underlying fact. Recent impossibility theorems (Friedl et al., 2026; Rapoport, Ward & Friedl, 2026) establish strong obstructions for training objectives and subjective-belief honesty in causal influence diagrams, while unsupervised probe analyses (Farquhar et al., 2023) and causal-abstraction studies (Geiger et al., 2025; Méloux et al., 2025) show that loss minimization and behavioral alignment leave competing latent interpretations unresolved.

This paper asks a sharper structural question: *fixing a public predictor and a specified class of consistent worlds, what physical coupling and experimental evidence force a unique binary answer $Z(x)$ in every admissible world, and what is the exact adaptive measurement cost when sensor panels can lie persistently?*

Our central modeling pivot is to treat a physical intervention as changing an action $a$ while keeping both the target fact $Z(x)$ and a hidden nuisance state $\mathrm{state}(x)$ fixed:

$$Y(x, a) = Z(x) \oplus F(\mathrm{state}(x), a), \qquad |\mathrm{range}(\mathrm{state})| \le k.$$

Both $\mathrm{state}$ and the entire response table $F$ are unknown, and arbitrary dependence between $\mathrm{state}(x)$ and $Z(x)$ is permitted. A predictor supplies entries where its forecasts are certified to match the physical camera. Unlike syntactic circuit inspection or surgical wire overrides, this structural equation constrains the physical mechanism across actions and lets certified reference behavior induce both the candidate target answers and the adaptive experiments that separate them.

| Result | Exact Characterization | Primary Lean Declarations |
|---|---|---|
| Theorem 1 (Complete table) | Feasible $\iff D \le k$; fresh target identified $\iff D = k$ and unique anchor orientation $|A_s| = 1$. | `Table.structural`, `minimum`, `spectrum`, `identifies` |
| Theorem A (Adaptive acquisition) | Raw depth $\le h$ under 1 lying panel $\iff \mathrm{Win}(\lfloor h/2 \rfloor, S_0)$; slack $k > d$ breaks every budget. | `Study.projection`, `eliminate`, `slack`, `adaptive` |
| Theorem 2 (Observable quotient) | Universal recovery $\iff$ opposite worlds retain a same-channel contrast after every $2r$-incident deletion; public surgery fails. | `Experiment.gauge`, `collision`, `quotient`, `public_impossible` |
| Theorem 3 (Three-panel hardness) | $G$ is $3$-colorable $\iff$ raw adaptive depth $\le 12n+4$ at saturation; changing $g$ flips the zero-tape answer. | `Network.reduction`, `Chromatic.reduction`, `predictor_needed` |
| Theorem 4 (Damage-indexed price) | One tree achieves $2(m(r+1)+e)$ raw queries at every damage level $e \le r$; adaptive vs. static saves $2r(n-1)$. | `Panels.frontier`, `Panels.simulate`, `One.adaptive`, `One.fixed` |
| Theorem 5 (View forks & collapse) | Candidate-view identifiability $\iff$ $\mathbb{F}_2$ inconsistency of all view-fault forks; full-activation closure collapses to reachability. | `Design.elicitation_iff`, `Design.test_iff`, `Design.collapse` |

Throughout, every formal theorem concerns a specified class of possible worlds and worst-case exact recovery. These theorems do **not** solve general ELK and supply no empirical evidence that a trained neural network or physical camera satisfies the structural assumptions. Complexity-class consequences (polynomial encoding size and NP-hardness in sparse adjacency form) and literature comparisons are mathematical commentary outside the Lean kernel. Detailed source-by-source comparisons with primary URLs appear in [LITERATURE.md](LITERATURE.md).

---

## 2. Complete-Response Identification Under Bounded Nuisance Capacity

Fix settings $X$, camera actions $A$ with baseline $a_0 \in A$, an observed complete response table $Y : X \times A \to \{0,1\}$, a finite training list $T \subseteq X$, and trusted binary labels $L : X \to \{0,1\}$ on $T$. Labels need not agree with the baseline camera $Y_0(x) := Y(x, a_0)$.

**Definition 1 (Physical fit and public slots).** A truth assignment $Z : X \to \{0,1\}$ *fits* $(Y, a_0, T, L)$ at capacity $k \in \mathbb{N}$ (`Table.Fits` in [`ELK/Grounding.lean`](ELK/Grounding.lean)) if $Z(x) = L(x)$ for every $x \in T$ and there exists a list of at most $k$ mask profiles $p_1, \dots, p_m : A \to \{0,1\}$ ($m \le k$) such that for every $x \in X$ the mask $a \mapsto Z(x) \oplus Y(x, a)$ occurs in the list.

By `Table.structural`, this is logically equivalent to training agreement plus the existence of $m \le k$, $\mathrm{state} : X \to \{0,\dots,m-1\}$, and $F : \{0,\dots,m-1\} \times A \to \{0,1\}$ satisfying $Y(x,a) = Z(x) \oplus F(\mathrm{state}(x), a)$ for all $x, a$. Every setting-dependent influence on the mask must flow through $\mathrm{state}(x)$; a bound on controller memory with unmodeled side inputs would not suffice.

Normalize any profile $p : A \to \{0,1\}$ by $\tilde{p}(a) := p(a_0) \oplus p(a)$, and define the public *signature* $S_x(a) := Y_0(x) \oplus Y(x, a)$. For each signature $s : A \to \{0,1\}$, let

$$A_s := \{\, b \in \{0,1\} \mid \exists y \in T,\ S_y = s \text{ and } L(y) \oplus Y_0(y) = b \,\}.$$

A *slot* $(s, b)$ is *needed* (`Table.Need`) if either $b \in A_s$, or else $s$ occurs as some $S_x$, $A_s = \varnothing$, and $b = 0$. A duplicate-free list $B$ enumerating all needed slots is a *basis* (`Table.Basis`); its size is

$$D := |B| = \sum_{\text{distinct observed } s} \max(1, |A_s|).$$

**Theorem 1 (Complete-response feasibility, spectrum, and identification — `Table.minimum`, `Table.spectrum`, `Table.identifies`).** Let $B$ be a basis for $(Y, a_0, T, L)$ of size $D = |B|$.
1. **Feasibility:** A consistent truth assignment $Z$ with capacity $k$ exists if and only if $D \le k$.
2. **Answer spectrum:** Assuming $D \le k$, for every untrained setting $x \notin T$ of signature $s = S_x$ and every bit $b \in \{0,1\}$, there exists a consistent $Z$ with $Z(x) \oplus Y_0(x) = b$ if and only if $D < k$ or $A_s = \varnothing$ or $b \in A_s$.
3. **Identification:** Assuming $D \le k$, an untrained setting $x \notin T$ has a unique forced value $Z(x)$ across all consistent worlds if and only if $D = k$ and $A_{S_x} = \{b\}$ is a singleton, in which case $Z(x) = Y_0(x) \oplus b$.

*Proof sketch.* Define $\mathrm{key}(p) := (\tilde{p}, p(a_0))$ when $A_{\tilde{p}} \neq \varnothing$ and $(\tilde{p}, 0)$ otherwise. Every mask $m_x = Z(x) \oplus Y(x, \cdot)$ satisfies $\tilde{m}_x = S_x$ and $m_x(a_0) = Z(x) \oplus Y_0(x)$ (`Table.key_mask`), so every required slot in $B$ lies in $\mathrm{key}(P)$ (`Table.covers`), forcing $D \le |P| \le k$ and blocking any unanchored orientation at $D = k$. Conversely (`Table.realize`), choose one anchored orientation per anchored signature, set unanchored signatures to $b$, preserve training labels, and assign $x$ orientation $b$; the profiles come from the $D$-element image of $B$ (plus one dedicated profile $m_x$ when $D < k$). $\square$

*One-shot zero-error coding interpretation (informal).* For finite tables, Theorem 1 specializes one-shot zero-error function computation with decoder side information (Witsenhausen, 1976; Doshi et al.; Meng & Ramamoorthy, 2024, Defs. 1 and 3): encode $x$ so that on action $a$ the decoder outputs $S_x(a)$ and on a special symbol $*$ at training settings it outputs $L(x) \oplus Y_0(x)$. The characteristic graph has chromatic number $D$, and fixing the target's $*$ output raises the chromatic number by one precisely when a new orientation is demanded in an already anchored signature. Note that Part 2 gives marginal feasible values per target; simultaneously flipping multiple untrained targets can cost additional states.

**Proposition 1 (Infinite multiplexer family — `Family.basis`, `forced`, `faithful`, `no_mode`, `no_wire`).** In [`ELK/Grounding.lean`](ELK/Grounding.lean), four training anchors $s = (s_1, s_2) \in \{0,1\}^2$ have camera rows $(0, s_1, s_2)$ and trusted labels $s_1 \lor s_2$; $n$ fresh settings share context $(1,1)$ and row $011$. The $(7+n)$-wire multiplexer `Family.model n` computes $Y(x,a)$ exactly and has injective full activations at every fixed action (`faithful`), yet for every action $a$, polarity $b$, and wire $i$, the single-wire decoder fails on the four anchors alone (`no_wire`). The basis has size $D = 4$ (`basis`); saturation at $k = 4$ forces $Z = 1$ on every fresh setting despite baseline $0$, whereas $k = 5$ permits $Z = 0$ and replacing active columns with baseline copies permits both answers even at $k = 4$ (`forced`).

---

## 3. Adaptive Acquisition With Uncertified Target Actions

Fix references $R$, actions $Q$, predictor $M$ on $\mathrm{Option}\,R \times \mathrm{Option}\,Q$ (`none` = fresh target / baseline), reference list $\mathrm{refs}$, labels $L : R \to \{0,1\}$, and certified target actions $\mathrm{known} : Q \to \mathrm{Prop}$ (`Study` in [`ELK/Acquisition.lean`](ELK/Acquisition.lean)). A table $Y$ and truth map $Z$ satisfy `Study.Physical k Y Z` if $(Y, \mathrm{none}, \mathrm{refs}, L)$ fits capacity $k$ under Definition 1, $Y$ matches $M$ on all reference rows, on the target baseline $B := M(\mathrm{none}, \mathrm{none})$, and on all $q$ with $\mathrm{known}(q)$.

Three sensor panels $j \in \{0,1,2\}$ provide raw observations at the target: each cell $i = (q, j)$ has two raw IDs $(i, 0)$ and $(i, 1)$. A raw tape $t$ satisfies `Study.Reads Y t` if there exist a single possibly dishonest panel $c \in \{0,1,2\}$ and arbitrary cell biases $\mathrm{bias}(i)$ such that for all $i = (q,j)$ with $j \neq c$, $t(i,0) = \mathrm{bias}(i) \oplus Y(\mathrm{none}, \mathrm{none})$ and $t(i,1) = \mathrm{bias}(i) \oplus Y(\mathrm{none}, \mathrm{some}\,q)$. Write `Possible k t a` if some $(Y, Z)$ satisfies `Physical k Y Z`, `Reads Y t`, and $Z(\mathrm{none}) = a$, and `Correct k u` if raw decision tree $u$ returns $a$ whenever `Possible k t a`.

Let $P$ be the duplicate-free bank of distinct reference masks $p_r(a) := L(r) \oplus M(\mathrm{some}\,r, a)$ ($r \in \mathrm{refs}$), with $d := |P|$. A target mask $p$ is `Allowed k p` if ($d < k$ or ($d \le k$ and $p \in P$)) and $p(\mathrm{none}) \oplus p(\mathrm{some}\,q) = B \oplus M(\mathrm{none}, \mathrm{some}\,q)$ for every known $q$. The initial pool $S_0(p, a, c)$ holds when `Allowed k p` and $p(\mathrm{none}) \oplus B = a$. Testing cell $i = (q,j)$ with outcome $b$ keeps $(p, a, c)$ iff $j = c$ or $b = p(\mathrm{none}) \oplus p(\mathrm{some}\,q)$. Define $\mathrm{Win}(m, S)$ inductively: win at depth $m$ if all answers in $S$ agree (including $S = \varnothing$), or $m > 0$ and some cell $i$ has both $\mathrm{Win}(m-1, \mathrm{update}(S, i, 0))$ and $\mathrm{Win}(m-1, \mathrm{update}(S, i, 1))$.

**Theorem A (Exact adaptive acquisition — `Study.projection`, `eliminate`, `slack`, `adaptive`).**
1. **State projection:** A target mask $p$ occurs under `Physical k Y Z` iff `Allowed k p`.
2. **Bias elimination:** `Possible k t a` holds iff some $(p, a, c) \in S_0$ satisfies $\mathrm{parity}_t(i) := t(i,0) \oplus t(i,1) = p(\mathrm{none}) \oplus p(\mathrm{some}\,q)$ for every $i = (q,j)$ with $j \neq c$.
3. **One-state slack breaks every budget:** If $d < k$, one uncorrupted zero-bias raw tape fits both answers $0$ and $1$, even when every target action is certified.
4. **Exact raw depth:** For every $h \in \mathbb{N}$, a correct raw decision tree of syntactic depth at most $h$ exists if and only if $\mathrm{Win}(\lfloor h/2 \rfloor, S_0)$ holds.

*Proof sketch.* State projection charges each distinct reference mask once and extends any allowed target mask to unused settings. Bias elimination cancels $\mathrm{bias}(i)$ and $Z(\mathrm{none})$ by XOR, and sets $\mathrm{bias}(i) := t(i,0) \oplus Y(\mathrm{none},\mathrm{none})$ in reverse. With $d < k$, $f(q) := M(\mathrm{none}, q)$ with zero biases fits both $a \oplus f$ masks. For exact depth, $\mathrm{Win}$ builds a comparison tree that expands to depth $\le 2\lfloor h/2 \rfloor \le h$. Conversely, **Lemma 1 (`Plan.compress_spec` in [`ELK/Panels.lean`](ELK/Panels.lean))** compresses any raw tree $u$ into a comparison tree $v$ (answering $0$ on the first endpoint of a fresh cell, committing the parity on the second exposure even under repeats, and memoizing fixed cells) such that every comparison tape $\tau$ lifts to a raw tape $t$ with $\mathrm{parity}_t = \tau$, $u.\mathrm{run}(t) = v.\mathrm{run}(\tau)$, and $2|v.\mathrm{trace}(\tau)| \le |u.\mathrm{trace}(t)| \le h$. Induction on $v$ carrying a cache of already-answered cells (`extract`) skips cached repeats and overwrites fresh cells to branch value $b$ without violating honesty of surviving copies, yielding $\mathrm{Win}(\lfloor h/2 \rfloor, S_0)$. $\square$

---

## 4. Arbitrary Physical Observables and the Surgery Obstruction

Fix a world fiber $W$, target $\mathrm{truth} : W \to \{0,1\}$, finite probe list $\mathrm{ids} \subseteq I$, channels $\mathrm{channel} : I \to C$, ideal observables $O : W \times I \to \{0,1\}$, and fault incidents $\mathcal{J}$ with arbitrary footprints $\mathrm{hits} : J \times I \to \{0,1\}$ (`Experiment` in [`ELK/Observable.lean`](ELK/Observable.lean)). Tape $t$ satisfies `Fits r w t` if some persistent bias $B : C \to \{0,1\}$ and incident list $s \subseteq \mathcal{J}$ of length $|s| \le r$ give $t(i) = O(w,i) \oplus B(\mathrm{channel}(i))$ on all undamaged $i \in \mathrm{ids}$.

**Theorem 2 (Observable quotient and public-surgery obstruction — `Experiment.gauge`, `collision`, `quotient`, `single_use`, `mask_equivalence`, `Design.public_impossible`).**
1. **Observable quotient:** A universal reporter exists at budget $r$ iff for every pair $w, u \in W$ with $\mathrm{truth}(w) \neq \mathrm{truth}(u)$ and every $s \subseteq \mathcal{J}$ of length $|s| \le 2r$, some surviving same-channel pair $i, j$ satisfies $O(w,i) \oplus O(w,j) \neq O(u,i) \oplus O(u,j)$.
2. **Single-use futility and recoding equivalence:** If $\mathrm{channel}$ is injective on $\mathrm{ids}$, every tape fits every world at $r = 0$. XORing $O$ and $t$ by any public bit $y(i)$ preserves `Fits r w t`; when $Y = Z \oplus M$ is public, a mask reader ignoring fact interventions at fixed mask (`World.no_arrow`) is equivalent to a truth reader via a public involution.
3. **Public-surgery obstruction:** If two pre-experiment candidates share the predictor, are pointwise accurate on its camera, have clean training masks, and disagree at $x$, then no functional of any oracle factoring through $(\text{circuit syntax}, \text{full simultaneous-surgery table}, \text{training labels}, \text{ordinary camera})$ recovers $\mathrm{fact}(x)$ across all candidates.

*Proof sketch.* Agreement of all surviving same-channel contrasts is equivalent to $O(w, \cdot) \oplus O(u, \cdot)$ being constant per surviving channel (`gauge`). By `Policy.splice`, two worlds share a raw tape at budget $r$ iff some $2r$-incident cover leaves their calibrated readings equal (union of fault lists in one direction; split into `take r` / `drop r` and splice in the other). Without collisions, $\rho(t) := [\exists w,\ \mathrm{Fits}_r(w,t) \land \mathrm{truth}(w) = 1]$ succeeds universally. Part 3 follows because both candidates induce the exact same public tuple. $\square$

---

## 5. Three Panels, Behavioral Dependence, and an Adaptive Depth Threshold

Given a graph relation $G$ on $\{0,\dots,n-1\}$, form the $6n$-vertex gadget $H(G)$ on $\mathrm{Node}(n) = \{0,1\} \times \{0,\dots,n-1\} \times \{0,1,2\}$ (`Chromatic.gadget` in [`ELK/Coloring.lean`](ELK/Coloring.lean)): take two disjoint copies, attach a private triangle $\{(b,v,0),(b,v,1),(b,v,2)\}$ at each original vertex, and copy edges of $G$ between $(b,u,0)$ and $(b,v,0)$.

Embed $H(G)$ into Theorem A's physical study (`Network.study` in [`ELK/Reduction.lean`](ELK/Reduction.lean)): actions $Q = \mathrm{Node}(n)$, no certified active target actions, references consisting of one negative null reference (`none`, label $0$) and one positive reference (`some (x,y)`, label $1$) per ordered edge of $H(G)$, saturation capacity $k = |P|$, and an eight-wire predictor `Network.model g` parameterized by an arbitrary public offset vector $g : Q \to \{0,1\}$ with $M(\mathrm{some}\,r, \mathrm{some}\,q) = \mathrm{hit}(r,q) \oplus g(q)$ and $0$ at all baselines and target queries.

**Theorem 3 (Grounded three-panel reduction and behavioral dependence — `Network.reduction`, `Chromatic.reduction`, `capacity`, `unique`, `predictor_needed`, `transfer`).**
1. **Exact depth threshold:** For every edge relation $G$ on $n$ vertices and every offset vector $g$, $G$ is properly $3$-colorable if and only if a correct raw adaptive tree of syntactic depth at most $12n + 4$ exists for `Network.study (edges G) g` at saturation.
2. **Offset invariance:** Varying $g$ preserves the bank capacity $|P|$ and the optimal raw adaptive depth.
3. **Behavioral dependence:** For any edge $e$ in the reference list, comparing $g_0 \equiv 0$ against $g_e := \mathrm{hit}(\mathrm{some}\,e)$ keeps references, labels, target predictions, and capacity identical, yet the all-zero raw tape forces answer $0$ under $g_0$ and answer $1$ under $g_e$.

*Proof sketch.* At saturation, `Network.records` reduces `Possible` to choosing a reference $r$ with answer $r.\mathrm{isSome}$ and within-cell contrast $\mathrm{hit}(r,q) \oplus g(q)$. Flipping active-endpoint branch tests by $f(q) \oplus g(q)$ transfers any correct tree between offsets without changing depth (`transfer`). At $g = 0$, call a cell list $L$ a *two-panel cover* if every edge's endpoints occur in at least two panels, and let $C$ be the minimum cover size.
- **Lower bound (`Chromatic.necessary`):** Compressing any raw tree of depth $< 2(k+2)$ via Lemma 1 gives comparison paths of length $\le k+1$. If the first $k$ cells queried on the all-zero tape $\mathbf{0}$ fail to cover an edge $(x,y)$ outside panel $c$, the positive world for $(x,y)$ with panel $c$ lying matches that prefix; applying the delay lemma (Lemma 2 below, $e = 1$) forces a null-consistent tape of length $> k+1$, contradiction. Thus depth $\ge 2(C+1)$ for nonempty edge sets.
- **Upper bound (`Chromatic.sufficient`):** Query a cover $L$ of length $C$. No positives $\implies 0$; positives in $\ge 2$ panels $\implies 1$; positives only in panel $c \implies$ confirm the first positive on panels $c+1$ and $c+2$ and take their OR (under an edge world, coverage forces panel $c$ to be honest). Expanding to raw endpoints gives depth $\le 2(C+2)$.
- **Gadget (`Chromatic.reduction`):** Each private triangle costs at least $3$ cells, and at cost $3$ assigns each vertex a unique panel (`triangles`). A $3$-coloring yields a $6n$-cell cover (`build_cover`) and depth $\le 2(6n+2) = 12n+4$. Conversely, depth $\le 12n+4 < 2((6n+1)+2)$ yields a cover of size $\le 6n+1$; one of the two disjoint copies uses $\le 3n$ cells, forcing a proper $3$-coloring of $G$ (`extract`). $\square$

*Informal complexity and noiseless remark.* For a simple $m$-edge graph, $H(G)$ has $6n$ vertices, $1 + 2m + 6n$ distinct masks, $18n$ cells, and $36n$ raw IDs, giving a polynomial sparse encoding and NP-hardness. Without faults, every triangle requires $2$ vertices and taking $(b,v,0), (b,v,1)$ covers all edges independently of $G$, giving exact noiseless optimum $8n$ raw requests.

---

## 6. Sharp Damage-Indexed Prices and Fixed-vs.-Adaptive Separation

Consider arbitrary ideal comparisons $\mathrm{obs} : W \times Q \to \{0,1\}$ and $\mathrm{truth} : W \to \{0,1\}$ across the first $2r+1$ panels (`Panels.Shared v r e τ`: at least $2r+1-e$ panels among $\{0,\dots,2r\}$ are completely honest on all tests; `Panels.Sparse v e τ`: at most $e$ individually corrupted cells anywhere; `sparse_shared` embeds `Sparse` into `Shared`). Cost is now *realized path length* $|u.\mathrm{trace}(t)|$.

A pristine world $w$ is *$b$-hard at budget $r$* (`Panels.Hard`) if every list of fewer than $b$ cells admits an opposite world $u$ differing from $w$ on at most $r$ listed cells (with multiplicity).

**Lemma 2 (Delayed adversary — `Plan.prefix_eq`, `Plan.delay` in [`ELK/Prices.lean`](ELK/Prices.lean)).** If tapes $t, u$ agree on the first $n$ queries of $p.\mathrm{trace}(t)$, and every tape $v$ differing from $t$ on at most $e$ coordinates satisfies $p.\mathrm{run}(v) \neq p.\mathrm{run}(u)$, then some tape $v$ differing from $t$ on at most $e$ coordinates satisfies $|p.\mathrm{trace}(v)| > n + e$.

**Theorem 4 (Damage-indexed frontier and fixed-vs.-adaptive gap — `Panels.frontier`, `Panels.simulate`, `One.adaptive`, `One.fixed`).**
1. **Unified frontier:** Suppose an ideal comparison tree computes $\mathrm{truth}$ in at most $m > 0$ queries on every world, and some world $w$ is $m(r+1)$-hard at budget $r$. Then a single raw tree $a$ is correct on all shared-panel tapes with up to $r$ dishonest panels and satisfies $|a.\mathrm{trace}(t)| \le 2(m(r+1) + e)$ whenever at most $e \le r$ panels are dishonest. Conversely, every raw tree valid merely on all $r$-sparse tapes incurs $|p.\mathrm{trace}(t)| \ge 2(m(r+1) + e)$ on some $e$-sparse tape for $w$.
2. **Exact gap for at-most-one defect (`ELK/Gap.lean`):** On $n \ge 1$ sites promised at most one defect, the adaptive worst-case raw cost at damage level $0 \le e \le r$ (among trees valid up to $r$ dishonest panels) is $2(n(r+1) + e)$, whereas any fixed-list raw design requires and achieves $2n(2r+1)$ raw endpoints. At $e = r$, adaptivity saves exactly $2r(n-1)$ queries ($64$ vs. $100$ at $n = 10, r = 2$).

*Proof sketch.* Upper bound (`poll_spec`, `simulate`): simulate the ideal tree by polling live panels at each query until $r+1$ agree, permanently expelling dissenters (each dishonest panel is charged at most once across the entire run) and keeping all agreeing and silent panels; double via `Plan.expand_spec`. Lower bound (`frontier`): compress $p$ via Lemma 1, take the first $m(r+1)-1$ queries on $w$'s clean tape, pick the $r$-close opposite world $u$ given by `Hard`, splice into an $r$-sparse tape for $u$, apply Lemma 2 at budget $e$, and lift back via Lemma 1. For at-most-one defect, sequential scanning gives $m = n$ and pigeonhole gives `One.hard`; for static lists, `One.quota` forces $2r+1$ occurrences of each `(site, polarity)` pair by splitting fewer than $2r+1$ occurrences into two size-$r$ fault sets. $\square$

---

## 7. Executable Finite Specialization, Full-View Collapse, and Boundary Examples

In [`ELK/Design.lean`](ELK/Design.lean), fix a public Boolean circuit $M$ with full activation vector $h(x)$, candidate views $v_k$ ($k \in K$), clean training list $T$, finite trial list $i \mapsto (s_i, c_i)$, and allowed fault patterns $\mathcal{F}$. Admissible worlds satisfy $Z(x) = f(v_k(h(x)))$ for one $k \in K$ and arbitrary $f$, $Y(x) = Z(x) \oplus M_{\mathrm{mask}}(x)$ with $M_{\mathrm{mask}}|_T = 0$, and $T(i) = Z(s_i) \oplus B(c_i)$ outside one $b \in \mathcal{F}$.

For each tuple $(k, l, b, e, x)$, form the $\mathbb{F}_2$ system `d.fork k l b e x` (`ELK/Obstruction.lean`) constraining $L[h_k(y)] = Y(y)$, $R[h_l(y)] = Y(y)$ on $y \in T$, $L[h_k(s_i)] \oplus R[h_l(s_i)] \oplus D[c_i] = 0$ on probes surviving both $b$ and $e$, and $L[h_k(x)] \oplus R[h_l(x)] = 1$. Verified $\mathbb{F}_2$ elimination (`certify`, `certify_spec`, `check_iff` in [`ELK/Transport.lean`](ELK/Transport.lean)) returns either a satisfying assignment—which `coloring_twin` turns into opposite-answer worlds sharing a single raw transcript—or a checkable XOR derivation of $0 = 1$. Thus `d.test x` decides universal identifiability before seeing any transcript (`elicitation_iff`, `test_iff`, `sharp`, `failed_test`), `d.report` and `d.selective` give executable total and abstaining reporters (`selective_iff`), `d.feasible && d.test x` characterizes nonvacuous acceptance (`acceptance`), and `d.minimax` proves exact minimax error counts ($0$ if certified, $\lceil N/2 \rceil$ otherwise) on $N \ge 1$ equiprobable seeds.

**Theorem 5 (Full-view collapse — `Design.subsumes`, `Design.collapse`, `fresh_collision` in [`ELK/Collapse.lean`](ELK/Collapse.lean)).** Replacing the candidate view list with arbitrary decoding of the full activation vector `d.full` subsumes all admissible worlds of $d$, and `d.full` identifies $x$ if and only if for every pair $b, e \in \mathcal{F}$, $h(x)$ is reachable from $\{h(y) : y \in T\}$ via surviving two-step walks through shared channels (`Anchored b e`). In particular, if $\mathcal{F}$ is nonempty and $h(x)$ matches no training or measured probe activation, `d.full` suffers a collision at $x$.

**Boundary Example 1 (`ELK/Vault.lean`, `ELK/Queries.lean`).** A three-wire XOR circuit $Y(x_1,x_2) = x_1 \oplus x_2$ with training $[(0,0),(1,0)]$, target $(0,1)$, and views $\{x_1, x_1 \oplus x_2\}$ exhibits: (i) the `diagonal_trap` at $n = 0$ channels (each single view identifies $(0,1)$ alone, yet both together collide); (ii) exact channel transition `phase` ($2r < n$), witnessed sharply by `stolen` and `intact` (`deceptive_pair`); (iii) exact adaptive raw query cost `Vault.price` $= 4r + 2$ for $n \ge 2r + 1$; and (iv) breakdown under every single-endpoint, polarity-split, or baseline-anchor ablation (`ablations`) as well as erasure of syntax conventions under behavioral invariance (`syntax_gap`).

**Boundary Example 2 (`ELK/Bridge.lean`, `ELK/Collapse.lean`).** Four exposures over two channels measure $(\mathrm{west}, \mathrm{mid})$ and $(\mathrm{mid}, \mathrm{east})$ without ever measuring the target or training anchors (`held_out`). Two candidate views exchange which endpoint shares the negative anchor and which shares the target. The four-bit XOR cancels both biases and the middle fact, recovering the target universally (`exact_transport`) even on transcripts where every measured intermediate fact is simultaneously ambiguous (`ambiguous_inputs`, `selective_transfer`). Deleting any single exposure (`indispensable`), removing the negative anchor, adding a switching view (`prior_ablations`), or closing over full activations (`full_collision`) destroys identification.

---

## 8. Limitations and External Validity

The main limitation is **external validity of the physical restrictions**:
1. Observed reference action responses do not establish a hidden nuisance-state cap $k$; one spare state defeats identification (Theorem 1(2), Theorem A(3)).
2. Baseline predictive accuracy does not certify responses to physical interventions, persistent channel calibrations, or fault budgets.
3. Candidate-view priors presuppose that the true fact factors through a listed view; relaxing to all activations collapses identifiability to direct anchor reachability (Theorem 5).
4. Polynomial encoding size, NP-hardness in sparse representation, and the noiseless $8n$ optimum are mathematical commentary outside the Lean kernel.

---

## 9. Machine-Checked Verification (Lean 4)

All results are verified in standalone Lean `4.33.0` (`leanprover/lean4:v4.33.0`) with zero external dependencies (`lake-manifest.json` has an empty package list). Running `./run.sh` builds all 19 modules with `moreLeanArgs = ["--trust=0"]`, audits every declaration via `Audit.lean` (`Lean.collectAxioms`), and replays all 19 modules with `lake env leanchecker --verbose ELK`.

- **Verified counts:** 19 modules, 1,290 declarations, 650 theorem declarations (184 explicit source theorems: 153 public and 31 private, plus 466 generated proofs).
- **Soundness:** 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms; transitive axiom union `[propext, Quot.sound, Classical.choice]`.

---

## References

- E. Abbe, A. S. Bandeira, A. Bracher, and A. Singer (2014). *Decoding binary node labels from censored edge measurements: Phase transition and efficient recovery.* arXiv:1404.4749.
- M. Anastasio and C. Cabrelli (2009). *Sampling in a union of frame generated subspaces.* arXiv:0904.0270.
- D. Bhattacharjee et al. (2026). Preprint, §9.1. https://www.preprints.org/manuscript/202606.1351
- C. Burns, H. Ye, D. Klein, and J. Steinhardt (2022). *Discovering latent knowledge in language models without supervision.* arXiv:2212.03827.
- M. Chen, C. Liu, Z. Liu, Z. Li, and J. Sun (2024). *Identifiability matters: Revealing the hidden recoverable condition in unbiased learning to rank.* ICML, PMLR 235.
- Y. Chen, C. Suh, and A. J. Goldsmith (2015). *Information recovery from pairwise measurements.* arXiv:1504.01369.
- P. Christiano, A. Cotra, and M. Xu (2021). *Eliciting latent knowledge: How to tell if your eyes deceive you.* Alignment Research Center technical report.
- P. Christiano, E. Neyman, and M. Xu (2022). *Formalizing the presumption of independence.* arXiv:2211.06738.
- P. Costa, M. Pasin, A. Bessani, and M. Correia. *Medusa: An efficient cloud fault-tolerant MapReduce.* https://www.dpss.inesc-id.pt/~mpc/pubs/medusa-efficient-cloud-fault-tolerant-mapreduce-ieee.pdf
- A. F. DePavia, O. Medrano Martín del Campo, and E. Tani (2024). *Optimal algorithms for learning partitions with faulty oracles.* NeurIPS 2024.
- V. Doshi, D. Shah, M. Médard, and M. Effros. *Functional compression through graph coloring.* https://www.mit.edu/~medard/itmanet/papers/dcc.pdf
- S. Farquhar, V. Varma, Z. Kenton, J. Gasteiger, V. Mikulik, and R. Shah (2023). *Challenges with unsupervised LLM knowledge discovery.* arXiv:2312.10029.
- H. Fawzi, P. Tabuada, and S. Diggavi (2014). *Secure estimation and control for cyber-physical systems under adversarial attacks.* IEEE Trans. Autom. Control 59(6):1454–1467 (arXiv:1205.5073).
- L. Finke, H. Bhatnagar, E. Dodd, F. R. Ward, Y.-A. de Montjoye, and M. Bethge (2026). *Towards robust model organisms for eliciting latent knowledge.* arXiv:2610.26698.
- M. Firer (2019). *Alternative metrics.* arXiv:1911.12396.
- K. Friedl, F. R. Ward, P. Y. Rapoport, T. Everitt, and J. Richens (2026). *The impossibility of eliciting latent knowledge.* arXiv:2606.12268.
- E. M. Gabidulin (1973). *Combinatorial metrics in coding theory.* Proc. 2nd Int. Symp. Information Theory, pp. 169–176.
- A. Geiger, D. Ibeling, A. Zur, M. Chaudhary, S. Chauhan, J. Huang, et al. (2025). *Causal abstraction: A theoretical foundation for mechanistic interpretability.* JMLR (arXiv:2301.04709).
- A. Göbel, M. Pappik, and L. Schiller (2026). *Information-theoretic thresholds for bipartite latent-space graphs under noisy observations.* COLT, PMLR 336.
- Y. Gu, X. Li, and Y. Xu (2025). *Tight bounds for noisy computation of high-influence functions, connectivity, and threshold.* COLT, PMLR 291.
- N. Gupta and N. H. Vaidya (2019). *Randomized reactive redundancy for Byzantine fault-tolerance in parallelized learning.* arXiv:1912.09528.
- J. Harviainen, F. Sommer, and M. Sorge (2025). *Improving decision trees through the lens of parameterized local search.* NeurIPS 2025.
- L. Hyafil and R. L. Rivest (1976). *Constructing optimal binary decision trees is NP-complete.* Information Processing Letters 5(1):15–17.
- C. Kenyon and A. C. Yao (1990). *On evaluating Boolean functions with unreliable tests.* Int. J. Found. Comput. Sci. 1(1):1–10.
- A. Lenz, R. Bitar, A. Wachter-Zeh, and E. Yaakobi (2021). *Function-correcting codes.* arXiv:2102.03094.
- X. Li, S.-O. Kaba, and S. Ravanbakhsh (2025). *On the identifiability of causal abstractions.* arXiv:2503.10834.
- Z. Li, Y. Mo, and F. Hao (2019). *Game theoretical approach to sequential hypothesis test with Byzantine sensors.* arXiv:1909.02909.
- R. Maharjan and T. Watson (2022). *Complexity of fault tolerant query complexity.* FSTTCS, LIPIcs 250, pp. 26:1–26:16.
- A. Mallen, M. Brumley, J. Kharchenko, and N. Belrose (2023). *Eliciting latent knowledge from quirky language models.* arXiv:2312.01037.
- M. Méloux, F. Portet, S. Maniu, and M. Peyrard (2025). *Everything, everywhere, all at once: Is mechanistic interpretability identifiable?* ICLR 2025.
- R. Meng and A. Ramamoorthy (2024). *Quantum advantage in zero-error function computation with side information.* arXiv:2402.01549.
- A. Montanaro (2013). *A composition theorem for decision tree complexity.* arXiv:1302.4207.
- J.-J. Park, S.-J. Choi, J. Jeong, T. Yoon, and J.-W. Lee (2026). *MechELK: A mechanistic interpretability framework for eliciting latent knowledge in large language models.* arXiv:2605.28825.
- E. Pilliat (2025). *Recovering labels from crowdsourced data: An optimal and polynomial-time method.* COLT, PMLR 291.
- P. Y. Rapoport, F. R. Ward, and K. Friedl (2026). *Further obstructions to solving the ELK problem.* TAIS 2026.
- F. Roger, R. Greenblatt, M. Nadeau, B. Shlegeris, and N. Thomas (2023). *Benchmarks for detecting measurement tampering.* arXiv:2308.15605.
- D. Stein and B. Andres (2021). *Inapproximability of a pair of forms defining a partial Boolean function.* arXiv:2102.04703.
- B. Varıcı, E. Acartürk, K. Shanmugam, and A. Tajer (2024). *Linear causal representation learning from unknown multi-node interventions.* NeurIPS 2024 (and AISTATS, PMLR 238, 2024).
- H. S. Witsenhausen (1976). *The zero-error side information problem and chromatic numbers.* IEEE Trans. Inf. Theory 22(5):592–593.
- G. Xu (2017). *Identifiability of restricted latent class models with binary responses.* Ann. Stat. 45(2):675–707 (arXiv:1603.04140).
- C. Yvernes, M. Clausel, E. Devijver, and E. Gaussier (2026). *Causal abstractions: A strict hierarchy of criteria.* arXiv:2610.13520.
- J. Zhang, J. Tian, and E. Bareinboim (2022). *Partial counterfactual identification from observational and experimental data.* ICML, PMLR 162.
