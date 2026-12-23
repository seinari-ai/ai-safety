# Topological Obstructions, Filter-Probe Models, and Sharpness for the Converse Lawvere Problem

**Seinari Research**  
December 2026

## Abstract

Scott Garrabrant's Converse Lawvere Problem (2017), motivated by naturalized decision theory and Qiaochu Yuan's question (2013, 2017) on recovering Brouwer's fixed-point theorem from Lawvere's fixed-point theorem, asks whether there exist a topological space $X$ and a jointly continuous map $f : X \times X \to [0, 1]$ whose sections $\{f(x, \cdot) : x \in X\}$ exhaust $C(X, [0, 1])$. The conjecture remains open in ZFC. We establish six groups of machine-checked Lean 4 (`--trust=0`) results that characterize the problem in filter-theoretic terms, rule out broad classes of topological spaces under strictly weakened continuity hypotheses, and prove sharpness of the resulting boundary.

Specifically: (1) the existence of a Lawvere domain for $I = [0, 1]$ in $\mathbf{Top}$ is equivalent to the existence of a centered filter-probe model, whose realized topology is always $T_0$ and fails $T_1$ whenever any non-principal probe exists; (2) no space admitting a clopen separator between $\{x : f(x, x) \le 1/3\}$ and $\{x : f(x, x) \ge 2/3\}$ satisfies surjectivity, ruling out extremally disconnected spaces, $P$-spaces, strongly zero-dimensional spaces, Lindelöf spaces with a clopen basis, Baire space $\mathbb{N}^\mathbb{N}$, and all Cantor cubes $\{0, 1\}^\iota$ under diagonal continuity alone; (3) no countably compact space—with zero separation axioms and assuming only separate continuity—admits a surjection onto $C(X, I)$, ruling out all compact spaces, $\Sigma$-products of compact or countably compact spaces, $\omega_1$, and the long line, strictly complementing the known $\sigma$-compact obstruction; (4) no paracompact Hausdorff space—and hence no metric space of arbitrary cardinality (via Stone's theorem), no Lindelöf regular Hausdorff space (via a formalized proof of Morita's theorem), no paracompact Hausdorff manifold, and no CW complex—admits even a *diagonally jointly continuous* surjection onto $C(X, I)$; (5) no Lawvere domain $X$ for $I$ admits a continuous map $s : X \times I \to X$ with surjective pullback $s^* : C(X, I) \to C(X \times I, I)$ (in particular, $X \times I$ is never a retract of $X$), proved via an elementary explicit fixed-point-free continuous self-map of $C(I, I)$; and (6) Theorem 4 is sharp: dropping the paracompact Hausdorff hypothesis allows diagonal joint continuity, right-factor continuity, diagonal continuity, and surjectivity simultaneously on a non-$T_1$ topology on $C(I, I)$. Every theorem and lemma is verified in Lean 4.33.0 under `--trust=0` using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

---

## 1. Introduction

Lawvere's fixed-point theorem [Lawvere, 1969; Yanofsky, 2003] states that in any cartesian closed category, if an object $X$ admits a point-surjective morphism $X \to Y^X$, then every endomorphism $Y \to Y$ has a fixed point. In the category of sets this immediately yields Cantor's theorem, since $\{0, 1\}$ admits a fixed-point-free negation map; in logic and computability it unifies Gödel's diagonal lemma, Tarski's undefinability theorem, and Kleene's recursion theorem.

Qiaochu Yuan [2013, 2017] asked whether this mechanism can be reversed in topology to recover Brouwer's fixed-point theorem: does there exist a topological space $X$ with a continuous surjection $X \to [0, 1]^X$? Scott Garrabrant [2017a] elevated this question to the *Converse Lawvere Problem* as a foundation for topological naturalized agents—viewing $X$ as a space of randomized agents observing one another, $f(x, y) \in [0, 1]$ as agent $x$'s cooperation probability against agent $y$, continuity of $f$ as stability of policies under small perturbations, and surjectivity as universal expressiveness of continuous policies—and introduced a stronger *ubiquitous* variant motivated by open-source cooperation [Garrabrant, 2017b]. Because $\mathbf{Top}$ is not cartesian closed, Garrabrant [2017a] noted the equivalent topology-free product formulation: find a topological space $X$ and a jointly continuous map $f : X \times X \to I$ (where $I = [0, 1]$) such that every continuous function $h : X \to I$ equals $f(x, \cdot)$ for some $x \in X$.

Naive diagonalization fails because $I$ satisfies the one-dimensional Brouwer fixed-point property. Indeed, if joint continuity is weakened to continuity of the diagonal $x \mapsto f(x, x)$ alone, a witness *does* exist on $X = C(I, I)$ [harfe, 2025]. Nevertheless, increasingly strong topological obstructions have narrowed where a jointly continuous witness could live:

- **Homeomorphisms and function-space retracts.** Sam Eisenstat [2017a] ruled out any homeomorphism $X \cong I^X$ by observing that Lawvere's construction would produce a continuous fixed-point selector $I^I \to I$, which cannot exist; Todd Trimble [2017] noted that the same obstruction rules out $I^X$ being a retract of $X$. (Trimble's subsequent Choquet-space attempt at a full refutation [Trimble, 2017] was retracted after Will Sawin [2017] noted non-closedness of continuous functions in the pointwise topology.)
- **Sup-dense images and compact Hausdorff spaces.** Eisenstat [2017b] noted that no continuous $e : X \to (I^X, d_\infty)$ has sup-dense image (passing to $\beta X$) and no compact Hausdorff $X$ admits a continuous surjection onto $D^X$ (since $D^X$ carries the sup-norm Banach-ball topology).
- **$\sigma$-compact spaces.** Stuart Armstrong [2019] gave an informal proof excluding Fréchet–Urysohn $\sigma$-compact spaces under the compact-open topology via Ascoli's theorem and Baire category. The upstream Lean 4 formalization `harfe/ai-safety-math-lean4` [harfe, 2025] strengthened this to `not_sigmaCompact`: no $\sigma$-compact space whatsoever (with zero separation axioms) admits a jointly continuous surjection onto $C(X, I)$.
- **Open status in ZFC.** An unrefereed preprint by Rupert McCallum [2020] claimed a ZFC refutation of continuous surjections $A \to [0, 1]^A$ when $[0, 1]^A$ carries the exponential topology, via an $\omega$-model $\mathcal{S} \models \mathsf{RCA}_0 + \neg \mathsf{WKL}_0$ and Simpson's equivalence between Brouwer's fixed-point theorem and $\mathsf{WKL}_0$ [Simpson, 1999, Theorem IV.7.7]. As documented in our companion literature analysis (`LITERATURE.md`), that argument has a gap for $I = [0, 1]$: Simpson's Theorem II.6.6 proves the intermediate value theorem—and hence the fixed-point property for every continuous endomorphism of $[0, 1]$—inside $\mathsf{RCA}_0$ alone, while Theorem IV.7.7 applies to $[0, 1]^n$ for $n \ge 2$. Thus the Converse Lawvere Problem remains open in ZFC.

### Summary of Results

| Result | Continuity assumed | Topological hypothesis | Lean 4 declaration(s) |
|---|---|---|---|
| Theorem 1 (Equivalence) | Jointly continuous | Arbitrary $X \in \mathbf{Top}$ | `hasLawvereDomain_iff_nonempty_model`, `Model.realize` |
| Theorem 2 (Clopen sep.) | None (given $C$) | Clopen separator $C$ | `not_clopenSep_diag` |
| Corollary 1 (Zero-dim./ED/$P$) | `ContinuousDiag` | Extr. disc., $P$-space, strongly 0-dim., Lindelöf clopen basis, $\mathbb{N}^\mathbb{N}$, $\{0, 1\}^\iota$ | `not_extremallyDisconnected`, `not_pSpace`, `not_stronglyZeroDimensional`, `not_lindelof_clopenBasis`, `not_baireSpace`, `not_cantorCube` |
| Theorem 3 (Count. comp.) | Separate continuity | Countably compact (no $T_i$) | `not_countablyCompact` |
| Theorem 4 & Corollary 2 | `JointlyContinuousDiag` | Paracompact $T_2$, any metric space, Lindelöf regular $T_2$ | `not_paracompact_t2`, `not_metricSpace`, `not_lindelof_regular_t2` |
| Theorem 5 & Corollary 3 | `JointlyContinuous` | $C^*$-embed. or retract $X \times I \triangleleft X$ | `not_cStar_embed_unitInterval`, `not_retract_prod_unitInterval` |
| Theorem 6 (Sharpness) | `JointlyContinuousDiag` + right continuous | Non-$T_1$ topology on $C(I, I)$ (witness exists) | `exists_jointlyContinuousDiag` |

All 24 public theorems and lemmas (70 Lean theorems across 3 modules, 119 declarations total) are formalized in Lean 4.33.0 under `--trust=0` with zero `sorry`, zero warnings, zero custom axioms, and standard axioms `propext`, `Classical.choice`, and `Quot.sound` only.

---

## 2. Formal Problem Statement and Continuity Hierarchy

Throughout, $I = [0, 1] \subset \mathbb{R}$ denotes the closed unit interval with its Euclidean subspace topology (Mathlib's `unitInterval`), and $C(X, D)$ denotes the set of continuous maps $X \to D$ (equipped with the compact-open topology whenever viewed as a topological space, as in Section 7).

**Definition 1 (Lawvere domains and continuity predicates).** Let $X$ and $D$ be topological spaces and $f : X \to X \to D$ a function, with uncurried form $\tilde{f} : X \times X \to D$, $\tilde{f}(x, y) = f(x, y)$.
1. $f$ satisfies *diagonal continuity* (`ContinuousDiag f`) if $x \mapsto f(x, x)$ is continuous on $X$.
2. $f$ satisfies *separate continuity* if $x \mapsto f(x, y)$ is continuous for every $y \in X$ and $y \mapsto f(x, y)$ is continuous for every $x \in X$.
3. $f$ satisfies *diagonal joint continuity* (`JointlyContinuousDiag f`) if $\tilde{f} : X \times X \to D$ is continuous at every diagonal point $(x, x) \in X \times X$.
4. $f$ satisfies *joint continuity* (`JointlyContinuous f`) if $\tilde{f} : X \times X \to D$ is continuous on all of $X \times X$.
5. $f$ satisfies the *surjectivity condition* (`SurjectivityCondition f`) if for every $h \in C(X, D)$ there exists $x \in X$ such that $f(x, y) = h(y)$ for all $y \in X$.

A space $D$ *has a Lawvere domain* (`HasLawvereDomain D`) if there exist a topological space $X$ and $f : X \to X \to D$ satisfying `JointlyContinuous f` and `SurjectivityCondition f`. The *Converse Lawvere Problem* (`MainConjecture`) is the proposition `HasLawvereDomain I`.

When the exponential object $I^X$ exists in $\mathbf{Top}$, a jointly continuous $f : X \times X \to I$ corresponds bijectively to a continuous map $X \to I^X$; Definition 1 avoids restricting to exponentiable spaces and matches both Garrabrant's product formulation [2017a] and the Lean target predicates of [harfe, 2025].

The continuity hypotheses form a strict hierarchy: `JointlyContinuous` implies both separate continuity and `JointlyContinuousDiag`, and `JointlyContinuousDiag` implies `ContinuousDiag`. Every obstruction proved under a weaker hypothesis automatically implies the corresponding obstruction for `MainConjecture` (and for Garrabrant's ubiquitous variant [2017b]).

Our sharpness construction in Section 8 invokes `hasFixedPoints_unitInterval`: every $h \in C(I, I)$ has a fixed point $t \in I$ with $h(t) = t$, proved directly in `ConverseLawvere/Defs.lean` by applying the intermediate value theorem to $\varphi(t) = h(\operatorname{proj}_{[0,1]}(t)) - t$ on $[0, 1]$ ($\varphi(0) \ge 0$, $\varphi(1) \le 0$).

---

## 3. Centered Filter-Probe Models and Equivalence with Top

A recurring heuristic in attempts to build a Converse Lawvere space is to relax from topological spaces to convergence spaces ($\mathbf{Conv}$) or Choquet/pseudotopological spaces ($\mathbf{PsTop}$), which are cartesian closed [Beattie and Butzmann, 2002]. Once convergence filters are centered at their limit points, the existence of a witness in this filter-probe sense is *logically equivalent* to `MainConjecture` in $\mathbf{Top}$.

**Definition 2 (Centered filter-probe model).** Let $A$ be a type. A *centered probe* on $A$ (`Probe A`) is a pair $p = (\mathrm{pt}, \mathrm{lim})$ consisting of a point $p.\mathrm{pt} \in A$ and a filter $p.\mathrm{lim}$ on $A$ satisfying $\mathrm{pure}(p.\mathrm{pt}) \le p.\mathrm{lim}$ (every set $S \in p.\mathrm{lim}$ contains $p.\mathrm{pt}$). The *principal probe* at $a \in A$ is $\mathrm{principalProbe}(a) = (a, \mathrm{pure}(a))$.

A *filter-probe model* on $A$ (`Model A`) consists of:
1. a set $\mathrm{test}$ of centered probes on $A$ containing $\mathrm{principalProbe}(a)$ for all $a \in A$;
2. an evaluator $\mathrm{eval} : A \to A \to I$ satisfying *pairwise joint convergence*: for all $p, q \in \mathrm{test}$, $\mathrm{eval.uncurry}_*(p.\mathrm{lim} \times^{\mathrm{s}} q.\mathrm{lim}) \le \mathcal{N}(\mathrm{eval}(p.\mathrm{pt}, q.\mathrm{pt}))$;
3. *scalar coverage*: for every $h : A \to I$ such that $h_*(p.\mathrm{lim}) \le \mathcal{N}(h(p.\mathrm{pt}))$ for all $p \in \mathrm{test}$, there exists $a \in A$ with $\mathrm{eval}(a, \cdot) = h$.

**Theorem 1 (Filter-probe equivalence; `hasLawvereDomain_iff_nonempty_model`, `Model.realize`).** `MainConjecture` holds in $\mathbf{Top}$ if and only if there exists a type $A$ carrying a nonempty `Model A`.

*Proof.* $(\Rightarrow)$ Given a topological space $X$ and a jointly continuous surjection $f : X \times X \to I$ onto $C(X, I)$, take $A = X$, $\mathrm{eval} = f$, and let $\mathrm{test}$ consist of all principal probes $(x, \mathrm{pure}(x))$ together with all neighborhood probes $(x, \mathcal{N}(x))$ (centered since $\mathrm{pure}(x) \le \mathcal{N}(x)$). Because every $p \in \mathrm{test}$ satisfies $p.\mathrm{lim} \le \mathcal{N}(p.\mathrm{pt})$, product monotonicity and continuity of $f$ at $(p.\mathrm{pt}, q.\mathrm{pt})$ yield pairwise joint convergence. If $h : X \to I$ respects every probe in $\mathrm{test}$, then respecting the neighborhood probes implies $h \in C(X, I)$, so surjectivity supplies $a \in X$ with $f(a, \cdot) = h$.

$(\Leftarrow)$ Given $m : \texttt{Model A}$, equip the subtype $X = m.\mathrm{test}$ with the topology `m.top` declaring $U \subseteq m.\mathrm{test}$ open if and only if $\forall p \in U,\, m.\mathrm{embed}^{-1}(U) \in p.\mathrm{val}.\mathrm{lim}$, where $m.\mathrm{embed}(a) = \mathrm{principalProbe}(a)$. Put $m.\mathrm{forget}(p) = p.\mathrm{val}.\mathrm{pt}$ and define $f(p, q) = m.\mathrm{eval}(m.\mathrm{forget}(p), m.\mathrm{forget}(q))$. Two filter-transfer lemmas hold for every $p \in m.\mathrm{test}$:
- `embed_lim`: $m.\mathrm{embed}_*(p.\mathrm{val}.\mathrm{lim}) \le \mathcal{N}(p)$. For any $S \in \mathcal{N}(p)$, choosing open $T \subseteq S$ with $p \in T$ gives $m.\mathrm{embed}^{-1}(T) \in p.\mathrm{val}.\mathrm{lim}$ by definition of `m.top`, hence $m.\mathrm{embed}^{-1}(S) \in p.\mathrm{val}.\mathrm{lim}$.
- `forget_lim`: $m.\mathrm{forget}_*(\mathcal{N}(p)) \le p.\mathrm{val}.\mathrm{lim}$. Given $S \in p.\mathrm{val}.\mathrm{lim}$, let $T = \{p\} \cup m.\mathrm{embed}(S)$. Centering gives $p.\mathrm{val}.\mathrm{pt} \in S$, so $m.\mathrm{forget}(T) \subseteq S$, and $T$ is open in `m.top` (since $m.\mathrm{embed}^{-1}(T) \supseteq S \in p.\mathrm{val}.\mathrm{lim}$ at $p$, and $a \in m.\mathrm{embed}^{-1}(T)$ at $m.\mathrm{embed}(a)$ for $a \in S$).

Joint continuity of $f$ at $(p, q)$ follows by composing `m.joint` with `forget_lim` on each factor. For surjectivity, let $h \in C(m.\mathrm{test}, I)$. By `embed_lim`, $(h \circ m.\mathrm{embed})_*(p.\mathrm{val}.\mathrm{lim}) \le \mathcal{N}(h(p))$. Since $\mathrm{pure}(p.\mathrm{val}.\mathrm{pt}) \le p.\mathrm{val}.\mathrm{lim}$ and $I$ is Hausdorff, uniqueness of limits forces $h(m.\mathrm{embed}(m.\mathrm{forget}(p))) = h(p)$ for all $p \in m.\mathrm{test}$. Thus $h \circ m.\mathrm{embed}$ respects every probe in $m.\mathrm{test}$, so scalar coverage supplies $a \in A$ with $m.\mathrm{eval}(a, \cdot) = h \circ m.\mathrm{embed}$, yielding $f(m.\mathrm{embed}(a), q) = h(q)$ for all $q \in m.\mathrm{test}$. $\square$

*Remark (Relation to $\mathbf{Conv}$/$\mathbf{PsTop}$ and failure of $T_1$).* The categories $\mathbf{Conv}$ and $\mathbf{PsTop}$ are not formalized in Lean, but mathematically any convergence relation $\mathcal{F} \to a$ yields a centered probe via $\mathcal{F} \mapsto \mathcal{F} \sqcup \mathrm{pure}(a)$ in Mathlib's filter order (intersecting $\mathcal{F}$ with the principal ultrafilter at $a$), preserving convergence of every $h : A \to I$ to $h(a)$. The realized topology `m.top` on $m.\mathrm{test}$ is always $T_0$ (every principal point $m.\mathrm{embed}(a)$ is open and every non-principal probe $p$ is closed), yet fails $T_1$ whenever any non-principal probe $p$ exists, because centering forces $m.\mathrm{embed}(p.\mathrm{val}.\mathrm{pt})$ into every open neighborhood of $p$.

---

## 4. Clopen-Separation Obstructions under Diagonal Continuity

**Theorem 2 (Clopen-separation obstruction; `not_clopenSep_diag`).** Let $X$ be a topological space and $f : X \to X \to I$ any function (with no continuity assumption). If there exists a clopen subset $C \subseteq X$ with $\{x : f(x, x) \le 1/3\} \subseteq C$ and $C \cap \{x : f(x, x) \ge 2/3\} = \varnothing$, then $f$ cannot satisfy `SurjectivityCondition f`.

*Proof.* Define $h(x) = 1$ if $x \in C$ and $h(x) = 0$ if $x \notin C$. Because $C$ is clopen, $h \in C(X, I)$. If $f(x, \cdot) = h$, then $x \in C$ yields $f(x, x) = 1 \ge 2/3$ (contradicting $x \notin C$), while $x \notin C$ yields $f(x, x) = 0 \le 1/3$ (contradicting $x \in C$). $\square$

**Corollary 1 (Six space-class obstructions under `ContinuousDiag`).** No function $f : X \to X \to I$ satisfying `ContinuousDiag f` and `SurjectivityCondition f` exists on any space $X$ in:
1. *Extremally disconnected spaces* (`not_extremallyDisconnected`, zero separation axioms), via $C = \overline{\{x : f(x, x) < 1/2\}}$.
2. *$P$-spaces* (`not_pSpace`, zero separation axioms; Gillman and Jerison [1960]), via $C = \{x : f(x, x) \le 1/3\} = \bigcap_{n \in \mathbb{N}} \{x : f(x, x) < 1/3 + 1/(n+1)\}$.
3. *Strongly zero-dimensional spaces* (`not_stronglyZeroDimensional`; Engelking [1989]), applying clopen zero-set separation to $g(x) = \max(0, \min(1, 3 f(x, x) - 1))$.
4. *Lindelöf spaces with a clopen basis* (`not_lindelof_clopenBasis`), extracting a countable clopen subcover $\{W_n\}$ of opens each disjoint from $\{f(x, x) \le 1/3\}$ or $\{f(x, x) \ge 2/3\}$, disjointifying $W'_n = W_n \setminus \bigcup_{k < n} W_k$, and taking $C = \bigcup \{W'_n : W'_n \cap \{f(x, x) \ge 2/3\} = \varnothing\}$.
5. *Baire space $\mathbb{N}^\mathbb{N}$* (`not_baireSpace`) and *every Cantor cube $\{0, 1\}^\iota$* (`not_cantorCube`), both Lindelöf with the standard cylinder clopen basis.

---

## 5. Countably Compact Obstruction under Separate Continuity

**Theorem 3 (Countably compact obstruction; `not_countablyCompact`).** Let $X$ be a countably compact topological space (no separation axiom assumed), and let $f : X \to X \to I$ be separately continuous. Then $f$ cannot satisfy `SurjectivityCondition f`.

*Proof.* Assume `SurjectivityCondition f`. Pick $y_0 \in X$ realizing $\operatorname{const}(0)$ and define $g(x) = f(x, y_0) \in C(X, I)$; surjectivity onto constants makes $g : X \to I$ surjective. Choose $(y_n)$ in $X$ with $g(y_n) = 1/(n+2)$. For each $m \in \mathbb{N}$, define the continuous ramp
$$\psi_m(t) = \max\!\left(0,\, \min\!\left(1,\, (m+1)(m+2)\left(t - \frac{1}{m+2}\right)\right)\right),$$
so $\psi_m(0) = 0$ for all $m$ and $\psi_m(1/(n+2)) = 1$ whenever $m \ge n + 1$. Pick codes $x_m \in X$ with $f(x_m, z) = \psi_m(g(z))$ for all $z \in X$. Countable compactness yields cluster points $x^*, y^* \in X$ of $(x_m)$ and $(y_n)$ along $\mathrm{atTop}$. Because any cluster point in $\mathbb{R}$ of a convergent sequence equals its limit, continuous image of cluster points gives four steps: (1) $g(y^*) = 0$ since $g(y_n) = 1/(n+2) \to 0$; (2) $f(x^*, y^*) = 0$ since $f(x_m, y^*) = \psi_m(0) = 0$; (3) for every $n$, $f(x^*, y_n) = 1$ since $f(x_m, y_n) = 1$ for $m \ge n + 1$; (4) $f(x^*, y^*) = 1$ since $f(x^*, y_n) = 1$ for all $n$. Contradiction. $\square$

*Remark.* Theorem 3 rules out all compact spaces (without Hausdorffness, generalizing Eisenstat [2017b]), all $\Sigma$-products of compact or countably compact spaces [Engelking, 1989], $\omega_1$, and the long line. (Unqualified $\Sigma$-products of non-countably-compact factors such as $\mathbb{N}$ or $\mathbb{R}$ are not countably compact and are not covered.) It is strictly incomparable with `not_sigmaCompact` [harfe, 2025]: $\omega_1$ and the long line are countably compact but not $\sigma$-compact, whereas $\mathbb{R}$ is $\sigma$-compact but not countably compact.

---

## 6. Paracompact Hausdorff, Metric, and Lindelöf Regular Obstructions

**Lemma 1 (Point-finite SDR for infinite sets; `exists_injective_mem_of_pointFinite_infinite`).** Let $\{V_i\}_{i \in \iota}$ be a point-finite family of infinite subsets of $X$. Then there exists an injective map $p : \iota \to X$ with $p(i) \in V_i$ for all $i \in \iota$.

*Proof.* Shrink each $V_i$ to a countably infinite range $C_i = \mathrm{range}(e_i) \subseteq V_i$. Define the overlap relation $\mathrm{adj}(i, j) \iff C_i \cap C_j \neq \varnothing$. Each neighborhood $\{j : \mathrm{adj}(i, j)\} \subseteq \bigcup_{n \in \mathbb{N}} \{j : e_i(n) \in V_j\}$ is a countable union of finite sets, hence countable. Breadth-first layers show every connected component $c$ of the equivalence relation generated by $\mathrm{adj}$ is countable. Enumerating each component via an injection $\mathrm{enc} : c \hookrightarrow \mathbb{N}$ and selecting greedily from the infinite set $C_i$ outside the finite set of points already chosen at stages $k < \mathrm{enc}(i)$ yields an injective selector $f_c : c \to X$ on each component. Setting $p(i) = f_{[i]}(i)$ is globally injective because $p(i) = p(j)$ witnesses $\mathrm{adj}(i, j)$ and therefore forces $i, j$ into the same component. $\square$

**Theorem 4 (Paracompact Hausdorff obstruction; `not_paracompact_t2`).** Let $X$ be a paracompact Hausdorff space and $f : X \to X \to I$ satisfy `JointlyContinuousDiag f`. Then $f$ cannot satisfy `SurjectivityCondition f`.

*Proof.* Assume `SurjectivityCondition f`.
1. *Diagonal oscillation cover.* By diagonal joint continuity, each $x \in X$ has an open neighborhood $U_x \ni x$ on which either $f < 3/4$ on $U_x \times U_x$ (if $f(x, x) \le 1/2$) or $f > 1/4$ on $U_x \times U_x$ (if $f(x, x) > 1/2$).
2. *Precise locally finite refinement.* Paracompactness (`precise_refinement`) yields a locally finite open refinement $\{V_x\}_{x \in X}$ with $V_x \subseteq U_x$ and $\bigcup_x V_x = X$. Write $\mathrm{isZero}(x)$ for $\forall u, v \in V_x,\, f(u, v) < 3/4$; otherwise $\forall u, v \in V_x,\, f(u, v) > 1/4$.
3. *Closed-hereditary finite-set region.* Let $S = \bigcup \{V_x : V_x \text{ finite}\}$. Every subset $T \subseteq S$ is a locally finite union of finite (hence closed in $T_2$) sets $T \cap V_x$, hence closed. Partition $S$ into $S_0 = \{y \in S : f(y, y) \le 1/4\}$, $S_1 = \{y \in S : f(y, y) \ge 3/4\}$, and $S_{\mathrm{mid}} = \{y \in S : 1/4 < f(y, y) < 3/4\}$.
4. *Injective representatives.* Let $\iota' = \{x : V_x \text{ infinite},\; (\mathrm{isZero}(x) \Rightarrow V_x \cap S_0 = \varnothing),\; (\neg\,\mathrm{isZero}(x) \Rightarrow V_x \cap S_1 = \varnothing)\}$ and $W_i = V_i \setminus (S_0 \cup S_1)$. Value bounds force $V_i \cap (S_0 \cup S_1) = \varnothing$, so $W_i = V_i$ is infinite and point-finite. Lemma 1 yields injective $p : \iota' \to X$ with $p(i) \in W_i$.
5. *Disjoint closed sets $A, B$.* Put $P_0 = \{p(i) : \mathrm{isZero}(i)\}$ and $P_1 = \{p(i) : \neg\,\mathrm{isZero}(i)\}$. Every $p(Q)$ is a locally finite union of singletons inside $V_x$, hence closed. Thus $A = S_0 \cup P_0 \cup (S_{\mathrm{mid}} \setminus P_1)$ and $B = S_1 \cup P_1$ are disjoint closed sets.
6. *Urysohn's lemma and contradiction.* Paracompact Hausdorff spaces are normal [Dieudonné, 1944], so Urysohn's lemma yields $h \in C(X, I)$ with $h|_B = 0$ and $h|_A = 1$. Pick $x \in X$ with $f(x, \cdot) = h$. If $x \in S$, each of the cases $x \in S_0$, $x \in S_1$, $x \in S_{\mathrm{mid}} \cap P_1$, and $x \in S_{\mathrm{mid}} \setminus P_1$ immediately contradicts $f(x, x) = h(x)$. If $x \notin S$, pick $k$ with $x \in V_k$; then $V_k$ is infinite, and either $V_k$ meets $S_0$ (or $S_1$) or $p(k) \in V_k$ lies in $P_0 \subseteq A$ (or $P_1 \subseteq B$), giving $y \in V_k$ with $1 = h(y) = f(x, y) < 3/4$ (when $\mathrm{isZero}(k)$) or $0 = h(y) = f(x, y) > 1/4$ (when $\neg\,\mathrm{isZero}(k)$). Contradiction. $\square$

**Lemma 2 (Morita's theorem; `paracompactSpace_of_lindelof_regular`).** Every Lindelöf regular topological space is paracompact [Morita, 1948].

*Proof.* Given an open cover $\{s_a\}$ of nonempty $X$, regularity supplies $a_x$ and open $W_x \ni x$ with $\overline{W_x} \subseteq s_{a_x}$; Lindelöfness extracts a countable subcover $\{W_{x_n}\}_{n \in \mathbb{N}}$. Setting $t_n = s_{a_{x_n}} \setminus \bigcup_{k < n} \overline{W_{x_k}}$ produces a locally finite open refinement of $\{s_a\}$. $\square$

**Corollary 2 (Metric and Lindelöf regular Hausdorff obstructions; `not_metricSpace`, `not_lindelof_regular_t2`).** Neither any metric space of arbitrary cardinality (via Stone's theorem [1948]) nor any Lindelöf regular Hausdorff ($T_3$) space (via Lemma 2) admits a map $f : X \to X \to I$ satisfying `JointlyContinuousDiag` and `SurjectivityCondition`.

*Remark.* Theorem 4 and Corollary 2 rule out every paracompact (in particular, second-countable) Hausdorff manifold and every CW complex (paracompact Hausdorff by Miyazaki [1952]). Non-paracompact, non-countably-compact Hausdorff manifolds such as the Prüfer surface fall outside Theorems 3 and 4.

---

## 7. Product-Retract and $C^*$-Embedding Obstructions

Whereas Eisenstat [2017a] and Trimble [2017] rule out $I^X$ being a retract of $X$ via nonexistence of a continuous fixed-point selector $C(I, I) \to I$, we rule out even $X \times I$ being a retract of (or $C^*$-embedded into) $X$ via an elementary fixed-point-free continuous self-map of the noncompact closed convex set $C(I, I)$ [Klee, 1955].

**Lemma 3 (Explicit fixed-point-free self-map of $C(I, I)$; `continuous_shiftNoFix`, `shiftNoFix_ne`).** Equip $C(I, I)$ with the compact-open (uniform) topology and define $\Phi : C(I, I) \to C(I, I)$ by
$$(\Phi h)(t) = \max\!\left(0,\, \min\!\left(1,\, h(t^2) - (1 - t^2)\,h(0) + t^2\,(1 - h(1))\right)\right) \qquad (t \in I).$$
Then $\Phi$ is continuous and satisfies $\Phi(h) \neq h$ for every $h \in C(I, I)$.

*Proof.* Continuity follows from `ContinuousMap.continuous_of_continuous_uncurry` and joint continuity of evaluation on $C(I, I) \times I$. If $\Phi(h) = h$, evaluating at $t = 0$ and $t = 1$ yields $h(0) = 0$ and $h(1) = 1$, whence $h(t^2) = h(t)$ for all $t \in I$, and by induction $h(t^{2^n}) = h(t)$ for all $n \in \mathbb{N}$. For every $t \in [0, 1)$, $t^{2^n} \to 0$ forces $h(t) = h(0) = 0$. Taking $t_n = 1 - 1/(n+2) \to 1$ then forces $1 = h(1) = \lim_n h(t_n) = 0$, a contradiction. $\square$

**Theorem 5 ($C^*$-embedding obstruction; `not_cStar_embed_unitInterval`).** Let $(X, f)$ satisfy both `JointlyContinuous f` and `SurjectivityCondition f` for $I = [0, 1]$. Then no continuous map $s : X \times I \to X$ has surjective pullback $s^* : C(X, I) \to C(X \times I, I)$, $k' \mapsto k' \circ s$.

*Proof.* Define $F : X \to X \to C(I, I)$ by $F(x, y)(t) = f(x, s(y, t))$, whose uncurrying $X \times X \to C(I, I)$ is continuous since $I$ is locally compact Hausdorff. Then $k(x, t) = \Phi(F(x, x))(t)$ lies in $C(X \times I, I)$. Lifting $k$ to $k' \in C(X, I)$ with $k' \circ s = k$ and picking $x_0 \in X$ with $f(x_0, \cdot) = k'$ yields $\Phi(F(x_0, x_0)) = F(x_0, x_0)$, contradicting Lemma 3. $\square$

**Corollary 3 (No product retract $X \times I \triangleleft X$; `not_retract_prod_unitInterval`).** No Lawvere domain $X$ for $I$ admits continuous maps $s : X \times I \to X$ and $r : X \to X \times I$ with $r \circ s = \mathrm{id}_{X \times I}$.

---

## 8. Sharpness of Diagonal Joint Continuity on Non-Hausdorff Spaces

**Theorem 6 (Sharpness witness; `exists_jointlyContinuousDiag`).** There exist a topological space $X$ and a function $f : X \to X \to I$ satisfying simultaneously:
1. `JointlyContinuousDiag f`;
2. $\forall x \in X,\, \mathrm{Continuous}(f(x, \cdot))$ (right-factor continuity);
3. `ContinuousDiag f`;
4. `SurjectivityCondition f`; and
5. $\neg\,\texttt{T1Space X}$ ($X$ is not $T_1$, hence non-Hausdorff).

*Proof.* Set $X = C(I, I)$, choose a fixed-point selector $\operatorname{fp} : C(I, I) \to I$ using `hasFixedPoints_unitInterval`, and define $f(h, k) = h(\operatorname{fp}(k))$ and $c(t) = \operatorname{const}_I(t)$ (so $\operatorname{fp}(c(t)) = t$). Topologize $X$ by the subbasis
$$U(h_0; \delta, \varepsilon) = \bigl\{k \in C(I, I) : |\operatorname{fp}(k) - \operatorname{fp}(h_0)| < \delta \;\land\; \forall t \in I,\; |t - \operatorname{fp}(h_0)| < \delta \Rightarrow |k(t) - \operatorname{fp}(h_0)| < \varepsilon\bigr\}$$
for $h_0 \in C(I, I)$ and $\delta, \varepsilon > 0$.
1. *Continuity of $\operatorname{fp}$, right-factor continuity, and `ContinuousDiag f`.* Because $k \in U(k; \delta, 2)$, $\operatorname{fp} : X \to I$ is continuous, giving right-factor continuity $k \mapsto h(\operatorname{fp}(k))$ and diagonal continuity $h \mapsto h(\operatorname{fp}(h)) = \operatorname{fp}(h)$.
2. *`JointlyContinuousDiag f`.* Given $h \in X$ and $\varepsilon > 0$, continuity of $h$ at $\operatorname{fp}(h)$ yields $\delta > 0$ with $h \in U(h; \delta, \varepsilon)$; any $(h', k') \in U(h; \delta, \varepsilon)^2$ satisfies $|h'(\operatorname{fp}(k')) - \operatorname{fp}(h)| < \varepsilon$.
3. *Continuity of $c$ and specialization collapse.* Since $c^{-1}(U(h_0; \delta, \varepsilon)) = B(\operatorname{fp}(h_0), \min(\delta, \varepsilon))$, $c : I \to X$ is continuous. Structural induction on open sets proves $\forall h \in A,\, c(\operatorname{fp}(h)) \in A$ (on a subbasic set $U(h_0; \delta, \varepsilon)$, applying the second clause to $t = \operatorname{fp}(h)$ gives $|\operatorname{fp}(h) - \operatorname{fp}(h_0)| < \varepsilon$, so $c(\operatorname{fp}(h)) \in U(h_0; \delta, \varepsilon)$).
4. *`SurjectivityCondition f`.* For any $g \in C(X, I)$, put $k' = g \circ c \in C(I, I)$. Specialization collapse plus Hausdorffness of $I$ forces $g(c(\operatorname{fp}(h))) = g(h)$ for all $h \in X$, so $f(k', h) = g(h)$.
5. *Failure of $T_1$.* The identity $\mathrm{id}_I \in C(I, I)$ satisfies $c(\operatorname{fp}(\mathrm{id}_I)) \neq \mathrm{id}_I$ (since $\mathrm{id}_I(0) \neq \mathrm{id}_I(1)$), yet every open neighborhood of $\mathrm{id}_I$ contains $c(\operatorname{fp}(\mathrm{id}_I))$. $\square$

*Remark.* Theorem 6 does not resolve `MainConjecture`: it achieves diagonal joint continuity and right-factor continuity, not off-diagonal joint continuity. Any refutation on non-Hausdorff spaces—including the $T_0$, non-$T_1$ realizations of Theorem 1—must genuinely exploit off-diagonal joint continuity.

---

## 9. Remaining Open Frontier, Proof Map, and Limitations

Combining `not_sigmaCompact` [harfe, 2025] with Theorems 1–6, any witness $(X, f)$ to `MainConjecture` must be:
1. non-$\sigma$-compact and non-countably-compact (ruling out compact spaces, $\Sigma$-products of compact/countably compact spaces, $\omega_1$, and the long line);
2. non-paracompact-Hausdorff (ruling out all metric spaces, Lindelöf regular $T_2$ spaces, paracompact Hausdorff manifolds, and CW complexes);
3. non-extremally-disconnected, non-$P$-space, non-strongly-zero-dimensional, and not Lindelöf with a clopen basis (ruling out $\mathbb{N}^\mathbb{N}$ and all Cantor cubes $\{0, 1\}^\iota$);
4. free of any continuous $s : X \times I \to X$ with $s^* : C(X, I) \twoheadrightarrow C(X \times I, I)$ (so $X \times I$ is not a retract of $X$, alongside Eisenstat–Trimble ruling out $I^X \triangleleft X$);
5. equivalent to a centered filter-probe `Model A` whose canonical realization in $\mathbf{Top}$ is $T_0$ and non-$T_1$ whenever any non-principal probe exists.

Surviving candidate classes include non-paracompact, non-countably-compact Hausdorff spaces (such as the Prüfer surface) and non-$T_1$ / non-Hausdorff spaces.

**Limitations.** `MainConjecture` remains open in ZFC. Our obstructions automatically exclude Garrabrant's ubiquitous variant on all excluded classes, but do not address ubiquity-specific obstructions or higher-dimensional cubes beyond $I \triangleleft I^n$. The categorical discussion of $\mathbf{Conv}$ and $\mathbf{PsTop}$ in Section 3 is mathematical prose not formalized in Lean.

### Proof Map

| Paper statement | Lean file | Verified Lean 4 declaration(s) |
|---|---|---|
| 1D Brouwer on $I = [0, 1]$ | `Defs.lean` | `hasFixedPoints_unitInterval` |
| Theorem 1 (Filter-probe equiv.) | `NewObstructions.lean` | `Model.embed_lim`, `Model.forget_lim`, `Model.realize`, `hasLawvereDomain_iff_nonempty_model` |
| Theorem 2 (Clopen separator) | `NewObstructions.lean` | `not_clopenSep_diag` |
| Corollary 1 (6 classes) | `NewObstructions.lean` | `not_extremallyDisconnected`, `not_pSpace`, `not_stronglyZeroDimensional`, `not_lindelof_clopenBasis`, `not_baireSpace`, `not_cantorCube` |
| Theorem 3 (Count. compact) | `NewObstructions.lean` | `not_countablyCompact` |
| Lemma 1 (Point-finite SDR) | `NewObstructions.lean` | `exists_injective_mem_of_pointFinite_infinite` |
| Theorem 4 (Paracompact $T_2$) | `NewObstructions.lean` | `jointlyContinuousDiag_of_jointlyContinuous`, `not_paracompact_t2` |
| Lemma 2 & Corollary 2 | `NewObstructions.lean` | `not_metricSpace`, `paracompactSpace_of_lindelof_regular`, `not_lindelof_regular_t2` |
| Lemma 3 (No-fix map on $C(I, I)$) | `NewObstructions.lean` | `continuous_shiftNoFix`, `shiftNoFix_ne` |
| Theorem 5 & Corollary 3 | `NewObstructions.lean` | `not_cStar_embed_unitInterval`, `not_retract_prod_unitInterval` |
| Theorem 6 (Sharpness witness) | `NewObstructions.lean` | `exists_jointlyContinuousDiag` |
| Project-wide axiom audit | `Audit.lean` | `Seinari.auditProject` (3 modules, 119 decls, 70 thms) |

---

## References

- **Armstrong (2019).** S. Armstrong. *No surjection onto function space for manifold $X$.* AI Alignment Forum, January 9, 2019. https://www.alignmentforum.org/posts/eqi83c2nNSX7TFSfW/no-surjection-onto-function-space-for-manifold-x
- **Beattie and Butzmann (2002).** R. Beattie and H.-P. Butzmann. *Convergence Structures and Applications to Functional Analysis.* Kluwer Academic Publishers, Dordrecht, 2002.
- **Dieudonné (1944).** J. Dieudonné. Une généralisation des espaces compacts. *Journal de Mathématiques Pures et Appliquées* (9), 23:65–76, 1944. https://www.numdam.org/item/JMPA_1944_9_23__65_0.pdf
- **Eisenstat (2017a).** S. Eisenstat. Answer to "Is there a topological space $X$ homeomorphic to the space of continuous functions from $X$ to $[0, 1]$?" MathOverflow 265247, March 22, 2017. https://mathoverflow.net/a/265247
- **Eisenstat (2017b).** S. Eisenstat. Comment on MathOverflow 136582. MathOverflow, April 22, 2017. https://mathoverflow.net/questions/136478/
- **Eisenstat (2017c).** S. Eisenstat. *Reflective oracles as a solution to the converse Lawvere problem.* Originally published November 30, 2017; reposted AI Alignment Forum, November 28, 2018. https://www.alignmentforum.org/posts/5bd75cc58225bf067037550d/reflective-oracles-as-a-solution-to-the-converse-lawvere
- **Engelking (1989).** R. Engelking. *General Topology.* Revised and completed edition, Sigma Series in Pure Mathematics, Vol. 6. Heldermann Verlag, Berlin, 1989.
- **Garrabrant (2017a).** S. Garrabrant. *Formal open problem in decision theory.* Originally published March 31, 2017; reposted AI Alignment Forum, November 28, 2018. https://www.alignmentforum.org/posts/5bd75cc58225bf06703753a9/formal-open-problem-in-decision-theory
- **Garrabrant (2017b).** S. Garrabrant. *The ubiquitous converse Lawvere problem.* Originally published October 20, 2017; reposted AI Alignment Forum, November 28, 2018. https://www.alignmentforum.org/posts/5bd75cc58225bf06703753b9/the-ubiquitous-converse-lawvere-problem
- **Gillman and Jerison (1960).** L. Gillman and M. Jerison. *Rings of Continuous Functions.* Van Nostrand, Princeton, NJ, 1960.
- **Grothendieck (1952).** A. Grothendieck. Critères de compacité dans les espaces fonctionnels généraux. *American Journal of Mathematics*, 74(1):168–186, 1952.
- **harfe (2025).** `ai-safety-math-lean4`: Formalized AI safety math collection (commit `ceb3d544122acca3ccf027df9d3f35303b482901`). https://github.com/harfe/ai-safety-math-lean4
- **Klee (1955).** V. L. Klee. Some topological properties of convex sets. *Transactions of the American Mathematical Society*, 78(1):30–45, 1955. https://www.ams.org/journals/tran/1955-078-01/S0002-9947-1955-0069388-5/S0002-9947-1955-0069388-5.pdf
- **Lawvere (1969).** F. W. Lawvere. Diagonal arguments and cartesian closed categories. *Lecture Notes in Mathematics* 92, pp. 134–145, Springer, 1969; reprinted in *Reprints in Theory and Applications of Categories*, No. 15, pp. 1–13, 2006. http://www.tac.mta.ca/tac/reprints/articles/15/tr15.pdf
- **McCallum (2020).** R. McCallum. Brouwer fixed point theorem as a corollary of Lawvere. arXiv:2005.01563v2 [math.LO], May 20, 2020. https://arxiv.org/abs/2005.01563
- **Miyazaki (1952).** H. Miyazaki. The paracompactness of CW-complexes. *Tohoku Mathematical Journal* (2), 4(3):309–313, 1952.
- **Morita (1948).** K. Morita. Star-finite coverings and the star-finite property. *Mathematica Japonicae*, 1(2):60–68, 1948.
- **Sawin (2017).** W. Sawin. Answer 267164 and comments on Answer 267603 (MathOverflow 136478), April 14 and April 19, 2017. https://mathoverflow.net/a/267164
- **Simpson (1999).** S. G. Simpson. *Subsystems of Second Order Arithmetic.* Perspectives in Mathematical Logic, Springer, Berlin, 1999.
- **Stone (1948).** A. H. Stone. Paracompactness and product spaces. *Bulletin of the American Mathematical Society*, 54(10):977–982, 1948.
- **Trimble (2017).** T. Trimble. Comment on MathOverflow 264850 and Answer 267603 (retracted April 23, 2017). https://mathoverflow.net/a/267603
- **Yanofsky (2003).** N. S. Yanofsky. A universal approach to self-referential paradoxes, incompleteness and fixed points. *Bulletin of Symbolic Logic*, 9(3):362–386, 2003. https://arxiv.org/abs/math/0305282
- **Yuan (2013).** Q. Yuan. Can the Lawvere fixed point theorem be used to prove the Brouwer fixed point theorem? MathOverflow 136478, July 12, 2013. https://mathoverflow.net/questions/136478/can-the-lawvere-fixed-point-theorem-be-used-to-prove-the-brouwer-fixed-point-the
- **Yuan (2017).** Q. Yuan. Is there a topological space $X$ homeomorphic to the space of continuous functions from $X$ to $[0, 1]$? MathOverflow 264850, March 17, 2017. https://mathoverflow.net/questions/264850/is-there-a-topological-space-x-homeomorphic-to-the-space-of-continuous-functions

