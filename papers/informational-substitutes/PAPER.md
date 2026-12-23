# Local Pooling Characterizations and Certification Complexity for Informational Substitutes and Complements

**Seinari Research**  
December 2026

## Abstract

When do multiple Bayesian signals exhibit diminishing or increasing marginal value for a decision maker? Chen and Waggoner (FOCS 2016; arXiv:1703.08636) defined a three-level hierarchy—weak, moderate, and strong informational substitutes and complements—by quantifying over whole-signal subsets, deterministic summaries, and arbitrary randomized garblings bounded in the Blackwell order. We establish four machine-checked results for this six-property hierarchy across all finite Bayesian information sources and arbitrary convex simplex scores (without smoothness, strict convexity, full support, or signal independence). First, we eliminate the global disclosure quantifier and Bregman gradients via a local single-column pooling characterization: weak properties reduce to two-coordinate squares, while moderate and strong properties reduce to single-cell pooling stencils $L(t)$ weighted by binary (moderate) or rational (strong) marks on the 1-homogeneous perspective height $H(z) = |z|\,G(z/|z|)$, handling boundary-discontinuous convex scores and arbitrary measurable report spaces. Second, we prove that explicit finite rational counterexamples are sound and complete for all six properties and establish an exact witness-size dichotomy: for input bit-length $N$, negative certificates fit in $30(N+1)$ bits for weak labels and $60(N+1)^2$ bits for moderate labels, whereas no polynomial bound holds for either strong label. Third, we settle fixed-grammar checked Word-RAM certification unconditionally as `False` for both strong labels (even when a distinct positive verifier is permitted per label): on three states and two fair signal bits with $x\log x + 2^n x$ scores (input length at most $C + 2n + 16$), every valid rational counterexample exceeds $2^n$ bits and every halting execution costs more than $2^n$ steps. This exponential lower bound isolates a precision-and-representation barrier specific to `xlogx` expressions paired with explicit binary-denominator garbling serialization, leaving bare Boolean decision and `xlogx`-free fragments as separate questions. Fourth, for any fixed positive verifier on the four weak and moderate labels, we factor checked certification into exact range agreement, polynomial selection, and verifier-independent refutation via an explicit 24-opcode bounded Word-RAM composition theorem, and analyze the distinct computational bottlenecks separating weak ($O(N \log^2 N)$ squares with `xlogx` real comparison) from moderate (exponential-in-cell-size binary stencil search). All theorems are verified in Lean 4.33.0 under `--trust=0` (19 modules, 3,409 declarations, 1,684 theorems, standard axioms only).

---

## 1. Introduction

In multi-agent decision problems, prediction markets, and forecast aggregation, whether separate signals reinforce or crowd out one another governs both equilibrium incentives and aggregation guarantees. Chen and Waggoner [CW16, CW17] organized these interactions into six properties for a fixed joint prior $P$ over states and base signals together with a convex expected-score function $G : \Delta(E) \to \mathbb{R}$: *weak*, *moderate*, and *strong* informational substitutes and complements. Weak properties require diminishing (substitutes) or increasing (complements) marginal value on the subset lattice of whole signals; moderate properties extend the inequality to all intermediate deterministic summaries $A \cap B \preceq A' \preceq A$ in the Blackwell order [Blackwell53]; strong properties extend it further to all randomized garblings $A'$, including kernels into arbitrary measurable report spaces.

Two structural and algorithmic obstacles make the definitions difficult to test directly. First, the moderate and strong definitions quantify globally over arbitrary Blackwell-bounded disclosures $A' \in [A \cap B, A]$, and existing characterizations in terms of expected Bregman divergences [CW17, FK19] rely on subgradient structure on the simplex while retaining the global disclosure quantifier. Second, under an executable certification model—where a single polynomial-time Word-RAM algorithm must emit either a checker-verified positive certificate or an explicit finite rational counterexample kernel—it was open whether finite rational witnesses are complete for arbitrary-output strong violations, how large counterexamples must be, and whether polynomial-time certification is possible for any or all of the six labels.

### Table 1: Six-Label Characterization, Witness-Size, and Certification Summary

| Property label | Local test (`cloudTest`) | Negative witness bound | Checked certification |
|---|---|---|---|
| Weak substitutes | Two-coordinate squares ($\le$) | $\le 30(N+1)$ bits | `ExactRange ∧ Selector ∧ Refuter` |
| Weak complements | Two-coordinate squares ($\ge$) | $\le 30(N+1)$ bits | `ExactRange ∧ Selector ∧ Refuter` |
| Moderate substitutes | Binary stencils $L(t) \ge 0$ | $\le 60(N+1)^2$ bits | `ExactRange ∧ Selector ∧ Refuter` |
| Moderate complements | Binary stencils $L(t) \le 0$ | $\le 60(N+1)^2$ bits | `ExactRange ∧ Selector ∧ Refuter` |
| Strong substitutes | Rational stencils $L(t) \ge 0$ | Super-polynomial ($> 2^n$) | Unconditionally `False` |
| Strong complements | Rational stencils $L(t) \le 0$ | Super-polynomial ($> 2^n$) | Unconditionally `False` |

*Existence of a polynomial-time positive verifier remains open for the four weak and moderate labels.*

### Summary of Contributions

Table 1 summarizes our results across all six labels, and Table 2 maps each mathematical theorem to its Lean 4.33.0 formalization. Concretely, we prove four main results:

1. **Local single-column pooling characterization (Theorem 1).** For every finite Bayesian information source and every convex simplex score $G$ (possibly discontinuous on $\partial\Delta(E)$, with arbitrary support and correlated signals), all six properties are characterized without global disclosure quantifiers or Bregman gradients. Weak properties reduce to two-coordinate squares on whole-signal values; moderate and strong properties reduce to nonnegativity (or nonpositivity) of a single-column pooling offset $L(t)$ evaluated via the 1-homogeneous perspective height $H(z) = |z|\,G(z/|z|)$ over stencils $t$ supported inside one $A \cap B$-cell, with binary weights $t_x \in \{0,1\}$ for moderate and rational weights $t_x \in [0,1] \cap \mathbb{Q}$ for strong.
2. **Rational witness completeness and size dichotomy (Theorems 2 and 4).** Explicit finite rational counterexamples (`weakViolation` or single-pool `RationalGarbling`) are sound and complete for all six labels, even though strong properties quantify over arbitrary measurable report spaces. Exactly four labels admit polynomially bounded negative witnesses: at most $30(N+1)$ bits for weak failures and at most $60(N+1)^2$ bits for moderate failures (including the outer output tag and all zero entries of the kernel), whereas both strong labels require super-polynomial witness length.
3. **Unconditional exponential obstruction for strong certification (Theorem 3).** Under the rational-expression Word-RAM certification contract (which includes `xlogx` score terms and explicit binary-denominator rational garbling serialization), checked polynomial certification is unconditionally `False` for both `strongSubstitutes` and `strongComplements` under every sound positive verifier—and remains impossible even when a distinct verifier is chosen per label (`noFamily`). On a 3-state, 2-bit independent fair prior with $K = 2^n$, inputs have bit-length at most $C + 2n + 16$, yet every valid rational counterexample across *all* report counts, ordered subset pairs, and admissible kernels exceeds $2^n$ bits and forces $> 2^n$ Word-RAM steps.
4. **Fixed-verifier factorization and Word-RAM composition (Theorem 5).** For any supplied positive verifier on the four weak and moderate labels, polynomial checked certification holds if and only if three independent conditions hold: exact range agreement (`ExactRange`), polynomial selection with an empty-fibre signal (`Selector`), and verifier-independent polynomial refutation (`Refuter`). Recomposition is proved directly on the 24-opcode bounded Word-RAM (`Link.link`), yielding an exact verifier-transfer theorem (`Audit.change_verifier`).

### Scope Boundaries Stated Up Front

We record four strict scope boundaries preserved throughout the paper and formalization:
- **(i) Direct transports:** The posterior-geometry and special-case contracts (`posteriorCharacterization` and `specialCaseCharacterization`) are proved by direct transport of `structuralCharacterization` rather than by deriving an independent Bregman geometry or closed-form simplifications for binary, independent, logarithmic, or quadratic subclasses.
- **(ii) Precision-and-representation scope:** The strong exponential obstruction (`Needle.strong_impossible`, `Audit.no_strong_refuter`) is a precision-and-representation barrier driven jointly by `ScoreExpression.xlogx` and explicit binary-denominator serialization of `RationalGarbling`, not a hardness proof for bare Boolean decision without witnesses, succinct floating-point/symbolic witness encodings, or `xlogx`-free scores.
- **(iii) Open verifier existence:** Existence of a successful polynomial positive verifier remains open for all four weak and moderate labels, which face distinct computational bottlenecks analyzed in Section 6.
- **(iv) Auxiliary mistake bound:** The auxiliary enumeration-learner mistake-bound equivalences (`Audit.bounded_iff`, `Audit.unbounded_iff`) are infinitary reformulations that do not enter `certificationTest` or any of the four target theorems.

### Table 2: Machine-Checked Theorem Map (`Problem.lean`)

| Paper result | Lean identifier (`Problem.lean`) | Exact scope |
|---|---|---|
| Theorem 1 | `structuralCharacterization`, `LocalTest.cloud_iff` | Exact local test for all 6 labels on all finite sources and convex scores |
| Proposition 1 | `posteriorCharacterization`, `specialCaseCharacterization` | Direct transports of `LocalTest.structural` via `LocalTest.full_ray` |
| Theorem 2 | `LocalTest.rational_negative_iff`, `LocalTest.normal_negative` | Soundness and completeness of explicit rational counterexamples (all 6 labels) |
| Theorem 3 | `Needle.strong_impossible`, `Audit.no_strong_refuter`, `noFamily` | Exponential lower bound $> 2^n$ bits/steps for both strong labels |
| Theorem 4 | `Size.short`, `Size.dichotomy` | $30(N+1)$ weak, $60(N+1)^2$ moderate, super-polynomial strong |
| Theorem 5 | `algorithmicCertification`, `Audit.split_iff`, `Link.link` | Factorization into range, selection, refutation via 24-opcode Word-RAM linking |
| Corollary 1 | `Audit.change_verifier` | Exact transfer of polynomial certification between checkers |
| Remark (Sec. 5) | `Audit.bounded_iff`, `Audit.unbounded_iff` | Auxiliary infinitary enumeration-learner mistake-bound equivalence |

---

## 2. Formal Setting and Definitions

We work in the exact finite-source and Word-RAM certification framework formalized in EconCSLib [EconCSLib26] (matching [CW16, CW17]).

### 2.1 Finite Bayesian Information Sources and Disclosure Hierarchies

Let $E$ be a finite nonempty set of states, $I$ a finite set of signal indices, and $(X_i)_{i \in I}$ finite nonempty signal alphabets. Write $\Omega = \prod_{i \in I} X_i$ for the set of full signal profiles. A *finite Bayesian information source* consists of a joint probability distribution $P \in \Delta(E \times \Omega)$ and a finite convex function $G : \Delta(E) \to \mathbb{R}$ (the expected optimal score of a proper scoring rule or decision problem [GR07]). No smoothness, strict convexity, full support, or conditional independence is assumed; in particular, $G$ may be discontinuous on the boundary $\partial\Delta(E)$ of the simplex.

For any profile $a \in \Omega$, write $P_a \in \mathbb{R}_{\ge 0}^E$ for its unnormalized state vector $P_a(e) = P(e, a)$, and write $p(a) = \sum_{e \in E} P_a(e)$ for the marginal probability of profile $a$. Fix a canonical dummy element in each $X_i$. For a subset $S \subseteq I$, let $a_S \in \Omega$ denote the masked profile agreeing with $a$ on $S$ and taking the dummy values outside $S$ (`maskedSignalProfile S a`). The *whole-signal value* of $S \subseteq I$ is

$$V(S) = \sum_{a \in \Omega} p(a)\, G\bigl(P(\cdot \mid a_S)\bigr),$$

where zero-probability observations contribute $0$.

To unify finite and arbitrary measurable disclosures, define:
- A *finite signal disclosure* (`SignalDisclosure`) has a finite output type $Y$ and a Markov kernel $\kappa : \Omega \to \Delta(Y)$. It is *deterministic on the support* (`IsDeterministicOn`) if $\kappa(a)$ is a point mass whenever $p(a) > 0$.
- A *general signal disclosure* (`GeneralSignalDisclosure`) has an arbitrary measurable space $(Y, \mathcal{F})$ and probability measures $\kappa(a)$ on $(Y, \mathcal{F})$ for each $a \in \Omega$. Its state-output measure is $\mu_e = \sum_{a \in \Omega} P_a(e)\,\kappa(a)$, its marginal output law is $\mu = \sum_{e \in E} \mu_e$, its posterior at $y \in Y$ is the Radon–Nikodym derivative $q(y)(e) = \frac{d\mu_e}{d\mu}(y)$, and its value is the Bochner integral $V(\kappa) = \int_Y G(q(y))\,d\mu(y)$ (and similarly $V(B, \kappa)$ jointly with whole signals $B \subseteq I$).
- Support-relative Blackwell dominance $\kappa_1 \preceq_P \kappa_2$ (`IsBlackwellBelowOn` / `IsGeneralBlackwellBelowOn`) requires a Markov kernel $\gamma$ from the output space of $\kappa_2$ to that of $\kappa_1$ such that $\kappa_1(a) = \gamma \circ \kappa_2(a)$ for every profile $a \in \Omega$ with $p(a) > 0$.

**Definition 1 (Six informational properties [CW16, CW17]).** Let $(P, G)$ be a finite Bayesian information source, and denote by $\kappa_S$ the whole-signal disclosure of $S \subseteq I$.
1. **Weak substitutes (complements):** $V : 2^I \to \mathbb{R}$ is lattice submodular (supermodular): for all $S, T, U \subseteq I$ with $T \cap U \subseteq S \subseteq T$,
   $$V(U \cup T) - V(T) \le V(U \cup S) - V(S) \qquad\text{(reversed for complements).}$$
2. **Moderate substitutes (complements):** For all $A, B \subseteq I$ and every finite disclosure $\kappa$ that is deterministic on the support and satisfies $\kappa_{A \cap B} \preceq_P \kappa \preceq_P \kappa_A$,
   $$V(A \cup B) - V(A) \le V(B, \kappa) - V(\kappa) \qquad\text{(reversed for complements).}$$
3. **Strong substitutes (complements):** The same inequality holds for all $A, B \subseteq I$ and every arbitrary measurable-space disclosure $\kappa$ (`GeneralSignalDisclosure`) satisfying $\kappa_{A \cap B} \preceq_P \kappa \preceq_P \kappa_A$.

Following [CW17] (Definitions 2.2.2–2.2.3 and Footnote 4), $A$ and $B$ range over whole-signal subsets while only the intermediate disclosure $\kappa$ is generalized. Strong implies moderate, which implies weak, for both substitutes and complements.

### 2.2 Rational-Expression Inputs and Checked Word-RAM Certification

To study algorithmic certification without real-number oracles, inputs are restricted to rational priors $P \in \Delta_{\mathbb{Q}}(E \times \Omega)$ paired with convex score syntax trees $G$ from the fixed grammar `ScoreExpression`:

$$\texttt{constant}(q) \;\mid\; \texttt{coordinate}(e) \;\mid\; \texttt{add}(G_1, G_2) \;\mid\; \texttt{multiply}(G_1, G_2) \;\mid\; \texttt{maximum}(G_1, G_2) \;\mid\; \texttt{xlogx}(e),$$

where `xlogx(e)` evaluates to $p_e \log p_e$ (with $0\log 0 = 0$) and convexity of $G$ on $\Delta(E)$ is an input promise (`RationalInformationInput`). An input $I$ for property $p$ is serialized as a prefix-coded bitstring $I.\mathrm{code}(p) \in \{0,1\}^*$ (`tableCode`) listing the property tag, dimensions, the full explicit rational prior table over $E \times \Omega$, and the prefix syntax tree of $G$.

Negative witnesses (`CertificationOutput`) carry concrete data:
- for weak labels: three subset bitmasks $(S, T, U)$ (`weakViolation`) satisfying $T \cap U \subseteq S \subseteq T$ with strict marginal violation;
- for moderate and strong labels: subset masks $(A, B)$ together with an explicit rational Markov kernel $g : \Omega \to \Delta_{\mathbb{Q}}(\{0,\dots,r-1\})$ (`RationalGarbling`) serialized entry by entry with explicit binary numerators and denominators (`disclosureViolation`), deterministic on the support in the moderate case, satisfying $\kappa_{A\cap B} \preceq_P g \preceq_P \kappa_A$ with strict marginal violation.

A *positive verifier* $v$ (`PositiveInformationVerifier`) is a fixed polynomial-time Word-RAM checker taking $(x, y) \in \{0,1\}^* \times \{0,1\}^*$. It is *sound* for property $p$ if $v$ accepts $(I.\mathrm{code}(p), y)$ only when $I$ satisfies $p$, and *complete* if every positive $I$ has some accepted bitstring $y$. The *checked rational-expression certification question* (`CheckedRationalExpressionCertificationQuestion v p`) asks whether $v$ is sound and complete for $p$ and there exists a single polynomial-time Word-RAM program (whose actual step count includes emitting all output words) that, on every valid input $x = I.\mathrm{code}(p)$, outputs either `true :: y` with $v$ accepting $(x, y)$ or `false :: c.code` for a valid negative witness $c$—valid simultaneously under every `RationalInformationInput` encoding to $x$.

---

## 3. Local Single-Column Pooling Characterization

For any nonnegative state vector $z \in \mathbb{R}_{\ge 0}^E$, define its *1-homogeneous perspective height*

$$H(z) = \begin{cases} |z|\, G(z / |z|) & \text{if } |z| := \sum_{e \in E} z(e) > 0, \\ 0 & \text{if } |z| = 0. \end{cases}$$

Clearly $H(\lambda z) = \lambda H(z)$ for all $\lambda \ge 0$, and for every subset $A \subseteq I$,

$$R(A) := \sum_{x \in \Omega} H\!\left(\sum_{\substack{a \in \Omega \\ a_A = x}} P_a\right) = V(A)$$

(`LocalTest.roof_eq`). For fixed subsets $A, B \subseteq I$ and any nonnegative weight vector $t : \Omega \to \mathbb{R}_{\ge 0}$ indexed by $A$-labels, define the bundled ray $\mathrm{bundle}(A, t) = \sum_{a \in \Omega} t_{a_A} P_a$, its $B$-cuts $\mathrm{cut}(A, B, t, y) = \sum_{a \in \Omega : a_B = y} t_{a_A} P_a$, the *weighted spread*

$$D_{A,B}(t) = \sum_{y \in \Omega} H\bigl(\mathrm{cut}(A, B, t, y)\bigr) - H\bigl(\mathrm{bundle}(A, t)\bigr),$$

and the *vertical offset from the linear plane through vertex spreads*

$$L_{A,B}(t) = D_{A,B}(t) - \sum_{x \in \Omega} t_x \, D_{A,B}(\mathbf{1}_x),$$

where $\mathbf{1}_x$ is the indicator vector of label $x$. In the language of Frankel and Kamenica [FK19], $D_{A,B}(t)$ is the unnormalized expected information generated by observing $B$ on the sub-population weighted by $t$, evaluated directly via $H$ without assuming differentiability or finite subgradients on $\partial\Delta(E)$.

**Definition 2 (Single-cell stencils and local tests).** Fix $A, B \subseteq I$. A *rational stencil* $r : \Omega \to \mathbb{Q}$ is admissible (`Stencil binary A B r`) if:
1. $0 \le r_x \le 1$ for all $x \in \Omega$;
2. all positively weighted labels lie in a single overlap cell: there exists $c \in \Omega$ such that $r_x > 0 \implies x_{A \cap B} = c$; and
3. if `binary = True`, then $r_x \in \{0, 1\}$ for all $x \in \Omega$.

Define `cloudTest` on $(P, G)$ for each of the six labels by:
- **Weak substitutes (complements):** For every $S \subseteq I$ and distinct $i, j \notin S$,
  $$R(S \cup \{i, j\}) - R(S \cup \{j\}) \le R(S \cup \{i\}) - R(S) \qquad\text{(reversed for complements).}$$
- **Moderate substitutes (complements):** For all $A, B \subseteq I$ and every binary stencil $r \in \{0,1\}^\Omega$ in one $A \cap B$-cell, $L_{A,B}(r) \ge 0$ (reversed: $L_{A,B}(r) \le 0$ for complements).
- **Strong substitutes (complements):** For all $A, B \subseteq I$ and every rational stencil $r \in ([0,1] \cap \mathbb{Q})^\Omega$ in one $A \cap B$-cell, $L_{A,B}(r) \ge 0$ (reversed: $L_{A,B}(r) \le 0$ for complements).

**Theorem 1 (Local single-column pooling characterization; `structuralCharacterization`).** *For every finite Bayesian information source $(P, G)$ and every $p \in \{\text{weak}, \text{moderate}, \text{strong}\} \times \{\text{substitutes}, \text{complements}\}$, $(P, G)$ satisfies property $p$ if and only if $(P, G)$ passes `cloudTest p`.*

*Proof structure.* The proof proceeds in four modular stages (formalized in `LocalTest` of `Problem.lean`).

- **Stage 1: Two-coordinate squares for weak labels (`Weak.squares_iff`).** Let $f : 2^I \to \mathbb{R}$ satisfy $f(S \cup \{i,j\}) - f(S \cup \{j\}) \le f(S \cup \{i\}) - f(S)$ for all $S$ and distinct $i, j \notin S$. Inducting on $|U|$ for $S \subseteq T$ and $i \notin T$ telescopes single-coordinate increments to give $f(T \cup \{i\}) - f(T) \le f(S \cup \{i\}) - f(S)$. A second induction on $|U|$ for arbitrary $S, T, U$ with $T \cap U \subseteq S \subseteq T$ adds each coordinate $i \in U$ one at a time: if $i \in T$, then $i \in T \cap U \subseteq S$ so both sides are unchanged; if $i \notin T$, then $i \notin S$ and the single-coordinate bound applies at $S' = S \cup U'$ and $T' = T \cup U'$. Negating $f$ gives the supermodular case.
- **Stage 2: Reduction of arbitrary measurable strong disclosures to finite report spaces.** Upstream theorems `FiniteWitness.isStrongSubstitutes_iff_finite` and `isStrongComplements_iff_finite` (in `Supporting.lean`) reduce arbitrary measurable-space kernels (`GeneralSignalDisclosure`) to finite-output Markov kernels (`SignalDisclosure`) without changing the marginal-value inequality.
- **Stage 3: Single-column pooling decomposition (`LocalTest.blocks_iff_finite`).** Suppose $\kappa : \Omega \to \Delta(Y)$ is any finite disclosure with $\kappa_{A\cap B} \preceq_P \kappa \preceq_P \kappa_A$. Because $\kappa \preceq_P \kappa_A$, on the support of $P$ the kernel factors through $a_A$, yielding a row-stochastic matrix $K_{x, z} \in [0, 1]$ with $\sum_{z \in Y} K_{x,z} = 1$. Because $\kappa_{A\cap B} \preceq_P \kappa$, each output column $z \in Y$ can assign positive weight only to $A$-labels $x$ lying in a single $A \cap B$-cell (`fits_of_rows`). Writing $t^{(z)}_x = K_{x, z}$, the value difference of $\kappa$ splits additively across columns:
  $$\bigl(V(B, \kappa) - V(\kappa)\bigr) - \bigl(V(A \cup B) - V(A)\bigr) = \sum_{z \in Y} L_{A,B}\bigl(t^{(z)}\bigr)$$
  (`LocalTest.sum_offset`), because $\sum_{z \in Y} t^{(z)}_x = 1$ for every supported $A$-label $x$ and $\sum_x D_{A,B}(\mathbf{1}_x) = V(A \cup B) - V(A)$. Thus if every admissible single-column stencil satisfies $L_{A,B}(t) \ge 0$ (or $\le 0$), the sum has the same sign.

  Conversely, given any single-cell stencil $t : \Omega \to [0,1]$, construct the *single-pool disclosure* `pool` on report space $\mathrm{Option}(\Omega) = \{\mathrm{none}\} \sqcup \{\mathrm{some}(x) : x \in \Omega\}$: upon seeing $a_A = x$, emit the pooled report $\mathrm{none}$ with probability $t_x$ and the residual label $\mathrm{some}(x)$ with probability $1 - t_x$. This disclosure factors through $a_A$ and reveals $a_{A \cap B}$ (since every $x$ with $t_x > 0$ shares one $A \cap B$-value, and every residual $\mathrm{some}(x)$ determines $x$ and hence $x_{A\cap B}$); when $t \in \{0,1\}^\Omega$, `pool` is deterministic. By 1-homogeneity of $H$, every residual report $\mathrm{some}(x)$ scales the vertex spread $D_{A,B}(\mathbf{1}_x)$ by $1 - t_x$, contributing zero vertical offset:
  $$L_{A,B}\bigl((1 - t_x)\,\mathbf{1}_x\bigr) = (1 - t_x)\,D_{A,B}(\mathbf{1}_x) - (1 - t_x)\,D_{A,B}(\mathbf{1}_x) = 0.$$
  Hence the total marginal-value gap of `pool` equals $L_{A,B}(t)$ identically (`LocalTest.pool_gap`).
- **Stage 4: Support-face rational density (`LocalTest.rational_violation`, `stencil_violation`).** A real stencil $t$ with a strict violation $\sigma L_{A,B}(t) < 0$ ($\sigma \in \{+1, -1\}$) may produce posteriors on the boundary of $\Delta(E)$ where $G$ is discontinuous. For each $x \in \Omega$, approximate $t_x$ from below by a rational sequence $q_{x,n} \in [0,1] \cap \mathbb{Q}$ with *identical zero pattern* ($q_{x,n} = 0 \iff t_x = 0$, and $q_{x,n} = 1$ when $t_x = 1$). Because all prior entries $P_a(e)$ are nonnegative, nonnegative sums preserve this exact zero pattern (`Stable.total`), so every nonzero bundle and $B$-cut along the sequence remains strictly inside the relative interior of the same support face $F_S = \{p \in \Delta(E) : \mathrm{supp}(p) = S\}$ as the limit. Upstream continuity of convex functions on relative interiors of support faces (`convexScore_continuousOn_supportFace`) therefore implies $H(\mathrm{cut}(q_{\cdot, n})) \to H(\mathrm{cut}(t))$ and $H(\mathrm{bundle}(q_{\cdot, n})) \to H(\mathrm{bundle}(t))$, hence $L_{A,B}(q_{\cdot, n}) \to L_{A,B}(t)$. For large $n$, $\sigma L_{A,B}(q_{\cdot, n}) < 0$. Finally, zeroing out unused $A$-labels leaves $L_{A,B}$ invariant (`offset_congr`) and yields a prior-independent rational stencil satisfying `Stencil`.

*Remark (Non-circularity).* The predicate `LocalTest.cloudTest` is built purely from coordinate projections, nonnegative sums, and simplex evaluations of $G$. It never invokes `HasInformationalProperty`, Blackwell comparisons, disclosure values, or report-law oracles.

**Proposition 1 (Direct transports to posterior-geometry and special-case contracts).** *The upstream contracts `posteriorCharacterization` and `specialCaseCharacterization` hold for all six labels via direct transport of Theorem 1:*
1. *On any `PosteriorGeometry`, the identity $\mathrm{wholeMass}(\mathrm{univ}, a) \cdot \mathrm{wholePosterior}(\mathrm{univ}, a, e) = P_a(e)$ holds for every profile $a \in \Omega$ (including null profiles, `LocalTest.full_ray`), recovering the raw joint prior rays and delegating directly to `cloudTest`. All subset-posterior and disclosure-posterior fields of `PosteriorGeometry` remain unused.*
2. *Because upstream defines `SpecialCaseClassificationQuestion` to coincide with `StructuralCharacterizationQuestion` on `scope`, `LocalTest.structural` solves every scope uniformly without deriving subclass-specific closed-form simplifications.*

---

## 4. Rational Witness Completeness and the Size Dichotomy

Numbering the report space $\mathrm{Option}(\Omega)$ by $\mathrm{Fin}(|\Omega| + 1)$ turns the single-pool disclosure of any violating rational stencil into a `RationalGarbling` (`LocalTest.encodePool`) in the exact upstream output grammar.

**Theorem 2 (Completeness of explicit rational counterexamples; `LocalTest.rational_negative_iff`).** *For every `RationalInformationInput` $I$ and every property $p$ among the six labels, there exists a valid negative `CertificationOutput` $c \neq \mathrm{accept}$ for $(I, p)$ if and only if $I$ does not satisfy $p$. For moderate labels, $c$ may be chosen with $|\Omega|+1$ reports and every kernel entry in $\{0, 1\}$, including rows outside the support of $P$ (`LocalTest.normal_negative`).*

### 4.1 Polynomial Upper Bounds for Weak and Moderate Labels

Let $N = |I.\mathrm{code}(p)|$ be the input bit-length and $M = |\Omega| = \prod_{i \in I} |X_i|$ the number of full signal profiles. Because the explicit prior table lists every profile paired with at least one state $e \in E$ (using nonempty $E$), the input already pays for the signal count $|I| \le N$, the profile count $M \le N$, and the total payload of all profile headers $\sum_{a \in \Omega} \mathrm{payload}(a) \le N$ (`Size.paid`). Prefix framing adds at most $3\,\mathrm{payload}(\cdot) + 5$ bits (`Size.table`).
- **Weak violations (`Size.weak`).** A `weakViolation` stores one integer tag and three subset bitmasks of length $|I| \le N$, costing at most $30(N+1)$ bits including the outer `false` tag.
- **Moderate violations (`Size.moderate`).** A canonical `disclosureViolation` from `normal_negative` has $r = M + 1 \le N + 1$ reports and every rational kernel entry is $0$ or $1$, each costing at most $13$ bits in the rational atom codec. Across $M \le N$ rows, the total serialized length including headers, masks, report count, framing, and outer `false` tag is at most $60(N+1)^2$ bits.

### 4.2 The Exponential Needle Obstruction for Both Strong Labels

We now construct an explicit family of 3-state, 2-signal instances showing that both strong labels defeat every polynomial witness-size bound and every polynomial-time Word-RAM certification algorithm.

**Definition 3 (The needle family `Needle.input`).** Let $E = \{0, 1, 2\}$, $I = \{0, 1\}$, and $X_0 = X_1 = \{0, 1\}$, so $\Omega = \{0, 1\}^2$. Define the rational joint prior $P$ giving every bit profile $(i, j) \in \{0, 1\}^2$ marginal probability $1/4$, with conditional state law placing mass $1/2$ on state $0$ if $i = 0$ (else state $2$) and mass $1/2$ on state $1$ if $j = 0$ (else state $2$):

$$P\bigl(e, (i, j)\bigr) = \tfrac{1}{8}\,\mathbf{1}[e = (0 \text{ if } i=0 \text{ else } 2)] + \tfrac{1}{8}\,\mathbf{1}[e = (1 \text{ if } j=0 \text{ else } 2)].$$

For integer $K \ge 2$ and posterior coordinates $x = p_0$, $y = p_1$, put $f_K(x) = x \log x + K x$ (with $0\log 0 = 0$) and define two convex `ScoreExpression`s:

$$G^{\mathrm{sub}}_K(p) = \max\bigl(f_K(x) + |4y - 1|,\; 0\bigr), \qquad G^{\mathrm{cmp}}_K(p) = \max\bigl(f_K(x),\; 4y - 2\bigr).$$

Both $G^{\mathrm{sub}}_K$ and $G^{\mathrm{cmp}}_K$ are convex on $\Delta(E)$ because $x \mapsto x\log x$ is convex on $[0,\infty)$ and convexity is preserved under addition, affine terms, and pointwise maxima (`Needle.convex`).

**Lemma 1 (Exact column evaluation of the needle family).** *Fix $K \ge 2$ and either branch $s \in \{\mathrm{sub}, \mathrm{cmp}\}$.*
1. *For every nested pair ($A \subseteq B$ or $B \subseteq A$), $L_{A,B}(t) = 0$ identically.*
2. *For $(A, B) = (\{1\}, \{0\})$ and any nonnegative stencil $t$, $L_{\{1\},\{0\}}(t) = 0$ (`Needle.backward_zero`).*
3. *For $(A, B) = (\{0\}, \{1\})$ and any nonnegative stencil $t$ with weights $a = t_{(0,\cdot)}$ and $b = t_{(1,\cdot)}$, putting $x = \frac{a}{2(a+b)}$ (or $0$ if $a+b=0$),*
   $$L_{\{0\},\{1\}}(t) = \frac{a+b}{4} \cdot c_s \cdot \bigl(\max(f_K(x), 0) - f_K(x)\bigr), \qquad c_{\mathrm{sub}} = -2,\quad c_{\mathrm{cmp}} = +1$$
   *(`Needle.forward_gap`).*

*Proof sketch.* At $(A,B) = (\{0\},\{1\})$, conditioning on $i \in \{0,1\}$ fixes $p_0 \in \{1/2, 0\}$ while $j \in \{0,1\}$ yields $p_1 \in \{1/2, 0\}$ and $y = 1/4$ on the bundle. Because $K \ge 2$, $f_K(0) = 0$, $f_K(1/4) = \frac{K - \log 4}{4} > 0$, and $f_K(1/2) = \frac{K - \log 2}{2} > 0$. On the reversed order $(A, B) = (\{1\}, \{0\})$, every cut and bundle has $x \in \{0, 1/4, 1/2\}$ and $y \le 1/2$, so $f_K(x) \ge 0$ everywhere, the outer $\max$ selects the linear-in-$y$ / $f_K(x)$ branch, and the $B$-spread is strictly linear in $(t_{(\cdot,0)}, t_{(\cdot,1)})$, making $L_{\{1\},\{0\}}(t) = 0$. On $(A, B) = (\{0\}, \{1\})$, the two $B$-cuts have $y = 1/2$ and $y = 0$ (both with $x = \frac{a}{2(a+b)}$), while the bundle has $y = 1/4$ and the same $x$. For $G^{\mathrm{sub}}_K$, $|4y-1|$ equals $1$ on both cuts (so $f_K(x)+1 \ge 0$ since $f_K(x) \ge -e^{-K-1} > -1$) and $0$ on the bundle, yielding a defect $-2(\max(f_K(x),0) - f_K(x))$ relative to the vertex plane where $f_K(0), f_K(1/2) \ge 0$. For $G^{\mathrm{cmp}}_K$, $4y-2$ equals $0$ on the $y=1/2$ cut, $-2$ on the $y=0$ cut, and $-1$ on the bundle, yielding a defect $+(\max(f_K(x),0) - f_K(x))$.

**Theorem 3 (Exponential obstruction for strong certification; `Needle.strong_impossible`, `noFamily`).** *Let $K \ge 2$ and $s \in \{\mathrm{sub}, \mathrm{cmp}\}$.*
1. ***Strict violation (`Needle.fails`).*** *The source $(P, G^s_K)$ fails strong substitutes (for $s = \mathrm{sub}$) and fails strong complements (for $s = \mathrm{cmp}$).*
2. ***Universal witness lower bound (`Needle.long_negative`).*** *Every valid negative `CertificationOutput` $c$ for $(P, G^s_K)$—over every report count $r$, every ordered subset pair $(A, B)$, and every admissible rational kernel $g$—satisfies $|c.\mathrm{code}| > K$.*
3. ***Unconditional certification impossibility (`Needle.strong_impossible`, `Audit.no_strong_refuter`, `noFamily`).*** *Setting $K = 2^n$ yields input bit-lengths $|I_n.\mathrm{code}| \le C_s + 2n + 16$ (`Needle.input_length`), whereas every valid checked output has length $> 2^n$ and every halting Word-RAM execution pays at least $1$ unit per emitted word (`Needle.output_length`). Consequently, neither strong label admits a polynomial refuter or a polynomial checked certification solver under any positive verifier $v$, and no family of six per-label verifiers can certify all six labels.*

*Proof.* For (1), choose $x = e^{-K-2} \in (0, 1/2)$ so $f_K(x) = -2 e^{-K-2} < 0$, and set $t_{(0,\cdot)} = 2x$, $t_{(1,\cdot)} = 1 - 2x$ in Lemma 1(3). Then $L_{\{0\},\{1\}}(t) = \frac{1}{4} c_s (-f_K(x))$ has strictly negative sign for substitutes ($c_{\mathrm{sub}} = -2$) and strictly positive sign for complements ($c_{\mathrm{cmp}} = +1$), violating Theorem 1.

For (2), let $c = \mathrm{disclosureViolation}(A, B, g)$ be any admissible rational counterexample with $|c.\mathrm{code}| \le K$. Because the serializer writes every cell entry $q = g(a)(z)$ explicitly with a binary denominator code and cell framing (`Needle.cell_length`), every entry satisfies $|\mathrm{ratCode}(q)| + 2 \le K$, so its denominator obeys $\mathrm{den}(q) < 2^{K-2}$. Hence every entry is either $q = 0$ or $q \ge 1/\mathrm{den}(q) \ge 4 \cdot 2^{-K}$ (`Needle.weight_size`). For each column $z$ of $g$, let $a = g(0,0)(z)$ and $b = g(1,0)(z)$ (which are in $[0,1]$). Either $a = 0$ (so $x = 0$ and $f_K(0) = 0$), or $a \ge 4 \cdot 2^{-K}$ while $a + b \le 2$, giving

$$x = \frac{a}{2(a+b)} \ge \frac{4 \cdot 2^{-K}}{4} = 2^{-K}.$$

Because $K \log 2 < K$, we have $\log(2^{-K}) = -K\log 2 \ge -K$, and since $x \mapsto \log x$ is increasing, $f_K(x) = x(\log x + K) \ge 0$ (`Needle.safe`). By Lemma 1, every column $z$ has $L_{A,B}(t^{(z)}) = 0$ across all $16$ ordered pairs $(A, B)$ (`Needle.column_flat`). Summing over $z$ gives zero marginal-value difference (`Needle.short_neutral`), contradicting strict violation.

For (3), in the prefix code for $I_n = \texttt{Needle.input}\;s\;2^n$, the rational constant $2^n$ occurs once, adding at most $2n + 16$ bits relative to $K = 0$. For any fixed Word-RAM width factor, the charged bit capacity $1 + \mathrm{bitSize}(I_n)$ grows as $O(n^2)$ (`Needle.input_bits`), so any fixed polynomial clock $k \cdot (1 + \mathrm{bitSize})^d = O(n^{2d})$ is strictly smaller than $2^n$ for sufficiently large $n$ (`Needle.too_small`). Soundness of $v$ forbids accepting $I_n$ by (1), so any valid output must emit a negative witness of length $> 2^n$ by (2); since each halting emission costs at least one step per output word (`Needle.output_length`), no polynomial-time Word-RAM can succeed.

Combining `Size.short` with Theorem 3(2) immediately establishes the exact six-label witness-size dichotomy (`Size.dichotomy`).

**Theorem 4 (Six-label witness-size dichotomy; `Size.dichotomy`).** *Polynomially bounded negative witnesses exist in the exact upstream counterexample format (`Size.PolynomialNegatives`) if and only if $p \notin \{\mathrm{strongSubstitutes}, \mathrm{strongComplements}\}$. On the four polynomial labels, witnesses fit in $30(N+1)$ bits (weak) and $60(N+1)^2$ bits (moderate).*

---

## 5. Fixed-Verifier Certification Factorization and Word-RAM Composition

Theorem 3 settles both strong labels unconditionally. For the remaining four labels (weak and moderate substitutes and complements), `algorithmicCertification` characterizes when a fixed positive verifier $v$ admits a polynomial-time certifying solver.

### 5.1 Clocked Tickets and Three Independent Conditions

In the Word-RAM model, every instruction costs at least $1$ step (`Audit.step_pos`), so any halting run with actual cost at most $B$ is reproduced identically when re-executed with fuel $B$ (`Audit.execute_again`). Moreover, any eventual real polynomial bound on inputs above a threshold can be upgraded to a pointwise integer polynomial bound $k (1 + \mathrm{bitSize}(x))^d$ because inputs below any threshold form a finite set (`Audit.integer_bound`). Collecting a machine width factor, finite instruction list, and integer clock $(k, d)$ into a `Ticket`, polynomial solvability is equivalent to the existence of a valid `Ticket` (`Audit.ticket_iff`).

Fix a positive verifier $v$ and property $p$. Write $\mathrm{Language}(v, x) \iff \exists y,\; v.\mathrm{Accepts}(x, y)$, and write $\mathrm{geometry}(I, p)$ for `LocalTest.cloudTest p (rays I) (onSimplex I)`. Define three decoupled conditions:
1. **Exact range (`Audit.ExactRange v p`):** For every `RationalInformationInput` $I$, $\mathrm{Language}(v, I.\mathrm{code}(p))$ holds if and only if $\mathrm{geometry}(I, p)$ holds. By Theorem 1, this is equivalent to soundness and completeness of $v$ (`Audit.range_iff`).
2. **Polynomial selection (`Audit.Selector v p`):** There exists a `Ticket` $u$ that, on every valid input $x$, outputs `true :: y` with $v$ accepting $(x, y)$ whenever $\mathrm{Language}(v, x)$ holds, and outputs `false :: z` (with no obligations on $z$) whenever $\neg\mathrm{Language}(v, x)$. Note that `Selector` treats $v$ purely as a bitstring relation and mentions neither scores nor counterexamples.
3. **Verifier-independent refutation (`Audit.Refuter p`):** There exists a `Ticket` $w$ that, on every geometrically negative input $I$, outputs `false :: y` encoding a valid counterexample for $(I, p)$ (`Audit.Red`), with no obligation on positive inputs.

### 5.2 Direct Composition on the 24-Opcode Bounded Word-RAM

Proving sufficiency of `ExactRange ∧ Selector ∧ Refuter` requires running two independently chosen guest machines $u$ (selector, width factor $a$, clock $T_1$) and $w$ (refuter, width factor $b$, clock $T_2$) sequentially inside a single Word-RAM program, branching on the leading output bit of $u$. Because $u$ and $w$ can have different word widths and overlapping register/memory usage, naive concatenation alters machine semantics.

We construct an explicit host compiler `Link.combine` (`Link.link` in `Problem.lean`) of width factor $a + b + 1$:
- **Boot and isolation:** At startup, the host computes both guest moduli $2^{w_1}, 2^{w_2}$, copies the input of length $N$ into two disjoint memory intervals, and allocates disjoint register banks for $u$ and $w$.
- **Exact 24-opcode simulation:** Every instruction of each guest is translated with relocated jump targets and explicit modular reduction back to the guest word width, verified opcode by opcode across all $24$ instructions of `WordRAM.Instruction`—including modular subtraction, bitwise complement (`bitNot`), division/modulo fault checks, and width-sensitive shifts (`shiftLeft`, `shiftRight`).
- **First-bit routing:** At each guest halt instruction of $u$, the host inspects the first emitted word. If it is nonzero ($1$), the host halts and emits $u$'s output directly; if it is $0$, the host jumps to $w$ operating on the untouched second copy of the input.
- **Explicit cost bound:** On an input of length $N$, the combined host executes in charged cost at most $4(T_1 + T_2) + 9N + 25$ (`Link.clock`), yielding a polynomial `Ticket` of multiplier $4(k_1 + k_2) + 34$ and degree $d_1 + d_2 + 1$.

Because determinism of `Ticket` execution guarantees a unique output bitstring $y$ on every input code $x$, even if two distinct `RationalInformationInput` objects $I, J$ serialize to the same bitstring $x$, `Refuter` returns a single refutation valid for both.

**Theorem 5 (Fixed-verifier certification factorization; `algorithmicCertification`, `Audit.split_iff`).** *For every positive verifier $v$ and every property $p$:*
- *If $p \in \{\mathrm{strongSubstitutes}, \mathrm{strongComplements}\}$, `CheckedRationalExpressionCertificationQuestion v p` is `False`.*
- *If $p \in \{\mathrm{weakSubstitutes}, \mathrm{weakComplements}, \mathrm{moderateSubstitutes}, \mathrm{moderateComplements}\}$, then*
  $$\texttt{CheckedRationalExpressionCertificationQuestion}\;v\;p \;\Longleftrightarrow\; \mathrm{ExactRange}(v, p) \wedge \mathrm{Selector}(v, p) \wedge \mathrm{Refuter}(p).$$

**Corollary 1 (Verifier transfer; `Audit.change_verifier`).** *If a verifier $u$ satisfies `CheckedRationalExpressionCertificationQuestion u p`, then another verifier $v$ satisfies `CheckedRationalExpressionCertificationQuestion v p` if and only if $v$ and $u$ accept the same projected language on valid inputs and $v$ admits polynomial selection (`Selector v p`).*

*Remark (Auxiliary enumeration-learner mistake-bound equivalence).* The formalization also establishes two auxiliary theorems, `Audit.bounded_iff` and `Audit.unbounded_iff`, which do not enter `certificationTest` or any of the four target contracts. Over a fixed surjective indexing of all `Ticket`s, an enumeration learner starts at index $0$ and increments $k \mapsto k+1$ whenever an adversary supplies a legal counterexample trial (`Audit.Trial`, `Audit.Legal`) exposing a fault, overrun, checker rejection, invalid counterexample, or rival witness. A uniform finite bound on mistakes across legal finite streams is equivalent to `CheckedRationalExpressionCertificationQuestion v p` (the maximum reachable index yields an unchallengeable ticket, while any certified solver's index bounds all streams); dually, failure yields arbitrarily long streams forcing a mistake at every step. This equivalence is strictly infinitary and does not reduce verifier synthesis or real inequalities to executable tests.

---

## 6. Computational Bottlenecks for the Four Open Labels

Theorem 4 places all four weak and moderate labels on the polynomial side of the negative-witness size dichotomy. Yet constructing a polynomial-time `Refuter` (and positive verifier) faces sharply different barriers at the weak and moderate levels.

**Proposition 2 (Weak vs. moderate computational separation).** *Let $N = |I.\mathrm{code}(p)|$ be the bit-length of a rational input $I$ with $M = \prod_{i \in I} |X_i|$ profiles.*
1. ***Weak labels (`weakSubstitutes`, `weakComplements`): $O(N \log^2 N)$ squares; exact `xlogx` comparison is the sole obstacle.*** *Any unary signal ($|X_i| = 1$) leaves every observation partition unchanged and contributes identically zero to every two-coordinate square increment. Let $n_{\ge 2} = |\{i \in I : |X_i| \ge 2\}|$ be the number of non-unary signals. By `Size.paid`, $2^{n_{\ge 2}} \le M \le N$, so the number of non-trivial two-coordinate squares $(S, i, j)$ on non-unary coordinates is at most*
   $$\binom{n_{\ge 2}}{2}\, 2^{n_{\ge 2} - 2} = O\!\left(n_{\ge 2}^2 \, 2^{n_{\ge 2}}\right) = O\!\left(N \log^2 N\right).$$
   *Furthermore, `ScoreExpression` is a tree (not a DAG) of size $O(N)$ and every aggregated cell posterior $z/|z|$ has bit-length $O(N)$. On the `xlogx`-free fragment (`constant`, `coordinate`, `add`, `multiply`, `maximum`), each cell term $H(z)$ evaluates to an exact $O(N^2)$-bit rational, and summing at most $M \le N$ cells per subset decides every square inequality via exact $O(N^3)$-bit rational arithmetic in polynomial time on a Word-RAM. Thus, on the full grammar, the sole remaining obstacle to a polynomial weak refuter and verifier is exact real sign comparison of sums of `xlogx` terms (including nested inside `maximum` branches).*
2. ***Moderate labels (`moderateSubstitutes`, `moderateComplements`): exponential-in-cell-size binary stencil search.*** *Even on the `xlogx`-free fragment—where any single stencil offset $L_{A,B}(r)$ is computable as an exact polynomial-size rational—`Planes True` quantifies over all $2^k$ binary subsets $r \in \{0, 1\}^k$ of an $A \cap B$-cell of size $k$. Already with two base signals, $A = \{0\}$, $B = \{1\}$, $A \cap B = \emptyset$, $|X_0| = k$, and $|X_1| = 2$, we have $M = 2k$ and $k = \Theta(N)$. Searching for a violating binary stencil therefore introduces an exponential combinatorial subset-search barrier even before `xlogx` comparisons enter.*

---

## 7. Limitations and Positioning in the Literature

### Limitations and Open Questions

We highlight four explicit limitations of our results:
1. *No independent posterior geometry or subclass formulas.* As stated in Proposition 1, `posteriorCharacterization` recovers the full-profile prior rays $P_a(e)$ from `wholeMass univ` and `wholePosterior univ` without using subset or disclosure posteriors, and `specialCaseCharacterization` applies `LocalTest.structural` uniformly without deriving closed-form criteria for binary, independent, logarithmic, or quadratic subclasses.
2. *Precision-and-representation scope of the strong lower bound.* Theorem 3 relies jointly on (a) `ScoreExpression.xlogx`, which encodes the narrow negative region $(0, e^{-2^n})$ of $x\log x + 2^n x$ in $O(n)$ bits, and (b) explicit binary-denominator serialization of `RationalGarbling`. It does not resolve the complexity of bare Boolean decision (accept/reject without emitting a garbling), succinct witness grammars (e.g., floating-point exponents or symbolic descriptions), or `xlogx`-free convex scores (piecewise-linear or quadratic).
3. *Open verifier existence for weak and moderate labels.* Theorem 5 factors certification for any fixed verifier $v$, but does not prove or refute the existence of a polynomial-time verifier $v$ satisfying `ExactRange`, `Selector`, and `Refuter` for weak or moderate substitutes/complements on the full grammar.
4. *Arbitrary convex scores vs. proper scoring rule synthesis.* Following the upstream formulation, convexity of $G$ is taken as an input promise; verifying convexity of an arbitrary `ScoreExpression` is outside the contract.

### Comparison to Prior Work

Chen and Waggoner [CW16, CW17] introduced the six-level hierarchy, established expected Bregman-divergence characterizations (Section 2.4, Definition 2.4.3), proved that independent signals are strong complements when $D_G$ is jointly convex (Section 5.2, Proposition 5.2.1), and connected strict strong substitutes/complements to immediate versus delayed equilibrium revelation in prediction markets. Our Theorem 1 eliminates both the global disclosure quantifier and Bregman subgradients via 1-homogeneous perspective heights and single-column pooling stencils.

Börgers, Hernando-Veciana, and Krähmer [BHVK13] characterized *universal* substitutability and complementarity of two signals across *all* decision problems via Blackwell comparisons of auxiliary experiments (Proposition 1) and explicit binary-binary conditions (Proposition 2); because universal substitutability rules out most non-trivial signal structures, the Chen–Waggoner framework fixes a single convex score $G$. Frankel and Kamenica [FK19] axiomatically characterized valid measures of information and uncertainty and their coupling via convex functions; our spread $D_{A,B}(t)$ evaluates unnormalized Frankel–Kamenica information directly on support faces without boundary differentiability.

Kong and Schoenebeck [KS18] analyzed optimal first-stage partial revelation in the Alice–Bob–Alice prediction-market game (showing partial revelation can strictly dominate full or no revelation even for a single binary bit), and Anunrojwong, Chen, Waggoner, and Xu [ACWX20] connected two-player prediction-market equilibria to Bayesian persuasion. While maximizing strategic gain can require multi-message garblings, our Theorem 1 shows that testing whether *any* admissible garbling strictly violates strong substitutes or complements reduces to a single pooled report paired with residual revelation. Finally, Neyman and Roughgarden [NR22] (*projective substitutes* for robust quadratic-loss forecast aggregation) and Frongillo, Neyman, and Waggoner [FNW23] (*rectangle substitutes* for Bayesian agreement implying accuracy) introduce operational sufficient conditions tailored to squared loss and KL divergence; our local pooling test instead gives exact necessary-and-sufficient characterizations for all six Chen–Waggoner properties across arbitrary convex scores, and establishes the first formal witness-size dichotomy and Word-RAM certification lower bound for the hierarchy. Detailed source-by-source comparisons and primary URLs appear in [LITERATURE.md](LITERATURE.md).

---

## 8. Machine-Checked Verification

The complete formalization is verified in Lean 4.33.0 under `--trust=0` with pinned public Mathlib v4.33.0 and zero custom axioms, `sorry`, `admit`, `unsafe`, or `native_decide`. Upstream problem definitions and supporting lemmas from EconCSLib [EconCSLib26] (commit `343df1d29c8339bb51f633c035992c53131f04cf`, Apache License 2.0) are vendored with verbatim license and attribution notices and adapted minimally for standalone Lean 4.33.0 compilation (splitting lines 1–1,075 of upstream `Problem.lean` into `Definitions.lean` to break the upstream circular import with `Supporting.lean`, omitting the unused upstream placeholder elaborator `Answer.lean` in favor of a pure-identity local `answer(...)` macro, updating two `Measure.map_smul` calls in `Supporting.lean`, and adapting `if_pos`/`if_neg` rewrites in `Problem.lean` for Mathlib v4.33.0).

Running `./run.sh` from the paper directory builds all libraries with `lake build -- -j2` under `moreLeanArgs = ["--trust=0"]`, executes `Audit.lean` via `Seinari.auditProject` across the entire import closure, and runs a static source audit. The verified audit output is:

```text
EconCSLib: 19 modules, 3409 declarations, 1684 theorems; axioms [Quot.sound, Classical.choice, propext]
```

Every theorem in Table 2 depends strictly on the three standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

---

## References

- **[ACWX20]** Jerry Anunrojwong, Yiling Chen, Bo Waggoner, and Haifeng Xu. *Computing equilibria of prediction markets via persuasion.* Preprint, [arXiv:2009.03607](https://arxiv.org/abs/2009.03607), September 2020.
- **[EconCSLib26]** Xiaohui Bei and Jiajun Ma. *EconCSLib: A Lean 4 library and cross-linked knowledge base for computational economics* (commit `343df1d29c8339bb51f633c035992c53131f04cf`, Apache-2.0). [https://github.com/gametheoryinlean/EconCSLib](https://github.com/gametheoryinlean/EconCSLib), 2026.
- **[Blackwell53]** David Blackwell. *Equivalent comparisons of experiments.* The Annals of Mathematical Statistics, 24(2):265–272, June 1953. [doi:10.1214/aoms/1177729032](https://doi.org/10.1214/aoms/1177729032).
- **[BHVK13]** Tilman Börgers, Ángel Hernando-Veciana, and Daniel Krähmer. *When are signals complements or substitutes?* Journal of Economic Theory, 148(1):165–195, January 2013. [doi:10.1016/j.jet.2012.12.012](https://doi.org/10.1016/j.jet.2012.12.012).
- **[CW16]** Yiling Chen and Bo Waggoner. *Informational substitutes.* In Proceedings of the 57th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2016), pages 239–247, October 2016. [doi:10.1109/FOCS.2016.33](https://doi.org/10.1109/FOCS.2016.33).
- **[CW17]** Yiling Chen and Bo Waggoner. *Informational substitutes (full version).* Preprint, [arXiv:1703.08636](https://arxiv.org/abs/1703.08636), March 2017. [doi:10.48550/arXiv.1703.08636](https://doi.org/10.48550/arXiv.1703.08636).
- **[FK19]** Alexander Frankel and Emir Kamenica. *Quantifying information and uncertainty.* American Economic Review, 109(10):3650–3680, October 2019. [doi:10.1257/aer.20181897](https://doi.org/10.1257/aer.20181897).
- **[FNW23]** Rafael Frongillo, Eric Neyman, and Bo Waggoner. *Agreement implies accuracy for substitutable signals.* In Proceedings of the 24th ACM Conference on Economics and Computation (EC '23), pages 702–733, July 2023. [doi:10.1145/3580507.3597679](https://doi.org/10.1145/3580507.3597679); preprint [arXiv:2111.03278](https://arxiv.org/abs/2111.03278).
- **[GR07]** Tilmann Gneiting and Adrian E. Raftery. *Strictly proper scoring rules, prediction, and estimation.* Journal of the American Statistical Association, 102(477):359–378, March 2007. [doi:10.1198/016214506000001437](https://doi.org/10.1198/016214506000001437).
- **[KS18]** Yuqing Kong and Grant Schoenebeck. *Optimizing Bayesian information revelation strategy in prediction markets: The Alice Bob Alice case.* In 9th Innovations in Theoretical Computer Science Conference (ITCS 2018), volume 94 of LIPIcs, pages 14:1–14:20, January 2018. [doi:10.4230/LIPIcs.ITCS.2018.14](https://doi.org/10.4230/LIPIcs.ITCS.2018.14).
- **[NR22]** Eric Neyman and Tim Roughgarden. *Are you smarter than a random expert? The robust aggregation of substitutable signals.* In Proceedings of the 23rd ACM Conference on Economics and Computation (EC '22), pages 990–1012, July 2022. Preprint [arXiv:2111.03153](https://arxiv.org/abs/2111.03153).
