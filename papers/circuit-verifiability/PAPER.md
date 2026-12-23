# Bounded Linear-Observation Certification of Switched Readouts

**Seinari Research**  
**December 2026**

---

## Abstract

How many observations of a hidden weight file suffice to certify that a switched two-bank safety specification has zero failure score at every legal input? We study an architecture in which two unknown linear readouts $a_x(w) = A_x w_1$ and $b_x(w) = B_x w_2$ of public features are gated by a single unknown, global, input-independent scalar bias $r \in \mathbb{R}$: positive $r$ enforces a pointwise margin constraint $d^+_x(w) \le m^+_x$, negative $r$ enforces $d^-_x(w) \le m^-_x$, and $r = 0$ renders every weight file safe. An adaptive deterministic inspector pays for up to $p$ exact forward traces $(r, a_x(w), b_x(w))$ at legal inputs $x \in X$ and up to $q$ scalar linear functionals $f(r, w)$ across the entire weight file, including arbitrary mixtures of the bias and both banks, with unlimited offline computation and branching.

We establish five main theorems and four structural propositions, all machine-checked in Lean 4.33.0 under `--trust=0` using only standard axioms: (1) an exact first-disclosure dichotomy characterizing unbounded certifiability at budget $(p,q)$ via a finite nuisance-flat cut test, with a tilted-prefix and dormant-plane converse showing that mixing the router and bank weights never circumvents the first-disclosure price; (2) paired-observation matroid-intersection accounting and a slack-bounded synthesis reduction yielding polynomial-time certification synthesis on explicit rational tables at fixed paired-capacity slack, even when the nuisance-flat lattice is exponential; (3) a minimax theorem showing that on a single branch, every adaptive tree and base file leave $\max(0, \rho(p) - q)$ uninspected inputs jointly assignable to arbitrary real signed gaps, attained uniformly by a fixed slate with Gaussian elimination; (4) an exact characterization of an explicit polynomial-size ReLU key family separating adaptive mixed inspection, fixed-slate trace inspection, and score-only oracles, together with a general $2p-1$ adaptive-to-fixed trace conversion for unbounded files and a support-dominance collapse theorem; (5) a bounded-file, unit-violation-gap theorem on the key family proving that a finite-message monitor exporting a ternary sign, 1-bit coordinate comparisons, and 12-symbol trace packets attains the exact lower bound proved against arbitrary adaptive exact real linear probes, while eliminating the unbounded support discontinuity for $0 \le \varepsilon \le 1/2$; and (6) a dense ReLU family with doubled gains on the same box and unit-gap promise where $2p + q \ge 2k + 1$ ($p > 0$) is exact, logarithmic-bit readings ($10 + 2\lceil\log_2(k+2)\rceil$ bits per value) achieve the threshold, and at equality every trace on the clean $(1, 0)$ path of any robust exact adaptive tree is forced onto the proper nuisance flat $b = 0$.

---

## 1. Introduction

Evaluating whether a hidden parameter file satisfies a safety specification across an exponentially large legal input domain raises a pure information-cost question that is distinct from both computational verification complexity and statistical sampling error. Even when offline computation is free and the inspector can request arbitrary linear projections of internal parameters alongside full forward activation traces, a single global mode switch creates a nonconvex safety boundary and forces an explicit choice on the first informative observation.

We analyze this information cost in a clean, fully formalized model of switched linear readouts over public features. Fix a finite legal input set $X$, public feature maps producing two signed readouts $a_x(w) = A_x w_1$ and $b_x(w) = B_x w_2$ from independent weight banks $w = (w_1, w_2) \in \mathbb{R}^L \times \mathbb{R}^R$, and a single mutable global router bias $r \in \mathbb{R}$. For each polarity $s \in \{+,-\}$, a public safety specification prescribes linear gap combinations $d^s_x(w) = u^s_x a_x(w) + v^s_x b_x(w)$ and margins $m^s_x \ge 1$. The pointwise failure score is

$$F_x(r, w) = \min\bigl([r]_+,\; [d^+_x(w) - m^+_x]_+\bigr) + \min\bigl([-r]_+,\; [d^-_x(w) - m^-_x]_+\bigr), \tag{1}$$

where $[y]_+ = \max(y, 0)$. A file $(r, w)$ is **safe** iff $F_x(r, w) = 0$ for every $x \in X$. Whenever $r > 0$, safety is $d^+_x(w) \le m^+_x$ pointwise; whenever $r < 0$, safety is $d^-_x(w) \le m^-_x$ pointwise; and on the dormant plane $r = 0$, **every** weight file is safe regardless of how large the readouts are. This dormant plane makes the safe region nonconvex whenever a branch has a nonzero gap row, and it governs the subtle endpoint of adaptive linear probing.

### Overview of Results

| Result | Main characterization | Lean module / theorem |
|---|---|---|
| Theorem 1 | Exact $(p,q)$ certifiability dichotomy via first disclosure and nuisance-flat cuts | `Converse.lean`: `whiteBox_dichotomy` |
| Lemmas 2–3 | Paired-observation matroid capacity and elimination of sample selection | `Cut.lean`, `Geometry.lean`: `cuts_iff` |
| Proposition 1 | Slack-bounded seed synthesis (polynomial on rational tables at fixed slack) | `Flats.lean`: `slack_synthesis` |
| Theorem 2 | Minimax $\max(0, \rho(p)-q)$ jointly assignable unseen gap coordinates | `Dichotomy.lean`: `minimax_unseen` |
| Theorem 3 | Key ReLU family: adaptive mixed vs. fixed trace vs. score-only gap | `Keys.lean`, `Adaptivity.lean`, `Comparison.lean` |
| Propositions 2–4 | Support-dominance collapse, $\varepsilon$-perturbation, sharp $2p-1$ conversion, unbounded dense flat | `Dominance.lean`, `Comparison.lean`, `Dense.lean` |
| Theorem 4 | Bounded key box, unit gap: 12-symbol finite monitor matches exact probes | `Bounded.lean`, `Words.lean`: `bounded_words` |
| Theorem 5 | Bounded dense ReLU box: $2p+q \ge 2k+1$, log-bit protocol, forced flat $b=0$ | `DenseBox.lean`, `Quantized.lean`, `DenseWords.lean` |

### Intuition

Three geometric mechanisms drive these results:

1. **First disclosure under a global switch.** An adaptive inspector can either pay one scalar query to learn the switch polarity (leaving budget $(p, q-1)$ for each branch), or spend its first trace at a single legal input $x_0$ that must simultaneously serve *both* polarities before the sign of $r$ is known (leaving $(p-1, q)$ with contracted history $H = \{x_0\}$). Even if the inspector initially asks mixed linear probes combining $r$ and $w$, an adversary can tilt the bank vector $w = rv + u$ along an affine cylinder through $(0, 0)$ to force zero replies while preserving clean live neighborhoods of both signs, and use the dormant plane $r = 0$ on the last scalar probe so no mixed probe can obtain the gate polarity for free.
2. **Nuisance flats and paired matroid capacity.** Each forward trace at $x$ returns two linear readings $(a_x(w), b_x(w))$ from independent banks. Part of that rank can be spent on *nuisance directions*—weight perturbations visible in the traces that cancel out of every signed gap $d^s_x(w)$ (such as shifting $a$ and $b$ together when the gap is $a - b$). Subtracting nuisance rank $N(T)$ gives the exact identity $\mathrm{risk}(L(T)) + a(T) + b(T) = R + N(T)$, and maximizing $a(T) + b(T)$ over $T$ inside a nuisance flat $F$ reduces directly to Edmonds' matroid intersection theorem.
3. **Persistence under bounded weights and finite messages.** Lower bounds for exact real probes do not rely on unbounded weight scaling, and upper bounds do not require infinite-precision real replies. On concrete ReLU families over the bounded cube $|r| \le 1$, $\|w\|_\infty \le 2$ with a unit output gap ($F = 0$ vs. $\max_x F_x \ge 1$), finite-alphabet monitors match the exact lower bounds proved against arbitrary adaptive real linear probes. In the dense ReLU family, a single common-offset nuisance direction makes a single off-flat trace ($b = 1$) fatal at the optimal budget $2p + q = 2k + 1$ even for exact adaptive real probes, while logarithmic-bit messages placed on $b = 0$ certify every bounded file.

### Scope Boundaries

Our results hold within a deliberately restricted model: public feature maps, two unknown linear readouts, one global input-independent scalar switch, and a supplied safety specification over a finite legal domain. The proofs price worst-case deterministic observation budgets rather than randomized detection error, noisy probes, or computational verification of learned per-input routing. Section 9 records exact boundary conditions, and Section 10 situates these results in the literature.

---

## 2. Decision Problem and Query Model

Fix a finite legal input set $X$ and finite index sets $L, R$. Write $W = \mathbb{R}^L \times \mathbb{R}^R$ for the bank parameter space and $w = (w_1, w_2) \in W$. Public feature maps assign to each $x \in X$ linear functionals $A_x \in (\mathbb{R}^L)^*$ and $B_x \in (\mathbb{R}^R)^*$, lifted to $W$ as $a_x(w) = A_x w_1$ and $b_x(w) = B_x w_2$. The complete hidden file is $z = (r, w) \in \mathbb{R} \times W$, where $r \in \mathbb{R}$ is an unknown global bias independent of $x$. For each polarity $s \in \{+,-\}$, public coefficients $u^s_x, v^s_x \in \mathbb{R}$ and margins $m^s_x \ge 1$ define the signed gap $d^s_x(w) = u^s_x a_x(w) + v^s_x b_x(w)$ and the failure score (1). A file $z = (r, w)$ is **safe** iff $F_x(z) = 0$ for all $x \in X$.

**Lemma 1 (Basic properties of the switched score; `Gate.lean`).** For every file $z = (r, w) \in \mathbb{R} \times W$:
1. *Dormant plane* (`off`): $(0, w)$ is safe for every $w \in W$.
2. *Live equivalence* (`safe_iff`): if $r > 0$ then $(r, w)$ is safe iff $d^+_x(w) \le m^+_x$ for all $x \in X$; the case $r < 0$ is analogous with $d^-_x, m^-_x$.
3. *Clean live neighborhoods along any ray* (`small`): for every $v \in W$ and $s \in \{+,-\}$, taking $|r| = (1 + \sum_{x \in X} |d^s_x(v)|)^{-1}$ with sign $s$ makes $(r, rv)$ safe because $m^s_x \ge 1$.
4. *Safe affine lines* (`safe_line`): if $r$ has sign $s$ and $(r, w + tv)$ is safe for all $t \in \mathbb{R}$, then $d^s_x(v) = 0$ for all $x \in X$.

Whenever some $d^+_x \neq 0$, the safe set is nonconvex: picking $w$ with $d^+_x(w) > 2m^+_x$ makes $(0, w)$ and $(1, 0)$ both safe while their midpoint $(1/2, w/2)$ fails.

### Query Interface

An adaptive deterministic inspector of budget $(p, q) \in \mathbb{N}^2$ is an inductive decision tree $V \in \mathrm{Plan}(C, p, q)$ with two query types:
- **Forward trace** at a legal input $x \in X$ (costs $1$ from $p$), returning $(r, a_x(w), b_x(w)) \in \mathbb{R}^3$. Because upstream features and downstream layers are public functions of $x$ and these three wires, this triple encodes the entire activation trace (`trace_score`: equal traces imply equal scores $F_x$). Interventions on unreachable internal states are not allowed.
- **Scalar linear probe** $f \in (\mathbb{R} \times W)^*$ (costs $1$ from $q$), returning the exact real number $f(r, w)$, including any dense mixture of $r$, $w_1$, and $w_2$.

Leaves output a Boolean verdict. Branching and offline computation on public data are unrestricted and free. A tree $V$ **certifies zero defect** if $V.\mathrm{run}(z) \iff \mathrm{Safe}(z)$ for all $z \in \mathbb{R} \times W$.

---

## 3. Structural Criterion, Paired Sampling, and Synthesis

Fix one polarity $s \in \{+,-\}$ and temporarily omit $s$. For subspaces $P, J \le W$, write $\ell(P, J) = \dim P - \dim(P \cap J)$. By telescoping and the dimension identity (`Linear.lean`),

$$\ell(P, J \cap M) = \ell(P, J) + \ell(P \cap J, M), \qquad P \le Q \implies \ell(P, J) \le \ell(Q, J). \tag{2}$$

For $T \subseteq X$, let $a(T) = \dim \mathrm{span}\{A_x : x \in T\}$, $b(T) = \dim \mathrm{span}\{B_x : x \in T\}$, $L(T) = \{w \in W : a_x(w) = b_x(w) = 0\ \forall x \in T\}$, and $K = \{w \in W : d_x(w) = 0\ \forall x \in X\}$. Set $R = \mathrm{codim}(K)$, $\mathrm{risk}(P) = \ell(P, K)$, and $N(T) = \ell(K, L(T))$ (the **nuisance rank**: trace rank spent on gap-preserving weight motions). Since the banks are independent coordinate spaces, $\mathrm{codim}(L(T)) = a(T) + b(T)$ (`trace_rank`), and applying (2) in both orders yields (`DefectFamily.accounting`):

$$\mathrm{risk}(L(T)) + a(T) + b(T) = R + N(T). \tag{3}$$

Call $F \subseteq X$ a **nuisance flat** if $N(F \cup \{x\}) = N(F) \implies x \in F$. Given an inspected set $H \subseteq X$, define contracted ranks $a^H(T) = a(H \cup T) - a(H)$ and $b^H(T) = b(H \cup T) - b(H)$. Define $\mathrm{Cut}_s(H, p, q)$ to hold iff there exists a nuisance flat $F \supseteq H$ such that, with $g = \max(0, R_s + N_s(F) - q - a(H) - b(H))$,

$$g \le 2p, \qquad g \le a^H(F) + b^H(F), \qquad g \le p + a^H(U) + b^H(F \setminus U) \quad \forall U \subseteq F. \tag{4}$$

**Theorem 1 (First-disclosure dichotomy; `Gated.whiteBox_dichotomy`, `Gated.indistinguishable`).** An exact adaptive inspector $V \in \mathrm{Plan}(C, p, q)$ certifying zero defect over $\mathbb{R} \times W$ exists **iff** at least one of the following holds:
1. $R_+ = R_- = 0$;
2. $q \ge 1$ and $\mathrm{Cut}_s(\emptyset, p, q-1)$ holds for both $s \in \{+,-\}$;
3. $p \ge 1$ and there exists a single input $x_0 \in X$ such that $\mathrm{Cut}_s(\{x_0\}, p-1, q)$ holds for both $s \in \{+,-\}$.

Whenever all three fail, for every tree $V \in \mathrm{Plan}(C, p, q)$ (without assuming any correctness property) there exist a safe file $z$, a file $z'$, and a legal input $x \in X$ such that $V$ receives identical answers on $z$ and $z'$, $x$ is uninspected on both paths, and $F_x(z') > 0$.

**Lemma 2 (Paired observations; `Rank.paired_sampling`).** For two matroid rank functions $a, b : 2^F \to \mathbb{N}$ on a finite ground set $F$ and $p \in \mathbb{N}$,

$$\max_{T \subseteq F,\; |T| \le p} \bigl(a(T) + b(T)\bigr) = \min\Bigl(2p,\; a(F) + b(F),\; p + \min_{U \subseteq F} \bigl[a(U) + b(F \setminus U)\bigr]\Bigr). \tag{5}$$

*Proof.* For any $T \subseteq F$ ($|T| \le p$) and $U \subseteq F$, submodularity gives $a(T) \le a(U) + |T \setminus U|$ and $b(T) \le b(F \setminus U) + |T \cap U|$, summing to $|T| + a(U) + b(F \setminus U)$. Conversely, given $g$ satisfying all three bounds, set $k = \max(0, g - p) \le p$. By Edmonds' matroid intersection theorem (`Rank.intersection`, reproved via deletion–contraction in `Cut.lean`), there is a common independent set $I \subseteq F$ of size $k$ with $a(I) + b(I) = 2k$. Greedily adding elements from $F$ that strictly increase $a(T) + b(T)$ reaches gain $\ge g$ in at most $\max(0, g - 2k)$ steps, using at most $k + \max(0, g - 2k) \le p$ total probes. $\square$

**Lemma 3 (Eliminating sample selection; `DefectFamily.cuts_iff`).** $\mathrm{Cut}_s(H, p, q)$ holds iff there exists $T \subseteq X$ with $|T| \le p$ such that $\mathrm{risk}_s(L(H \cup T)) \le q$.

*Proof.* Given $T$, enlarge $H \cup T$ to a maximal superset $F$ of unchanged nuisance rank; $F$ is a nuisance flat, and (3) with Lemma 2 yields (4). Conversely, given $F \supseteq H$ satisfying (4), Lemma 2 supplies $T \subseteq F$ ($|T| \le p$) with $a^H(T) + b^H(T) \ge g$; monotonicity $N(H \cup T) \le N(F)$ and (3) give $\mathrm{risk}(L(H \cup T)) \le q$ without requiring $T$ to span $F$. $\square$

### 3.1 Synthesis Near Paired Capacity

Define the nuisance closure $\mathrm{cl}(U) = \{x \in X : K \cap L(U) \le L(\{x\})\}$, which is a nuisance flat in one pass (`closure_flat`). Set $r_H = \mathrm{risk}(L(H))$, paired-capacity slack $\delta = 2p + q - r_H$, and $d = \min(p, N(X) - N(H), \max(0, \delta))$. Let $\mathrm{Fits}(H, F, p, q)$ denote $g \le 2p$, $g \le a^H(F) + b^H(F)$, and existence of a common independent set of size $\max(0, g - p)$ in $(a^H, b^H)$ on $F$.

**Proposition 1 (Slack-bounded synthesis; `DefectFamily.slack_synthesis`).** $\mathrm{Cut}_s(H, p, q)$ holds iff some seed $S \subseteq X$ with $|S| \le d$ satisfies $\mathrm{Fits}(H, \mathrm{cl}(H \cup S), p, q)$.

*Proof.* Subtracting (3) at $H$ from (3) at $H \cup T$ for a feasible $T$ gives $N(H \cup T) - N(H) \le 2p + q - r_H = \delta$. Greedily picking elements of $T$ that strictly increase $N(H \cup S)$ yields $S \subseteq T$ with $|S| \le d$ and $T \subseteq \mathrm{cl}(H \cup S)$ (`generators`). $\square$

**Corollary (Polynomial-time synthesis at fixed slack).** On explicit rational feature and gap matrices of size $m = |X|$, deciding Theorem 1 and synthesizing a certifier runs in time polynomial in the explicit table description whenever the nonnegative branch slacks $\delta$ (or nuisance ranks $N_s(X)$) are bounded by a constant: test at most $2(m+1)$ branches and $\sum_{i=0}^d \binom{m}{i} = O(m^d)$ seeds per branch, computing $\mathrm{cl}(H \cup S)$ via rational elimination and testing $\mathrm{Fits}$ via one call to a polynomial-time independence-oracle matroid intersection algorithm (Chakrabarty et al., 2019). At zero slack ($\delta = 0$), a single seed $S = \emptyset$ suffices even if the flat lattice is exponential.

---

## 4. Exact Residual Uncertainty on a Single Branch

Fix a single polarity (allowing $m_x \ge 0$) and let $\rho(p) = \min\{q \in \mathbb{N} : \mathrm{Cut}(\emptyset, p, q)\}$ (`DefectFamily.residual`).

**Theorem 2 (Minimax simultaneous unseen coordinates; `minimax_unseen`, `unseen_defects`).** Let $d = \max(0, \rho(p) - q)$.
1. *Adaptive lower bound:* For every adaptive single-branch tree $V \in \mathrm{Plan}(C, p, q)$ and every base file $w \in W$, there exists a set $S \subseteq X$ of $|S| = d$ inputs uninspected on the path of $w$ such that for every assignment $\gamma : S \to \mathbb{R}$, a single file $w' \in W$ produces the exact same transcript as $w$ under $V$ and satisfies $d_x(w') = \gamma(x)$ for all $x \in S$.
2. *Nonadaptive upper bound:* There exists a fixed slate $s \in \mathrm{Slate}(C, p, q)$ with an elimination decoder such that for every base file $w \in W$, no set $S$ of size $> d$ is jointly assignable while matching the transcript of $w$.

*Proof.* Along the path of $V$ at $w$, the transcript fiber is exactly $w + P$ where $P \le L(T)$ ($|T| \le p$) and $\ell(L(T), P) \le q$ (`Plan.same_iff`, `Plan.budget`), giving $\mathrm{risk}(P) \ge \rho(p) - q$. Inducting on $d \le \mathrm{risk}(P)$ chooses a site $x_0$ with a witness $v_0 \in P$ ($d_{x_0}(v_0) \neq 0$) and recurses in $P \cap \ker d_{x_0}$ (`coordinates`); no $x \in S$ can lie in $T$ since $d_x$ vanishes on $L(T)$. For the upper bound, take a slate $T$ attaining $\rho(p)$ and append $q$ independent gap rows reducing $\mathrm{risk}$ by $1$ per row (`Slate.optimal`). $\square$

---

## 5. Constructing the Inspector and Elimination Decoder

For any fixed single-branch slate, the elimination decoder (`Decoder.lean`) maintains $(m, P)$ with invariant $w - m \in P$, initialized at $(0, W)$. For each observed linear row $f$ with reply $y$, if $P \not\le \ker f$ fix a public pivot $v \in P$ with $f(v) \neq 0$ and update $m \leftarrow m + \frac{y - f(m)}{f(v)} v$, $P \leftarrow P \cap \ker f$; otherwise leave $(m, P)$ unchanged (`Slate.update_spec`).

To construct the switched certifier of Theorem 1 (`Construct.lean`):
- **Case 1 ($R_+ = R_- = 0$):** Accept immediately with zero queries (`trivial_safe`).
- **Case 2 ($q \ge 1$ and $\mathrm{Cut}_s(\emptyset, p, q-1)$ for both $s$):** Read $r$ with one scalar. Accept if $r = 0$; otherwise run the prepared $(p, q-1)$ elimination decoder for $s = \mathrm{sign}(r)$ to reach $w - m \in K_s$ and evaluate the finite safety predicate on $m$.
- **Case 3 ($p \ge 1$ and $\exists x_0\, \forall s,\, \mathrm{Cut}_s(\{x_0\}, p-1, q)$):** Inspect $x_0$ first, obtaining $(r, a_{x_0}(w), b_{x_0}(w))$. Seed $m_0$ via two elimination steps on $(a_{x_0}, b_{x_0})$ so $w - m_0 \in L(\{x_0\})$ (`seed_spec`). Accept if $r = 0$; otherwise run the prepared $(p-1, q)$ decoder for $s = \mathrm{sign}(r)$ starting from $(m_0, L(\{x_0\}))$.

---

## 6. Tilted-Prefix Converse: Why Mixed Linear Probes Cannot Cheat the Switch

To prove necessity and the collision half of Theorem 1 (`Prefix.lean`, `Converse.lean`), call $(P, v)$ **coherent** for a subtree $V \in \mathrm{Plan}(C, p, q)$ if whenever two files $z, z'$ in the tilted cylinder $\mathcal{C}(P, v) = \{(r, rv + u) : r \in \mathbb{R},\; u \in P\}$ share the same transcript under $V$ and $z$ is safe, then $z'$ is also safe. Starting at $(W, 0)$, induction on $V$ shows that coherence with $p + q > 0$ or $P = W$ implies Theorem 1 at total budgets $(p, q + \mathrm{codim}(P))$ (`first_disclosure`):

1. **Mixed scalar $f(r, w) = r f(1, 0) + b(w)$ with dependent bank part ($P \le \ker b$):** On $\mathcal{C}(P, v)$, $f(r, rv+u) = r f(1, v)$ is independent of $u$. Choose a clean live center $(r_s, r_s v)$ for each sign $s$ (Lemma 1(3)), freeze $r = r_s$ (`Plan.slice`), and apply rank accounting (`after_disclosure`): letting $T$ and $F$ be the subsequent inspected inputs and transcript kernel, $D_0 \cap F \cap P \le K_s$ (Lemma 1(4)) yields $\mathrm{risk}_s(L(H \cup T)) \le q' + \mathrm{codim}(P)$, giving Case 2.
2. **Mixed scalar with independent bank part ($P \not\le \ker b$) and $p + (q-1) > 0$:** Choose $y \in P$ with $b(y) \neq 0$, tilt $v' = v - \frac{f(1,v)}{b(y)} y$, set $P' = P \cap \ker b$ ($\mathrm{codim}(P') = \mathrm{codim}(P) + 1$). Every file in $\mathcal{C}(P', v')$ returns $0$ (`tilt`, `continue_zero`); recurse on the zero-reply subtree.
3. **First trace at $x_0$:** Because $x_0$ is fixed on $\mathcal{C}(P, v)$, both live centers $(r_s, r_s v)$ inspect the same $x_0$. Apply `after_disclosure` with $H = \{x_0\}$ and remaining budget $(p-1, q)$ to obtain Case 3 with the same $x_0$ for both signs.
4. **Leaf or final independent scalar ($p = 0, q = 1, P \not\le \ker b$):** At a leaf, vertical lines through both clean live centers force $P \le K_+ \cap K_-$. At a final independent scalar (`final_scalar`), take the tilt $v'$ with $f(1, v') = 0$. For every $u \in P$, $t \in \mathbb{R}$, and live $r \neq 0$, the files $(0, tu)$ and $(r, rv' + tu)$ both lie in $\mathcal{C}(P, v)$ and return the identical final reply $t b(u)$. Because $(0, tu)$ is always safe (Lemma 1(1)), coherence forces $(r, rv' + tu)$ to be safe for all $t$, so $P \le K_+ \cap K_-$ *before* charging the final scalar, which therefore pays for the gate and gives Case 2.

Contraposition produces an indistinguishable safe/unsafe pair whenever Cases 1–3 fail; by `trace_score`, the offending input is uninspected on both paths. $\square$

---

## 7. Sharp Polynomial-Size ReLU Families and Adaptivity Boundaries

`Network.lean` instantiates the model as a concrete ReLU network `Net` over Boolean inputs $x \in \mathrm{Bits}_n = \{0,1\} \times \{0,1\}^n$ (domain size $2^{n+1}$), using affine `UnitReLU` feature neurons, two mutable linear readouts, one global bias $r$, and a fixed downstream ReLU circuit computing (1) via $\min(x, y) = x - \mathrm{ReLU}(x - y)$ (`forward_eq`). The total scalar slot count is $(\ell + m)(n + 2) + (\ell + m) + 7$ (`Net.slots`), and `Net.network_dichotomy` lifts Theorem 1 to the physical forward pass.

### 7.1 The Key Family

Fix $n \ge 1$ and $J \subseteq \{1, \dots, n\}$. Bank $+$ has $n$ Hamming-distance unit-ReLU detectors at $k^+_i = (1, e_i)$; bank $-$ has detectors at $k^-_i = (1, e_i)$ for $i \in J$ and $(0, e_i)$ for $i \notin J$ (`detector_spec`). Heads are $(1, 0)$ for $+$ and $(0, 1)$ for $-$, with unit margins. The circuit has $2n^2 + 6n + 7$ scalar slots (`Keys.polynomial`) and $2n+1$ mutable weights. Writing $E_s = \{k^s_i\}$, $\mathrm{risk}_s(L(T)) = |E_s \setminus T|$.

**Theorem 3 (Key family thresholds; `Keys.adaptive`, `Keys.fixed`, `Keys.score_oracle`).** For every $n \ge 1$ and $J \subseteq \{1, \dots, n\}$:
1. Adaptive mixed white-box certification at $(p, q)$ holds iff $p + q \ge n + 1$ or ($p > 0 \wedge J \neq \emptyset \wedge p + q \ge n$).
2. Fixed-slate trace certification ($q = 0$, fixed inspected input set) holds iff $p \ge 2n - |J|$.
3. Adaptive score-only certification (queries return only $F_x(z)$) holds iff $p \ge 2n - |J|$.

At $n = 64$ ($2^{65}$ inputs, $8{,}583$ scalar slots):

| Architecture ($n=64$) | Adaptive traces | Adaptive scalars | Fixed traces | Adaptive score oracle |
|---|---:|---:|---:|---:|
| Disjoint keys ($\|J\|=0$) | 65 | 65 | 128 | 128 |
| Single shared key ($\|J\|=1$) | 64 | 65 | 127 | 127 |

### 7.2 Support Dominance, $\varepsilon$-Collapse, and Sharp $2p-1$ Conversion

Say polarity $s$ **dominates** $t$ in `Net` if every bank with nonzero coefficient in $t$ also has nonzero coefficient in $s$.

**Proposition 2 (Support-dominance collapse; `Net.support_dominance`, `Net.trace_collapse`, `Keys.epsilon_collapse`).** If $s$ dominates both polarities, then rescaling bank coordinates proves $\mathrm{risk}_t(L(T)) \le \mathrm{risk}_s(L(T))$, so for $p > 0$ mixed certifiability is equivalent to a single common trace slate, and at $q = 0$ adaptive and fixed trace certifiability coincide. Changing the positive head of the key family from $(1, 0)$ to $(1, \varepsilon)$ while keeping $(0, 1)$ on the negative side collapses both adaptive and fixed unbounded trace thresholds to $2n - |J|$ for every $\varepsilon > 0$.

**Proposition 3 (Two-clean-paths conversion; `Gated.two_paths`, `Keys.singleton_tight`).** In the general unbounded model with $q = 0$ and $p \ge 1$, any exact adaptive trace certifier $V \in \mathrm{Plan}(C, p, 0)$ yields a fixed-slate trace certifier of budget $2p - 1$ (take the union of the trace sets on $(1, 0)$ and $(-1, 0)$, which share the first query if nonempty). Equality is attained for every $p = n \ge 1$ on the key family with $|J| = 1$.

### 7.3 Unbounded Dense ReLU Features Forcing a Proper Flat

Over $X_k = \{0,1\} \times \{0,1\}^k \times \{0,1\}^k$ (inputs $(b, x, y)$), define nonnegative affine ReLU readouts (`Dense.lean`):

$$a(b, x, y) = b\, u_0 + \sum_{i=1}^k (1 + x_i)\, u_i, \qquad c(b, x, y) = b\, v_0 + \sum_{i=1}^k (1 + y_i)\, v_i, \tag{6}$$

with $d^+ = a - c$, $d^- = c - a$, and unit margins. Every input touches all $2k$ slope weights simultaneously.

**Proposition 4 (Unbounded dense family; `Dense.mixed`, `Dense.forced_flat`, `Dense.live_flat`, `Dense.strict_flat`).** The gap rank is $R_+ = R_- = 2k + 1$, and the unique nuisance direction is the common offset $u_0 = v_0$, visible iff $b = 1$. For $p > 0$, exact certifiability holds iff $2p + q \ge 2k + 1$ (and at $p = 0$, iff $q \ge 2k + 2$). At tight budget $(k, 1)$, every feasible branch slate and every trace on *every safe transcript with a live router* ($r \neq 0$) of any exact adaptive inspector lies on the proper flat $b = 0$ (whereas a dormant transcript at $r = 0$ can leave the flat, e.g., at $k = 2$). The empty seed's closure $\mathrm{cl}(\emptyset) = \{b = 0\}$ passes `Fits` while the full domain $X_k$ fails it.

---

## 8. Bounded Files and Finite-Message Certification

Restrict files to the continuous weight box $|r| \le 1$, $\|w_1\|_\infty \le 2$, $\|w_2\|_\infty \le 2$, and call an inspector **robust** if it accepts every bounded zero-score file ($F \equiv 0$) and rejects every bounded file with $\max_x F_x \ge 1$ (leaving $0 < \max_x F_x < 1$ unconstrained).

### 8.1 Bounded Key Family and 12-Symbol Monitor

Define the finite-message interface `Keys.Small` (`Words.lean`): a trace returns only the ternary sign $\mathrm{pol}(r) \in \{-, 0, +\}$ and two 1-bit flags $\mathbf{1}_{a_x \le 1}, \mathbf{1}_{b_x \le 1}$ (12 symbols), and a scalar returns either $\mathrm{pol}(r)$ (3 symbols) or a coordinate comparison $\mathbf{1}_{w^s_i \le 1}$ (2 symbols).

**Theorem 4 (Bounded key box; `Keys.bounded_words`, `Keys.box_lower`, `Keys.bounded_cross`).** For the key family ($n \ge 1$, overlap $J$):
1. Existence of a robust adaptive tree using unrestricted exact real traces and arbitrary mixed exact real linear probes is equivalent to existence of a `Keys.Small` finite-message tree deciding exact safety on all of $\mathbb{R} \times \mathbb{R}^{2n}$, and both hold iff $p + q \ge n + 1$ or ($p > 0 \wedge J \neq \emptyset \wedge p + q \ge n$).
2. On disjoint keys ($J = \emptyset$), changing the positive head to $(1, \varepsilon)$ with $0 \le \varepsilon \le 1/2$ preserves the exact failure score $F_x(z)$ everywhere on the box, eliminating the unbounded support collapse of Proposition 2.

*Proof sketch.* The upper bound checks $\mathrm{pol}(r)$ via a scalar or a shared first key and scans the remaining active coordinates with 1-bit flags. For the lower bound (`Bounded.lean`), embed an $n$-dimensional linear graph $G : [-2,2]^n \to [-2,2]^{2n}$ anchored at a live clean center $(s \cdot 1, 0)$ whose traces each hit at most one nonzero wire (`Thin`). Fewer than $n$ remaining queries leave a nonzero kernel vector $u$, which scales to $\|u\|_\infty = 2$ with unit violation $F_{k^s_j} = 1$. If the root query is a mixed scalar $cr + \alpha \cdot w_1 + \beta \cdot w_2$, choose the active bank with smaller $\ell_1$ norm (say $\|\alpha\|_1 \le \|\beta\|_1$) and a maximizing vertex $y \in \{-2, 2\}^n$ for $\beta$; then $G(u) = (u, -(\alpha \cdot u)/(\beta \cdot y) \cdot y)$ stays inside the box and cancels the entire bank part of the root scalar (`erase_first`), leaving $n - 1$ further queries. $\square$

*Remark (Bounded failure of $2p-1$ outside nonnegative ReLUs).* In the abstract signed-row model on the same box and unit gap, giving each bank three coordinates $(u, v_+, v_-)$, a root reading $(u_1, u_2)$ with margin $2$, and two private sites per bank reading $(\pm u + v_\pm)/2$ with margin $1$ permits $p = 2$ adaptive traces (the root identifies the live bank and the sign of $u$) while forcing all $4 > 2\cdot 2 - 1$ private sites into any fixed slate.

### 8.2 Bounded Dense ReLU Family, Logarithmic-Bit Protocol, and Forced Flat

Keep the dense ReLU features (6) and unit margins, but double the gap gains to $d^+ = 2(a - c)$ and $d^- = 2(c - a)$ while keeping undoubled trace wires $(r, a, c)$ (`DenseBox.lean`). Define `Dense.Small` (`Quantized.lean`, `DenseWords.lean`) using grid step $\eta_k = \frac{1}{100(k+1)}$ and radius $M_k = 4(k+1)$, rounding down on $[-M_k, M_k]$ (saturated outside) into $800(k+1)^2 + 1$ symbols ($\le 10 + 2\lceil\log_2(k+2)\rceil$ bits per reading).

**Theorem 5 (Bounded dense optimum and forced flat; `Dense.bounded_words`, `Dense.box_flat`).** For every $k \ge 0$ and $p > 0$ on the doubled-gain dense family over the box $|r| \le 1$, $\|u\|_\infty, \|v\|_\infty \le 2$:
1. Existence of a robust adaptive exact-probe tree is equivalent to existence of a robust `Dense.Small` finite-message tree (at most $10 + 2\lceil\log_2(k+2)\rceil$ bits per numerical reading), and both hold iff $2p + q \ge 2k + 1$.
2. Whenever $2p + q = 2k + 1$, for **every** robust adaptive exact-probe tree, every trace on the path of $(r, w) = (1, 0)$ satisfies $b = 0$, which equals the proper nuisance flat $\mathrm{cl}_s(\emptyset)$ for both polarities (`empty_flat`).

*Proof sketch.* For the lower bound and forced flat, freeze $r = 1$ along the transcript of $(1, 0)$ with invisible bank space $P$ ($\mathrm{codim}(P) \le 2p + q$ in dimension $2k + 2$). Any nonzero $(u, v)$ in $P \cap \{u_0 = 0\}$—or in $P$ itself if any trace has $b = 1$—scales to maximum coordinate $2$. Both $\pm(u, v)$ lie in the box and are accepted, forcing $|\Delta(z)| = |a(z) - c(z)| < 1$ everywhere on $X_k$. Toggling single bits gives $|u_i|, |v_i| < 2$; opposite corners give $|2U - V|, |U - 2V| < 1 \implies |U|, |V| < 1$; comparing against zero addresses gives $|A(x)|, |C(y)| < 2$; and either $u_0 = 0$ (toggling $b$) or an off-flat trace ($u_0 = -A(x), v_0 = -C(y)$) bounds both offsets strictly below $2$, contradicting normalization. Thus $P \cap \{u_0 = 0\} = \{0\}$ (forcing $2p + q \ge 2k + 1$), and any $b = 1$ trace forces $P = \{0\}$ ($2p + q \ge 2k + 2$).

For the quantized upper bound, collect all $k$ diagonal pairs $(0, e_i, e_i)$ (using $\min(p, k)$ traces and $2\max(0, k-p)$ scalars) plus the anchor difference $\Delta(1, \mathbf{0}, \mathbf{0})$ (via one scalar when $p \le k$, or one anchor trace when $p > k$). Every reading lies in $[-M_k, M_k]$, incurring error $\le \eta_k$. Estimating $\hat{U} = \frac{1}{k+1}\sum_i \hat{t}_i$ ($\le \eta_k$ error), slopes $\hat{u}_i = \hat{t}_i - \hat{U}$ ($\le 2\eta_k$), and offset difference $\widehat{u_0 - v_0} = \hat{\Delta}_* - \hat{U} + \hat{V}$ ($\le 4\eta_k$) yields uniform doubled-gap error at most $(16k + 8)\eta_k < 1/2$ across $X_k$ (`accurate`). Thresholding the maximum estimated live doubled gap at $3/2$ cleanly separates safe files ($\le 1$) from unit violations ($\ge 2$) (`verdict_spec`). $\square$

---

## 9. Boundary Conditions, Scope, and Limitations

1. **Finite weight grids with exact real probes:** Restricting hidden weights to a finite set while retaining exact real linear probes with unrestricted coefficients allows a single real probe to encode the entire file (e.g., via base-$D$ weights $D^i$). Theorems 4–5 keep a continuous bounded box for the lower bound and restrict exported replies to finite alphabets for the upper bound.
2. **Signed activation gradients:** Seeding $(a_x, b_x)$ with $(1, 1)$ yields the linear pullback $(a, b) \mapsto a \cdot w_1 + b \cdot w_2$, exposing both banks in one reverse pass (`Net.reverse_disclosure`), in contrast to differentiating a saturated final score.
3. **Model boundaries:** All theorems assume public feature maps, two unknown linear readouts, one global input-independent scalar switch, deterministic worst-case access, and a public margin specification over a finite legal domain. Learned per-input routing, deep nonlinear weight interactions, noisy comparators, randomized auditors, and the scalar-only ($p = 0$) bounded optimum for the dense family remain outside the stated equivalences. A positive failure score certifies violation of a behavioral specification, not intent.

---

## 10. Related Work and Formal Verification

### Related Work Summary
Detailed URLs and section-level comparisons are provided in [LITERATURE.md](LITERATURE.md). Briefly: Novak and Woźniakowski (2008) study adaptive linear information radius ($2\times$ bound) for linear operators, whereas our nonconvex switched membership problem requires two live centers, a tilted cylinder, and the dormant plane; Yao and Rivest (1980), Dvir, Golovnev, and Weinstein (2018), and Sun, Woodruff, Yang, and Zhang (2019) study linear comparison trees, cell probes, and matrix-vector encoding; Goldwasser et al. (2022), Barak et al. (2001/2010), and Srivastava (2026) establish cryptographic and statistical evaluation barriers, whereas our obstructions are unconditional deterministic transcript collisions; Katz et al. (2017), Hadad, Katz, and Bassan (2026), Adolfi, Vilas, and Wareham (2025), Wurm (2026), Yadav, Moshkovitz, and Chaudhuri (2022), He et al. (2026), Christiano, Cotra, and Xu (2021), Elhage et al. (2022), Adler and Shavit (2024), van der Weij et al. (2025), and Hubinger et al. (2024) address computational verification, mechanistic interpretability, superposition, and conditional behavioral failure. Our matroid-intersection proof follows Vondrák (2010), synthesis invokes Chakrabarty et al. (2019), and our companion paper (*Sparse-Table Testing with Selector Overwrite*, `../whitebox-verification/`) treats an independent selector-overwrite table interface.

### Lean 4.33.0 Verification
All theorems except the rational runtime corollary (which applies Chakrabarty et al., 2019 to the Lean-verified reduction `DefectFamily.slack_synthesis`) and the elementary signed-row bounded remark in Section 8.1 are formalized in Lean 4.33.0 (`leanprover/lean4:v4.33.0`) against public Mathlib `v4.33.0` (`db584cd6d46c92f209a44c0f1c829460d327499d`). Running `./run.sh` builds all 24 `CircuitAudit` modules and `Seinari.Audit` with `moreLeanArgs = ["--trust=0", "-j2"]` and runs `Audit.lean` under `--trust=0`, confirming **1,036 kernel declarations**, **615 kernel theorem constants** (**213 named source theorems**), **0 proof holes**, **0 `native_decide`**, **0 FFI/unsafe escapes**, **0 custom axioms**, and transitive axiom usage restricted strictly to `propext`, `Classical.choice`, and `Quot.sound`.

---

## References

- M. Adler and N. Shavit. On the complexity of neural computation in superposition. arXiv:2409.15318, 2024 (v3, 2026).
- F. Adolfi, M. G. Vilas, and T. Wareham. The computational complexity of circuit discovery for inner interpretability. *ICLR*, 2025 (arXiv:2410.08025).
- B. Barak, O. Goldreich, R. Impagliazzo, S. Rudich, A. Sahai, S. Vadhan, and K. Yang. On the (im)possibility of obfuscating programs. *J. ACM*, 59(2):6:1–6:48, 2012 (preprint 2010).
- D. Chakrabarty, Y. T. Lee, A. Sidford, S. Singla, and S. C.-w. Wong. Faster matroid intersection. *FOCS*, 2019 (arXiv:1911.10765).
- P. Christiano, A. Cotra, and M. Xu. Eliciting latent knowledge: How to tell if your eyes deceive you. Alignment Research Center, 2021.
- Z. Dvir, A. Golovnev, and O. Weinstein. Static data structure lower bounds imply rigidity. *STOC*, 2019 (arXiv:1811.02725).
- N. Elhage et al. Toy models of superposition. arXiv:2209.10652, 2022.
- S. Goldwasser, M. P. Kim, V. Vaikuntanathan, and O. Zamir. Planting undetectable backdoors in machine learning models. *FOCS*, 2022 (arXiv:2204.06974).
- I. Hadad, G. Katz, and S. Bassan. Formal mechanistic interpretability: Automated circuit discovery with provable guarantees. *ICLR*, 2026 (arXiv:2602.16823).
- D. He, L. Wu, X. Wang, C. Kong, and H. Peng. The price of knowing how a network computes. arXiv:2611.08469v3, 2026.
- E. Hubinger et al. Sleeper agents: Training deceptive LLMs that persist through safety training. arXiv:2401.05566, 2024.
- G. Katz, C. Barrett, D. Dill, K. Julian, and M. Kochenderfer. Reluplex: An efficient SMT solver for verifying deep neural networks. *CAV*, 2017 (arXiv:1702.01135).
- E. Novak and H. Woźniakowski. *Tractability of Multivariate Problems, Volume I: Linear Information*. EMS Tracts in Mathematics, 2008.
- Seinari Research. Sparse-table testing with selector overwrite. Companion paper and Lean 4 library (`whitebox-verification`), December 2026.
- V. Srivastava. Fundamental limits of black-box safety evaluation: Information-theoretic and computational barriers from latent context conditioning. arXiv:2602.16984, 2026.
- X. Sun, D. P. Woodruff, G. Yang, and J. Zhang. Querying a matrix through matrix-vector products. *ICALP*, 2019 (arXiv:1906.05736).
- T. van der Weij, F. Hofstätter, O. Jaffe, S. F. Brown, and F. R. Ward. AI sandbagging: Language models can strategically underperform on evaluations. *ICLR*, 2025 (arXiv:2406.07358).
- J. Vondrák. CS 369P Lecture 10: Matroid intersection. Stanford University, 2010.
- A. Wurm. Security properties of neural networks as decision problems. arXiv:2609.39768, 2026.
- C. Yadav, M. Moshkovitz, and K. Chaudhuri. XAudit: A theoretical look at auditing with explanations. arXiv:2206.04740, 2022 (v3, 2023).
- A. C. Yao and R. L. Rivest. On the polyhedral decision problem. *SIAM J. Comput.*, 9(2):366–374, 1980.
