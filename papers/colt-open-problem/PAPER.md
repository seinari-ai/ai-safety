# Elicitation by Cancellation: Geometric Characterizations and a Sharp Finite-to-Countable Obstruction

**Seinari Research** · December 2026

## Abstract

Which statistics of a probability distribution can be learned as the unique minimizer of expected loss? Frongillo, Kash, and Becker (COLT 2016, Question 1) asked for a geometric characterization of elicitable properties $\Gamma : P \to \mathbb{R}^k$ in terms of their level sets $L_r = \{p \in P : \Gamma(p) = r\}$. We formulate elicitation through directed transfers of probability mass from a law's true cell to a competing cell, establishing six theorems with a complete Lean 4 (`--trust=0`) formalization covering arbitrary measurable outcome spaces and arbitrary report sets without regularity hypotheses on report dependence.

First, for arbitrary outcomes, laws, and reports (Theorem 1), $\Gamma$ is elicitable if and only if, in a preassigned algebraic basis of integrable tests, some finite coordinate supports and positive integer scales keep the origin outside the $\ell^1$-closed convex hull of dilated transfers; the same construction reconstructs every eliciting loss pointwise. Second, we eliminate all auxiliary choices across four regimes: finite law families via exact convex balance in event coordinates (Theorem 2), finite transfer rank via closed-cone irreversibility (Theorem 3), countable law families over arbitrary outcomes and reports via weak-closure irreversibility against all integrable test arrays (Theorem 4A), and uncountable law and report families on any open convex mass cone—in particular the entire open probability simplex of any finite alphabet—where individual exposure by weakly truthful losses implies simultaneous strictness via a single real loss (Theorem 4B). Third, we prove rigidity of the twisted-flat family $(x + f(z)y, z)$ for arbitrary $f$ and arbitrary discontinuous affine scores, removing the smoothness assumptions of Frongillo and Kash (COLT 2015, Example 1) through a local bounded-fiber bisection proof (Theorem 5). Finally, on four outcomes, we exhibit a sharp finite-to-countable separation for $\Gamma(p) = (x+zy, z)$ (Theorem 6): every finite restriction is strictly elicitable, whereas on a countable interior grid with all masses at least $1/20$, every weakly truthful real loss must tie report $(1,0)$ with $(0,0)$ at $(6,5,5,4)/20$, placing the reversed move in the weakly closed cone.

---

## 1. Introduction

Empirical risk minimization estimates a target statistic $\Gamma(p)$ of an unknown distribution $p$ by minimizing the expected value of a loss function $L(r, y)$. In their COLT 2016 open problem, Frongillo, Kash, and Becker [8] posed the foundational characterization problem for this setting. With mathematical typography normalized (using $R$ for the report set and $\mathbb{R}$ for the real line), the definitions in [8, §2, eq. (1)] and [8, §4, Question 1] read verbatim:

> Outcomes/data $Y$, an arbitrary set, usually $Y \subseteq \mathbb{R}$.
>
> Distributions $P$, a (typically convex) set of probability measures over $Y$.
>
> Reports $R$, the "regression parameters" with which ERM works, usually $R \subseteq \mathbb{R}^k$.
>
> Property $\Gamma(p)$, a function $\Gamma : P \to R$ specifying the correct report $r = \Gamma(p)$ for each dist. $p$.
>
> Loss $L(r, y)$, a function $L : R \times Y \to \mathbb{R}$ scoring the inaccuracy of report $r$ given data point $y$.
>
> Elicit: a loss $L$ elicits property $\Gamma$ if:
>
> $$\forall p \in P, \qquad \Gamma(p) = \operatorname{argmin}_{r \in R}\, \mathbb{E}_{y \sim p}[L(r, y)]. \tag{1}$$
>
> That is, for all $p$, the report $r = \Gamma(p)$ minimizes the expected loss assuming $y$ is drawn from $p$.
>
> Elicitable: property $\Gamma$ is elicitable if some loss elicits it (formerly "ERM-computable").
>
> Surrogate: losses $L$ and $L'$ are (calibrated) surrogates if they elicit the same statistic.
>
> **Question 1.** Which properties $\Gamma : P \to \mathbb{R}^k$ are elicitable? We ideally would have a geometric characterization in terms of the level sets $L_r = \{p \in P : \Gamma(p) = r\}$ of $\Gamma$, as in (Lambert et al., 2008, Theorem 1).

Scalar elicitability is governed by level-set convexity under regularity assumptions [14, 18], and finite-valued elicitable properties with tied boundaries correspond to power diagrams [1, 13]. In vector-valued settings, however, convex—even flat affine—level sets do not suffice [5, 11]. Convex analysis characterizes elicitability through the existence of an ambient convex potential whose subgradients induce the level sets [7], leaving open how to test a supplied collection of level sets directly without first constructing a potential.

### 1.1 The Cancellation Picture and Main Results

Think of a wrong report $s \neq \Gamma(p)$ at a distribution $p \in L_{\Gamma(p)}$ as a directed *transfer* (or *move*) that removes one copy of the measure $p$ from report cell $\Gamma(p)$ and deposits it into report cell $s$. Under any eliciting loss $L$, every transfer strictly increases total expected loss. Consequently, no positive mixture of transfers can cancel cell by cell: if the weighted sum of measures entering each report equals the weighted sum leaving it, total expected loss is unchanged, contradicting strict positivity on every move.

This paper develops this cancellation principle into exact geometric equivalences across general and structured regimes, together with a sharp four-outcome obstruction showing why exact finite balance fails on infinite domains.

| Result | Regime | Characterization / Conclusion | Lean 4 Declarations |
|---|---|---|---|
| **Theorem 1** | Arbitrary $(Y,\mathcal{A})$, $P$, $R$ (incl. $R=\mathbb{R}^k$) | Elicitable iff $0 \notin \overline{\operatorname{conv}}\{n_d v_d\}$ in $\ell^1(R\times I)$ for some $(S_r, a_r, n_d)$; reconstructs all eliciting losses | `question_one`, `elicits_iff_separator` ([Proof.lean](Proof.lean)) |
| **Theorem 2** | Finite $P$; arbitrary $(Y,\mathcal{A})$, $R$ | Elicitable iff $0 \notin \operatorname{conv} D$ in event coordinates (no balanced finite trade) | `finite_laws` ([Geometry.lean](Geometry.lean)) |
| **Theorem 3** | Finite transfer rank (e.g., finite $Y, R$) | Elicitable iff $\forall d \in D,\; -d \notin \overline{\operatorname{cone}}\,D$ in event coordinates | `finite_rank`, `finite_alphabets` ([Geometry.lean](Geometry.lean)) |
| **Theorem 4A** | Countable $P$; arbitrary $(Y,\mathcal{A})$, $R$ | Elicitable iff $\forall d \in D,\; -d \notin \overline{\operatorname{cone}}^{\,w} D$ against all integrable arrays $V^R$ | `countable_laws` ([Countable.lean](Countable.lean)) |
| **Theorem 4B** | Open convex mass cone on finite $Y$ (incl. open simplex); arbitrary $R$ | Elicitable iff $\forall d \in D,\; -d \notin \overline{\operatorname{cone}}^{\,w} D$; individual weak witnesses yield one global strict loss | `open_laws`, `open_simplex` ([Continuum.lean](Continuum.lean)) |
| **Theorem 5** | Affine scores on $\mathbb{R}^3$ for $(x + f(z)y, z)$ | Elicitable by arbitrary (possibly discontinuous) affine scores iff $f$ is constant | `Scores.rigid`, `affine_twist_iff` ([Twist.lean](Twist.lean)) |
| **Theorem 6** | Four-outcome simplex and countable interior grid $G$ (masses $\ge 1/20$) | Every finite restriction is elicitable, yet on any $P \supseteq G$ every weak loss ties $(1,0)$ with $(0,0)$ at $(6,5,5,4)/20$ | `finite_vs_all`, `expected_loss_tie`, `reverse_move`, `grid_dichotomy` ([Simplex.lean](Simplex.lean), [Grid.lean](Grid.lean)) |

Two results carry the sharpest mathematical load. First, Theorem 4B removes every auxiliary choice on the open probability simplex of any finite alphabet, even when both the laws and the occupied reports are uncountable and neither $\Gamma$ nor the candidate losses satisfy continuity or boundedness hypotheses. The proof avoids imposing a Lindelöf condition on the weak transfer space by passing from individual directed moves (whose strictness sets need not be open) to strict Jensen gaps of continuous concave Bayes risks on pairs of mass vectors, extracting a countable subcover by second countability, and controlling every active loss row via two-sided coordinate secants.

Second, Theorem 6 sharpens the finite-to-infinite obstruction on four outcomes. For the polynomial property $\Gamma(p) = (x+zy, z)$ in affine simplex coordinates, every finite restriction is strictly elicitable. Strict inelicitation on the full four-outcome simplex already follows by affine transport from Jia's Theorem 2 on the third central moment [11], as detailed in Section 7. Theorem 6 establishes a stronger negative certificate on a countable, nonconvex, empty-interior grid $G$ of interior laws: every weakly truthful real loss—even requiring weak comparisons solely among occupied reports—must tie the correct report $(1,0)$ with $(0,0)$ at $(6,5,5,4)/20$, placing the reversed move in the weakly closed cone.

---

## 2. Formal Setup and Conventions

Let $(Y, \mathcal{A})$ be a measurable space, $P$ a set of probability measures on $(Y, \mathcal{A})$, and $R$ an arbitrary set of reports. Write $V = \mathrm{Tests}(P)$ for the real vector space of measurable functions $g : Y \to \mathbb{R}$ that are $p$-integrable for every $p \in P$.

Following Frongillo and Kash [6, §2.1, Definition 2], equation (1) is read as equality between the entire set of minimizers on the right and the singleton $\{\Gamma(p)\}$ on the left.

**Definition 1 (Elicitation).** A function $L : R \times Y \to \mathbb{R}$ *elicits* $\Gamma : P \to R$ if:
1. $L(r, \cdot) \in V$ for every $r \in R$, and
2. for every $p \in P$, $\{r \in R : \forall s \in R,\; \mathbb{E}_p[L(r, Y)] \le \mathbb{E}_p[L(s, Y)]\} = \{\Gamma(p)\}$.

The property $\Gamma$ is *elicitable* if some $L : R \times Y \to \mathbb{R}$ elicits it.

Set membership $\Gamma(p) \in \operatorname{argmin}$ would make every property weakly elicitable by the zero loss. Requiring singleton equality is equivalent to a strict inequality against every competing report, with no uniform lower bound on the gap.

**Lemma 1 (Strict transfer formulation; `singleton_min_iff`, `elicits_iff_transfers`).** *A loss $L$ with $L(r, \cdot) \in V$ for all $r \in R$ elicits $\Gamma : P \to R$ if and only if $\mathbb{E}_p[L(\Gamma(p), Y)] < \mathbb{E}_p[L(s, Y)]$ for all $p \in P$ and all $s \in R \setminus \{\Gamma(p)\}$.*

No convexity or nonemptiness hypothesis is imposed on $P$, and no topology, $\sigma$-algebra, continuity, or boundedness is imposed on $R$. Empty cells $L_r = \{p \in P : \Gamma(p) = r\} = \emptyset$ are permitted and all candidate reports $s \in R$ participate in (1). Measurability and $P$-integrability of every section $L(r, \cdot)$ ensure that every expectation is a well-defined real number. Optional regularity variants (such as joint measurability, continuity, or convexity in the report) noted at the beginning of [8, §4] are distinct strengthenings.

---

## 3. General Basis-Independent Cancellation Criterion

Fix, before inspecting the cells of $\Gamma$, any algebraic (Hamel) basis $(b_i)_{i \in I}$ of the real vector space $V = \mathrm{Tests}(P)$. For each $p \in P$ and $i \in I$, define the moment coordinate $m_i(p) = \int_Y b_i \, dp$. On a finite discrete outcome space one may take the singleton indicators, so $m_i(p) = p(\{i\})$.

A *panel* $A = (S, a)$ assigns to each report $r \in R$ a finite index set $S_r \subset I$ and a positive integer scale $a_r \in \mathbb{N}_{\ge 1}$ (written as $k_r + 1$ with $k_r \in \mathbb{N}$ in Lean). In the Banach space $\ell^1(R \times I)$, write $e_{r,i}$ for the unit coordinate vector at $(r, i)$, and associate to each $(p, r) \in P \times R$ the finitely supported block

$$B_r(p) = a_r \sum_{i \in S_r} m_i(p)\, e_{r,i} \in \ell^1(R \times I).$$

Let $\mathcal{M}(\Gamma)$ be the set of directed moves $d = (p, r, s)$ with $p \in L_r$ and $s \neq r$, and set $v_d = B_s(p) - B_r(p)$.

**Theorem 1 (General criterion and loss reconstruction; [Proof.lean](Proof.lean)).** *Let $(Y, \mathcal{A})$, $P$, $R$, and an algebraic basis $(b_i)_{i \in I}$ of $V$ be arbitrary.*
1. *A property $\Gamma : P \to R$ is elicitable if and only if there exist a panel $(S_r, a_r)_{r \in R}$ and positive integers $(n_d)_{d \in \mathcal{M}(\Gamma)}$ such that, in the $\ell^1(R \times I)$ norm closure,*
   $$0 \notin \overline{\operatorname{conv}}\bigl\{n_d v_d : d = (p, r, s),\; p \in L_r,\; s \neq r\bigr\}. \tag{2}$$
   *In particular, taking $R = \mathbb{R}^k$ answers [8, §4, Question 1] (`Elicitation.question_one`), and the equivalence holds for every preassigned basis (`elicitable_iff_noCancellation`).*
2. *(`elicits_iff_separator`) A function $L : R \times Y \to \mathbb{R}$ elicits $\Gamma$ if and only if there exist a panel $(S_r, a_r)$ and a continuous linear functional $f \in \ell^1(R \times I)^*$ with $f(v_d) > 0$ for all $d \in \mathcal{M}(\Gamma)$ such that, pointwise for every $r \in R$ and $y \in Y$,*
   $$L(r, y) = a_r \sum_{i \in S_r} f(e_{r,i})\, b_i(y). \tag{3}$$

**Proof.** We first establish a general separation equivalence (`unbalanced_iff`): for any indexed family $(v_d)_{d \in D}$ in a real normed space $E$, there exist positive integers $(n_d)$ with $0 \notin \overline{\operatorname{conv}}\{n_d v_d : d \in D\}$ if and only if there exists $f \in E^*$ with $f(v_d) > 0$ for all $d \in D$. If such an $f$ exists, choose $n_d \in \mathbb{N}_{\ge 1}$ with $n_d f(v_d) \ge 1$; the closed convex half-space $\{x \in E : f(x) \ge 1\}$ contains $\overline{\operatorname{conv}}\{n_d v_d\}$ and misses $0$. Conversely, if $0 \notin \overline{\operatorname{conv}}\{n_d v_d\}$, the geometric Hahn–Banach theorem strictly separates $0$ from this closed convex set, yielding $f \in E^*$ and $u > 0$ with $f(n_d v_d) > u > 0$ for all $d$, hence $f(v_d) > 0$.

*Necessity and representation.* Suppose $L$ elicits $\Gamma$. Because $(b_i)$ is an algebraic basis of $V$, each $L(r, \cdot) \in V$ has a unique finite expansion $L(r, \cdot) = \sum_{i \in S_r} c_{r,i} b_i$. Choose an integer $a_r > \sum_{i \in S_r} |c_{r,i}|$, and extend $c_{r,i} = 0$ outside $S_r$. Then $|c_{r,i} / a_r| \le 1$ uniformly over all $(r, i) \in R \times I$, even when the loss family $(L(r, \cdot))_{r \in R}$ is unbounded. Coordinatewise multiplication by $c_{r,i}/a_r$ followed by $\ell^1$ summation defines a continuous linear functional $f \in \ell^1(R \times I)^*$ satisfying $f(e_{r,i}) = c_{r,i}/a_r$ (`read_axes`, `represent`). By linearity of expectation,

$$f(B_r(p)) = a_r \sum_{i \in S_r} m_i(p) \frac{c_{r,i}}{a_r} = \sum_{i \in S_r} c_{r,i} \int_Y b_i \, dp = \mathbb{E}_p[L(r, Y)],$$

and (3) recovers $L(r, y)$ pointwise on every $y \in Y$ (including outcomes null under all $p \in P$). By Lemma 1, $f(v_d) = \mathbb{E}_p[L(s, Y)] - \mathbb{E}_p[L(r, Y)] > 0$ for every move $d = (p, r, s)$, and `unbalanced_iff` gives (2).

*Sufficiency.* Given $(S_r, a_r, n_d)$ satisfying (2), `unbalanced_iff` produces $f \in \ell^1(R \times I)^*$ with $f(v_d) > 0$ for all $d \in \mathcal{M}(\Gamma)$. Define $L$ by (3). Each $L(r, \cdot)$ is a finite linear combination of basis elements in $V$, hence lies in $V$, and satisfies $\mathbb{E}_p[L(r, Y)] = f(B_r(p))$ (`expect_realize`). Thus $\mathbb{E}_p[L(s, Y)] - \mathbb{E}_p[L(r, Y)] = f(v_d) > 0$ for all moves $d$, so $L$ elicits $\Gamma$ by Lemma 1. ∎

**Remark (Generic strict-system interpretation and cost of generality).** Theorem 1 contains no real hyperplane coefficients, yet its discrete choices $(S_r, a_r, n_d)$ carry real cost: they can encode an entire coordinate support profile and inverse-slack profile across infinitely many reports and moves. For any system of strict linear inequalities on finitely supported blocks, choosing $(S_r, a_r, n_d)$ reduces global feasibility to a compact coefficient cube $[-1, 1]^{R \times I}$ on which every inequality reads finitely many coordinates; compactness reduces global feasibility to finite subsystems, where minimax over the cube and the mixture simplex equates the best minimum scaled margin to the infimal $\ell^1$ norm of a convex mixture of scaled rows. Theorems 2–4B eliminate all auxiliary choices $(S_r, a_r, n_d)$ in their respective regimes.

---

## 4. Event-Coordinate Criteria Without Auxiliary Choices

Write $\mathcal{E} = \mathcal{A}$ for the measurable events of $(Y, \mathcal{A})$. For $p \in P$ and $r \in R$, define the placed measure vector $[p]_r \in \mathbb{R}^{R \times \mathcal{E}}$ by $[p]_r(s, E) = p(E)$ if $s = r$ and $0$ otherwise. Restrict moves to pairs of occupied cells: let $\mathrm{Pair}(\Gamma) = \{(p, q) \in P \times P : \Gamma(p) \neq \Gamma(q)\}$ and define

$$D = \bigl\{[p]_{\Gamma(q)} - [p]_{\Gamma(p)} : (p, q) \in \mathrm{Pair}(\Gamma)\bigr\} \subseteq \mathbb{R}^{R \times \mathcal{E}}.$$

**Lemma 2 (Extending to unused reports; `extend_active`).** *If $g : R \to V$ satisfies $\mathbb{E}_p[g(\Gamma(p))] < \mathbb{E}_p[g(\Gamma(q))]$ for all $p, q \in P$ with $\Gamma(p) \neq \Gamma(q)$, then $\Gamma$ is elicitable.*

**Proof.** If $P = \emptyset$, any loss in $V$ elicits $\Gamma$ vacuously. Otherwise fix $p_0 \in P$ and define $G(r) = g(r)$ for $r \in \Gamma(P)$ and $G(r) = g(\Gamma(p_0)) + \mathbf{1}_Y$ for $r \notin \Gamma(P)$. For every $p \in P$ and unused $s \notin \Gamma(P)$, weak superiority at $p$ against $\Gamma(p_0)$ gives $\mathbb{E}_p[G(\Gamma(p))] \le \mathbb{E}_p[g(\Gamma(p_0))] < \mathbb{E}_p[g(\Gamma(p_0))] + 1 = \mathbb{E}_p[G(s)]$. ∎

**Theorem 2 (Finite law families; `finite_laws`).** *Suppose $P$ is finite, with $(Y, \mathcal{A})$ and $R$ arbitrary. Then*

$$\Gamma \text{ is elicitable} \quad \Longleftrightarrow \quad 0 \notin \operatorname{conv} D. \tag{4}$$

**Proof.** *Necessity* holds for arbitrary $P$ (`Elicitable.noExactBalance`). Suppose $\sum_{j=1}^m \lambda_j ([p_j]_{\Gamma(q_j)} - [p_j]_{\Gamma(p_j)}) = 0$ with $\lambda_j \ge 0$ and $\sum_j \lambda_j = 1$. For each report $r$, equating the $r$-block on every event $E \in \mathcal{A}$ implies equality of the two finite nonnegative measures $\sum_{j : \Gamma(q_j) = r} \lambda_j p_j$ and $\sum_{j : \Gamma(p_j) = r} \lambda_j p_j$. Integrating any $g_r \in V$ against both measures and summing over the finitely many active reports yields $\sum_{j=1}^m \lambda_j (\mathbb{E}_{p_j}[g_{\Gamma(q_j)}] - \mathbb{E}_{p_j}[g_{\Gamma(p_j)}]) = 0$ (`equal_totals`). Under an eliciting loss, every positive-weight term is strictly positive, a contradiction.

*Sufficiency.* Equip $\mathbb{R}^{R \times \mathcal{E}}$ with the product topology. Since $P$ is finite, $D$ is finite (at most $|P|(|P|-1)$ elements), so $\operatorname{conv} D$ is compact and closed. If $0 \notin \operatorname{conv} D$, geometric Hahn–Banach yields a continuous linear functional $f$ on $\mathbb{R}^{R \times \mathcal{E}}$ strictly positive on $D$. Every continuous linear functional on a product space is a finite linear combination of coordinate projections (`read_events`). Replacing the projection at $(r, E)$ by the indicator $\mathbf{1}_E \in V$ in block $r$ produces $g : R \to V$ with $\mathbb{E}_p[g_r] = f([p]_r)$ for all $p, r$. Hence $\mathbb{E}_p[g_{\Gamma(q)}] - \mathbb{E}_p[g_{\Gamma(p)}] = f([p]_{\Gamma(q)} - [p]_{\Gamma(p)}) > 0$ whenever $\Gamma(p) \neq \Gamma(q)$, and Lemma 2 completes the proof. ∎

The necessity step generalizes directly to lexicographic pairs of losses (cf. [4, Theorem 3.7]):

**Proposition 1 (Lexicographic no-trade; `lexicographic`).** *If $g, h : R \to V$ satisfy $\mathbb{E}_p[g(\Gamma(p))] \le \mathbb{E}_p[g(\Gamma(q))]$ for all $p, q \in P$, and $\mathbb{E}_p[h(\Gamma(p))] < \mathbb{E}_p[h(\Gamma(q))]$ whenever $\Gamma(p) \neq \Gamma(q)$ and $\mathbb{E}_p[g(\Gamma(p))] = \mathbb{E}_p[g(\Gamma(q))]$, then $0 \notin \operatorname{conv} D$.*

**Proof.** In any convex combination summing to $0$, `equal_totals` applied to $g$ forces every positive-weight move to satisfy $\mathbb{E}_{p_j}[g(\Gamma(p_j))] = \mathbb{E}_{p_j}[g(\Gamma(q_j))]$. Then every positive-weight move has strictly positive $h$-gap, contradicting `equal_totals` applied to $h$. ∎

**Why exact finite cancellation and uniform margins fail on infinite families.** Consider Bernoulli laws $\mathrm{Bern}(t)$ for $t \in [0, 1]$ and the indicator property $\Gamma(t) = \mathbf{1}_{\{t > 0\}} \in \{0, 1\}$. Every finite restriction is elicitable: pick $c$ strictly between $0$ and the smallest positive parameter (or $c = 1$ if none) and set $L(0, y) = y$, $L(1, y) = c$. Hence $0 \notin \operatorname{conv} D$ on the entire interval $[0, 1]$. Yet for any real loss on $[0, 1]$, the expected gap between reports $0$ and $1$ is affine in $t$, so strict preference for $0$ at $t = 0$ persists on a right neighborhood $(0, \varepsilon)$, contradicting elicitability. In (2), combining the move at $t = 0$ with oppositely directed moves as $t \downarrow 0$ with weights $n_t/(n_0 + n_t)$ and $n_0/(n_0 + n_t)$ drives the mixture norm to zero for every panel and dilation.

Conversely, requiring a uniform undilated margin in (2) would exclude basic elicitable statistics: for the Bernoulli mean $\Gamma(t) = t$ on $[0, 1]$ with $R = \mathbb{R}$, squared loss has expected gap $(s - t)^2$, whose infimum over $s \neq t$ is zero. Two arbitrarily close parameters with opposite transfers preclude a uniform gap for bounded coefficient arrays on a common scale, explaining why (2) requires both per-report scales $a_r$ and per-move dilations $n_d$.

For an indexed family $(v_i)_{i \in I}$ in a topological vector space $E$, write $\operatorname{cone}\{v_i\}$ for the pointed cone of finite nonnegative linear combinations (including $0$), and say $(v_i)$ is *irreversible* if $\forall i \in I,\; -v_i \notin \overline{\operatorname{cone}}\{v_j : j \in I\}$.

**Theorem 3 (Finite transfer rank; `finite_rank`, `finite_alphabets`).** *Keep the product topology on $\mathbb{R}^{R \times \mathcal{E}}$. If $\operatorname{span} D$ is finite-dimensional (in particular, if $Y$ and $R$ are both finite, with $P$ arbitrary), then*

$$\Gamma \text{ is elicitable} \quad \Longleftrightarrow \quad \forall d \in D,\; -d \notin \overline{\operatorname{cone}}\,D. \tag{5}$$

**Proof.** *Necessity.* Suppose $L$ elicits $\Gamma$, with $g_r = L(r, \cdot) \in V$. Define the linear pricing functional on formal combinations of transfers by assigning to $d = [p]_{\Gamma(q)} - [p]_{\Gamma(p)}$ its expected gap $\mathbb{E}_p[g_{\Gamma(q)}] - \mathbb{E}_p[g_{\Gamma(p)}]$. Splitting any real linear dependency $\sum_j a_j d_j = 0$ into positive and negative parts $a_j = a_j^+ - a_j^-$ and swapping the source and target blocks of negative terms reduces the dependency to a nonnegative balance, so `equal_totals` shows that the pricing functional vanishes on every linear relation (`signed_totals`). It therefore factors through a linear map on $\operatorname{span} D$. Because $\operatorname{span} D$ is finite-dimensional, this map is continuous and extends to a continuous linear functional $f$ on $\mathbb{R}^{R \times \mathcal{E}}$ (`price_transfers`). Since $f(d) > 0$ for all $d \in D$, we have $f \ge 0$ on $\overline{\operatorname{cone}}\,D$ and $f(-d) < 0$, so $-d \notin \overline{\operatorname{cone}}\,D$ (`strict_irreversible`).

*Sufficiency.* For each $d \in D$, strict hyperplane separation of $-d$ from the closed pointed cone $\overline{\operatorname{cone}}\,D$ yields a continuous linear functional $f_d$ nonnegative on $D$ with $f_d(d) > 0$. Because $\operatorname{span} D$ is finite-dimensional, the restrictions $\{f_d|_{\operatorname{span} D} : d \in D\}$ are spanned by finitely many of them, say $f_{d_1}, \dots, f_{d_m}$. Their sum $f = \sum_{k=1}^m f_{d_k}$ is continuous and strictly positive on every $d \in D$: if $f(d) = 0$, nonnegativity forces $f_{d_k}(d) = 0$ for all $k$, hence $f_d(d) = 0$, a contradiction (`strict_of_irreversible`). Applying `read_events` and Lemma 2 yields an eliciting loss. ∎

**Remark (Finite-valued properties on convex domains).** Finite transfer rank forces $\Gamma(P)$ to be finite: fixing $p \in P$ and evaluating at event $E = Y$ shows that moves $[p]_s - [p]_{\Gamma(p)}$ for distinct occupied reports $s \neq \Gamma(p)$ are linearly independent. Moreover, under Definition 1, any strictly elicitable finite-valued property on a convex family $P$ is constant: along any segment in $P$, every active expected loss is affine, so each unique minimizer persists on a relatively open subset of the segment, and a connected interval cannot be partitioned into disjoint nonempty open sets. Finite-valued power-diagram characterizations [1, 13] allow ties on shared cell boundaries, a different convention from (1).

---

## 5. Weak-Closure Cone Criteria for Countable Laws and Open Simplices

To treat infinite transfer rank without discrete panels or scales, pair every active transfer $e = (p, q) \in \mathrm{Pair}(\Gamma)$ against every array $g \in V^R$ of $P$-integrable sections via

$$w_e(g) = \mathbb{E}_p[g(\Gamma(q))] - \mathbb{E}_p[g(\Gamma(p))].$$

Write $D_w = \{w_e : e \in \mathrm{Pair}(\Gamma)\} \subseteq \mathbb{R}^{V^R}$, equipped with the product (weak) topology on $\mathbb{R}^{V^R}$, and let $\overline{\operatorname{cone}}^{\,w} D_w$ denote the closure of $\operatorname{cone} D_w$ in this topology. Approximating a vector in $\overline{\operatorname{cone}}^{\,w} D_w$ means matching any finite list of integrable test arrays simultaneously to arbitrary accuracy with finite nonnegative combinations of moves.

Two facts hold for completely arbitrary $(Y, \mathcal{A})$, $P$, and $R$:
1. *Necessity (`Elicitable.irreversible`):* If $L$ elicits $\Gamma$, evaluation at $g = (L(r, \cdot))_{r \in R} \in V^R$ is a continuous coordinate projection on $\mathbb{R}^{V^R}$ strictly positive on $D_w$, so $-w_e \notin \overline{\operatorname{cone}}^{\,w} D_w$ for every $e \in \mathrm{Pair}(\Gamma)$.
2. *Individual exposure (`expose`):* If $-w_e \notin \overline{\operatorname{cone}}^{\,w} D_w$, hyperplane separation yields a continuous functional on $\mathbb{R}^{V^R}$, which reads finitely many coordinates $g^{(1)}, \dots, g^{(m)} \in V^R$. Because $V^R$ is a real vector space, their linear combination is a single array $g \in V^R$ satisfying $w_j(g) \ge 0$ for all $j \in \mathrm{Pair}(\Gamma)$ and $w_e(g) > 0$.

### 5.1 Countable Law Families

**Theorem 4A (Countable laws, arbitrary outcomes and reports; `countable_laws`).** *Let $(Y, \mathcal{A})$ and $R$ be arbitrary, and suppose $P$ is countable. Then*

$$\Gamma \text{ is elicitable} \quad \Longleftrightarrow \quad \forall e \in \mathrm{Pair}(\Gamma),\; -w_e \notin \overline{\operatorname{cone}}^{\,w} D_w. \tag{6}$$

**Proof.** Necessity holds for all $P$. For sufficiency, if $\mathrm{Pair}(\Gamma) = \emptyset$ then the zero loss elicits $\Gamma$ via Lemma 2. Otherwise, $\mathrm{Pair}(\Gamma)$ is nonempty and countable; enumerate it as $(e_n)_{n \in \mathbb{N}}$ (allowing repetition). Applying `expose` to each $e_n$ yields arrays $g^n \in V^R$ with $w_j(g^n) \ge 0$ for all $j$ and $w_{e_n}(g^n) > 0$.

Enumerate $P \times P$ as $(p_j, q_j)_{j \in \mathbb{N}}$, and define the $L^1$ matrix and diagonal weights (`damp`, `positive_sum`)

$$M_{jn} = \int_Y \bigl|g^n_{\Gamma(q_j)}(y)\bigr|\, dp_j(y), \qquad w_n = \frac{2^{-n}}{1 + \sum_{j=0}^n M_{jn}} > 0.$$

For every $j \in \mathbb{N}$ and every $n \ge j$, we have $w_n M_{jn} \le 2^{-n}$, so $\sum_{n=0}^\infty w_n M_{jn} < \infty$. For each occupied report $r \in \Gamma(P)$, define $G_r(y) = \sum_{n=0}^\infty w_n g^n_r(y)$ (assigning $0$ wherever the real series diverges), and set $G_r = 0$ for $r \notin \Gamma(P)$. Each $G_r$ is measurable. By Tonelli's theorem and dominated convergence (`integrate_series`), for every $p, q \in P$, $G_{\Gamma(q)}$ is $p$-integrable and $\mathbb{E}_p[G_{\Gamma(q)}] = \sum_{n=0}^\infty w_n \mathbb{E}_p[g^n_{\Gamma(q)}]$. Therefore, for every move $e = (p, q) \in \mathrm{Pair}(\Gamma)$, the expected gap $\mathbb{E}_p[G_{\Gamma(q)}] - \mathbb{E}_p[G_{\Gamma(p)}] = \sum_{n=0}^\infty w_n w_e(g^n)$ is a convergent sum of nonnegative terms containing at least one strictly positive term (`combine_witnesses`). Applying Lemma 2 completes the proof. ∎

Compared with Rokhlin's Kreps–Yan separation theorem [16, Theorem 1] and Jouini–Napp–Schachermayer [12], which sum norm-normalized separators under a weak Lindelöf hypothesis, Theorem 4A uses diagonal $L^1$ damping to recover actual measurable functions integrable under every law in $P$ without any common norm on $V$.

### 5.2 Uncountable Laws and Reports on Open Simplices

Let $Y$ be a finite nonempty alphabet with all singletons measurable. Identify each $p \in P$ with its mass vector $p \in \mathbb{R}^Y$, $p(i) = p(\{i\})$, and define the positive *mass cone* $C = \{a p : p \in P,\; a > 0\} \subseteq \mathbb{R}^Y$. For the entire open probability simplex $P = \{p : \forall i \in Y,\; p(\{i\}) > 0\}$, we have $C = (0, \infty)^Y$ (`interior_massCone`), which is open and convex in $\mathbb{R}^Y$.

**Theorem 4B (Uncountable laws and reports on open mass cones; `open_laws`, `open_simplex`).** *Let $Y$ be a finite nonempty alphabet with measurable singletons, and let $R$ be an arbitrary report set. If the mass cone $C \subseteq \mathbb{R}^Y$ is open and convex—in particular, if $P$ is the full open probability simplex on $Y$—then equivalence (6) holds:*

$$\Gamma \text{ is elicitable} \quad \Longleftrightarrow \quad \forall e \in \mathrm{Pair}(\Gamma),\; -w_e \notin \overline{\operatorname{cone}}^{\,w} D_w.$$

*Equivalently, if every individual wrong report can be made strictly worse by some weakly truthful real loss, then a single real loss makes every wrong report strictly worse simultaneously.*

**Proof.** Necessity holds for every $P$. Assume the right-hand side of (6); if $\mathrm{Pair}(\Gamma) = \emptyset$, Lemma 2 yields elicitation immediately. Call an array $g \in V^R$ a *witness* if $w_j(g) \ge 0$ for all $j \in \mathrm{Pair}(\Gamma)$. For each witness $g$, define its homogeneous Bayes risk on $C$ by $F_g(x) = \inf_{q \in P} (x \cdot g_{\Gamma(q)})$ for $x \in C$. If $x = a p$ with $p \in P$ and $a > 0$, weak truthfulness gives $F_g(a p) = a p \cdot g_{\Gamma(p)}$: the infimum is finite, attained, and attained at an index $\Gamma(p)$ depending only on $x$, not on $g$ (`scaled`, `attained`). Because $F_g$ is a pointwise infimum of linear functions on the open convex set $C$, it is concave and therefore continuous on $C$ (`continuousRisk`).

*Step 1: Countable coverage via strict Jensen gaps.* One cannot simply extract a countable subcover from the sets $\{(p, q) : w_{(p,q)}(g) > 0\}$, because these need not be open when $\Gamma$ is discontinuous or $g$ has ties. (For instance, on $t \in (-1, 1)$ with identity report, take the two supporting lines of $-|t|$, assigning the left line at $t = 0$: for $p > 0$, rival $0$ incurs a strict gap while every rival $q > 0$ ties.) Instead, for each witness $g$, define

$$U_g = \bigl\{(x, y) \in C \times C : F_g(x) + F_g(y) < F_g(x + y)\bigr\}.$$

Since $C$ is convex and closed under positive scaling, $x + y = 2(\frac{1}{2}x + \frac{1}{2}y) \in C$ (`addCone`), so continuity of $F_g$ on $C$ makes $U_g$ open in $C \times C$.

Every $(p, q) \in \mathrm{Pair}(\Gamma)$ lies in $U_g$ for some witness $g$ (`bend`): since $p + q \in C$, there is $r \in P$ such that $F_g(p + q) = (p + q) \cdot g_{\Gamma(r)}$ for every witness $g$. Because $\Gamma(p) \neq \Gamma(q)$, at least one of $\Gamma(p)$ or $\Gamma(q)$ differs from $\Gamma(r)$. Exposing that move via `expose` gives a witness $g$ for which one of $p \cdot g_{\Gamma(p)} \le p \cdot g_{\Gamma(r)}$ and $q \cdot g_{\Gamma(q)} \le q \cdot g_{\Gamma(r)}$ is strict, so $F_g(p) + F_g(q) < (p + q) \cdot g_{\Gamma(r)} = F_g(p + q)$, i.e. $(p, q) \in U_g$. (Compare the midpoint strict-concavity argument for a pre-existing strict loss in [6, Lemma 8] and [11, Lemma 5]; here the witness is selected per pair.)

Conversely, if $(p, q) \in U_g$, then comparing $F_g(p + q)$ against report $\Gamma(q)$ gives $F_g(p) + F_g(q) < F_g(p + q) \le p \cdot g_{\Gamma(q)} + F_g(q)$, so $w_{(p,q)}(g) > 0$. Because $C \times C \subseteq \mathbb{R}^Y \times \mathbb{R}^Y$ is second-countable, the union $\bigcup_g U_g$ equals the union of a countable subfamily $(U_{g^n})_{n \in \mathbb{N}}$ (`cover`). Thus every move $e \in \mathrm{Pair}(\Gamma)$ satisfies $w_e(g^n) > 0$ for some $n \in \mathbb{N}$.

*Step 2: Controlling an uncountable family of loss rows by two-sided secants.* Since $C$ is open in $\mathbb{R}^Y$, it is locally compact and $\sigma$-compact; let $(K_j)_{j \in \mathbb{N}}$ be a countable compact exhaustion of $C$. Choose finite bounds $M_{jn} \ge \sup_{x \in K_j} |F_n(x)|$ for $F_n = F_{g^n}$. Applying `damp` yields positive weights $(w_n)_{n \in \mathbb{N}}$ such that $\sum_{n=0}^\infty w_n F_n(x)$ converges absolutely at every $x \in C$ (`weight`).

Now fix any $p \in P$ and any outcome $i \in Y$. Because $C$ is open and $p \in C$, there exists $t > 0$ such that $p \pm t e_i \in C$ (where $t$ may depend on $p$ and $i$). Since $x \mapsto x \cdot g^n_{\Gamma(p)}$ majorizes $F_n$ on $C$ and touches $F_n$ at $p$, evaluating at $p \pm t e_i$ gives the two-sided secant sandwich

$$\frac{F_n(p + t e_i) - F_n(p)}{t} \;\le\; g^n_{\Gamma(p)}(i) \;\le\; \frac{F_n(p) - F_n(p - t e_i)}{t} \qquad \text{for all } n \in \mathbb{N}.$$

Multiplying by $w_n > 0$, both bounding series converge absolutely, so $\sum_{n=0}^\infty w_n g^n_{\Gamma(p)}(i)$ converges absolutely (`sandwich`, `row`). Define $G_r(i) = \sum_{n=0}^\infty w_n g^n_r(i)$ for $r \in \Gamma(P)$ and $0$ otherwise. Because $Y$ is finite, each $G_r$ is measurable and integrable, and expectation commutes with summation (`realize`). By `combine_witnesses` and Lemma 2, $G$ extends to an eliciting loss for $\Gamma$. ∎

**Remark (Boundary of the closed simplex).** Theorem 4B uses openness of $C$ twice: for continuity of concave Bayes risks on $C$ and for two-sided perturbations $p \pm t e_i \in C$. At boundary points of the closed simplex, two-sided secants are unavailable. Consequently, whether equivalence (6) holds on the full closed finite-alphabet simplex is outside Theorem 4B; it is resolved in the companion paper [17], which shows that (6) fails on the closed nine-outcome simplex while holding on the closed three-outcome simplex.

---

## 6. Rigidity of Twisted Flats Without Smoothness

In COLT 2015, Frongillo and Kash [5, §5.3, Example 1, p. 12] introduced the twisted-flat property on $T = \mathbb{R}^3$, $R = \mathbb{R}^2$:

$$\Gamma(x, y, z) = \bigl(x + f(z)y,\; z\bigr).$$

They showed that for nonconstant differentiable $f$, $\Gamma$ has affine level sets yet is not elicitable, qualifying the negative conclusion by "at least not by any twice differentiable score." We remove all regularity assumptions on both $f$ and the score.

To match the maximization convention of [5], write an affine-in-type score family $s = (A, B, C, D)$ as $s(a, z;\, x, y, w) = A(a, z)x + B(a, z)y + C(a, z)w + D(a, z)$, where $A, B, C, D : \mathbb{R}^2 \to \mathbb{R}$ are completely arbitrary (possibly discontinuous) functions of the report $(a, z)$. Say $f : \mathbb{R} \to \mathbb{R}$ is *affine-elicitable* (`AffineElicitable`) if some $s$ satisfies $s(b, w;\, x, y, z) < s(x + f(z)y, z;\, x, y, z)$ whenever $(x + f(z)y, z) \neq (b, w)$.

**Elementary full-line shortcut.** On the entire space $T = \mathbb{R}^3$, along the complete fiber line $(a - f(z)y, y, z)$ ($y \in \mathbb{R}$), the truthful score minus any rival score is affine in $y$ and nonnegative for all $y \in \mathbb{R}$, so its $y$-slope vanishes: $B(b, w) - f(z) A(b, w) = B(a, z) - f(z) A(a, z)$ for all reports $(b, w)$. If $f(z_1) \neq f(z_2)$, subtracting the identities at $z_1$ and $z_2$ forces both $A$ and $B$ to be independent of the report, contradicting strict separation along $x$ at fixed height.

**Bounded-fiber local proof.** The full-line argument fails on a bounded domain such as a probability simplex. Write $G(a, z) = s(a, z;\, a, 0, z)$, $T(a, z) = B(a, z) - f(z) A(a, z)$, and $J(z) = G(1, z) + G(-1, z) - 2G(0, z)$. Say $s$ *supports* $f$ on $X \times Z$ (`SupportsOn`) if $s(b, w;\, a - f(z)y, y, z) \le s(a, z;\, a - f(z)y, y, z)$ for all $a, b, y \in X$ and $z, w \in Z$.

**Lemma 3 (Midpoint bisection; `freeze`).** *Let $X \subseteq \mathbb{R}$ be closed under midpoints $(u + v)/2$, let $l, u \in X$ with $l \le u$, and let $g, h : \mathbb{R} \to \mathbb{R}$ satisfy $|g(v) - g(u')| \le (v - u')(h(v) - h(u'))$ for all $u', v \in X$ with $u' \le v$. Then $g(u) = g(l)$.*

**Proof.** By induction on $n \in \mathbb{N}$, repeated midpoint bisection and the triangle inequality give $2^n |g(v) - g(u')| \le (v - u')(h(v) - h(u'))$ for all $u' \le v$ in $X$, because the right-hand differences telescope with a factor of $1/2$ at each halving. Letting $n \to \infty$ forces $|g(u) - g(l)| = 0$. ∎

**Lemma 4 (Three-comparison slope bound and vertical estimate; `bound`, `vertical`).** *Suppose $s$ supports $f$ on $X \times Z$ with $\{-1, 0, 1\} \subseteq X$.*
1. *For all $a, b \in X$ and $z, w \in Z$, writing subscripts $i = (a, z)$ and $j = (b, w)$,*
   $$\bigl|T_j - T_i + A_j(f(w) - f(z))\bigr| \le (b - a)(A_j - A_i) + (w - z)(C_j - C_i). \tag{7}$$
2. *If $X$ is also closed under midpoints, then $T(1, z) = T(-1, z)$ for every $z \in Z$ (`tilt_eq`), and setting $H(z) = C(1, z) + C(-1, z)$, for all $z, w \in Z$,*
   $$\bigl|(A(1, w) - A(-1, w))\,(f(w) - f(z))\bigr| \le (w - z)\bigl(H(w) - H(z)\bigr). \tag{8}$$

**Proof.** For (1), combine the weak comparisons $s(b, w;\, a - f(z)y, y, z) \le s(a, z;\, a - f(z)y, y, z)$ at $y = \pm 1$ with the reverse comparison $s(a, z;\, b, 0, w) \le s(b, w;\, b, 0, w)$ at $y = 0$, eliminating $D_j - D_i$. For (2), setting $z = w$ in (7) gives $|T(b, z) - T(a, z)| \le (b - a)(A(b, z) - A(a, z))$, so Lemma 3 on $[-1, 1] \cap X$ yields $T(1, z) = T(-1, z)$. Applying (7) vertically at $a = b = 1$ and $a = b = -1$ and subtracting the expressions inside the absolute values yields (8). ∎

**Remark (Relation to Jia's dual-graph estimate).** Estimate (7) matches the first inequality in Jia [11, Lemma 7, eq. (15)] in our coordinates at unit radius: writing $M(t)$ for Jia's fiber map $A(t)$ to avoid collision with our score coefficient $A$, substituting $t = (a, z)$, $t' = (b, w)$, $\Delta p = (\Delta A, \Delta C)$, $\Delta q = \Delta B$, $M(t)s = (-f(z)s, 0)$, and $\delta = 1$ yields $|\Delta B - f(z)\Delta A| \le (b - a)\Delta A + (w - z)\Delta C$, since $T_j - T_i + A_j(f(w) - f(z)) = \Delta B - f(z)\Delta A$. Whereas [11] derives differentiability of a dual graph on an open convex domain under strict elicitability, Lemmas 3 and 4 require only weak truthfulness on any midpoint-closed mesh and avoid differentiation altogether.

**Theorem 5 (Local and global rigidity of twisted flats; `Scores.rigid`, `affine_twist_iff`).**
1. *Local rigidity:* Suppose $s$ supports $f$ on $[-1, 1] \times (l, u)$ and satisfies the two strict comparisons $s(0, z;\, \pm 1, 0, z) < s(\pm 1, z;\, \pm 1, 0, z)$ for every $z \in (l, u)$. Then $f$ is constant on $(l, u)$.
2. *Global characterization:* For every function $f : \mathbb{R} \to \mathbb{R}$, $f$ is affine-elicitable on $\mathbb{R}^3$ if and only if $f$ is constant.

**Proof.** For (1), weak truthfulness at $(0, 0, z)$ against reports $(\pm 1, z)$ gives $G(\pm 1, z) \mp A(\pm 1, z) \le G(0, z)$ (`supports_G`), so $J(z) \le A(1, z) - A(-1, z)$ (`gap_le`). The two strict comparisons at $y = 0$ give $J(z) > 0$ on $(l, u)$ (`gap_pos`). For each fixed $a \in [-1, 1]$, $z \mapsto G(a, z)$ is a supremum of affine functions, hence convex and continuous on $(l, u)$ (`convex_G`), so $J$ is continuous on $(l, u)$. On any compact subinterval $[x, y] \subseteq (l, u)$, $J$ attains a minimum $d > 0$. Then $A(1, w) - A(-1, w) \ge d > 0$ on $[x, y]$, so (8) yields $|d f(w) - d f(z)| \le (w - z)(H(w) - H(z))$, and Lemma 3 applied to $d f$ forces $f(y) = f(x)$ (`freeze_twist`).

For (2), necessity follows from (1) on any open interval containing $0$ and $z$. Conversely, if $f(z) \equiv c$, the quadratic score $s(a, z;\, x, y, w) = 2a(x + cy) + 2zw - a^2 - z^2$ has expected gap $(x + cy - b)^2 + (z - w)^2 > 0$ whenever $(x + cy, z) \neq (b, w)$. ∎

---

## 7. Sharp Finite-to-Countable Separation on Four Outcomes

On the probability simplex $\Delta_4 = \mathrm{ProbabilityMeasure}(\{0, 1, 2, 3\})$, introduce the affine coordinates

$$x = 20 p(\{0\}) - 5, \qquad y = 20 p(\{1\}) - 5, \qquad z = 20 p(\{2\}) - 5,$$

so that $p(\{0\}) = (x+5)/20$, $p(\{1\}) = (y+5)/20$, $p(\{2\}) = (z+5)/20$, and $p(\{3\}) = (5 - x - y - z)/20$. Define the polynomial property $\Gamma(p) = (x + z y,\; z) \in \mathbb{R}^2$. Its cell at $(a, t)$ is the intersection of $\Delta_4$ with the two affine equations $x + t y = a$ and $z = t$ (`twisted_cell`). Because $x, y, z$ are expectations of $X_i = 20\mathbf{1}_{\{i\}} - 5$, $\Gamma$ is identifiable via $X_0 + t X_1 - a$ and $X_2 - t$.

Define the countable rational interior grid (`grid` in [Grid.lean](Grid.lean)):

$$G = \Bigl\{p \in \Delta_4 : (x(p), y(p), z(p)) = (a - zy,\; y,\; z) \text{ for some } a, z, y \in \mathbb{Q} \cap [-1, 1]\Bigr\}.$$

For every $p \in G$, $|x| = |a - zy| \le 2$ and $|y|, |z| \le 1$, so all four singleton probabilities satisfy $p(\{i\}) \ge 1/20$ (`grid_interior`). (In fact the sharp lower bound on $G$ is $3/20$: $5 + a - zy \ge 3$, $5 + y \ge 4$, $5 + z \ge 4$, and $5 - x - y - z = 4 - a + (1-y)(1-z) \ge 3$, attained at $a = y = z = 1$.)

**Theorem 6 (Sharp finite-to-countable separation and forced tie; [Simplex.lean](Simplex.lean), [Grid.lean](Grid.lean)).** *Let $\Gamma(p) = (x + zy, z)$ on $\Delta_4$.*
1. *Every finite restriction is elicitable (`no_finite_trade`, `finite_vs_all`):* For every finite $P \subseteq \Delta_4$, $\Gamma|_P$ is strictly elicitable. Equivalently, $0 \notin \operatorname{conv} D$ holds on the entire simplex $\Delta_4$ (and for $(x + f(z)y, z)$ with arbitrary $f$).
2. *Full-simplex rigidity (`simplex_rigid`, `full_simplex`):* If $f : \mathbb{R} \to \mathbb{R}$ satisfies $|f(z)| \le 1$ on $(-1, 1)$ and $(x + f(z)y, z)$ is elicitable on $\Delta_4$, then $f$ is constant on $(-1, 1)$. In particular, $\Gamma$ is not elicitable on $\Delta_4$.
3. *Prescribed tie for every weak loss on any family containing $G$ (`expected_loss_tie`):* For every $P \subseteq \Delta_4$ with $G \subseteq P$, let $p^* \in P$ be the interior law with $(x, y, z) = (1, 0, 0)$, i.e. $p^* = (6, 5, 5, 4)/20$ and $\Gamma(p^*) = (1, 0)$. For every real loss $L : \mathbb{R}^2 \times \{0, 1, 2, 3\} \to \mathbb{R}$ that is weakly truthful among occupied reports on $P$ ($\mathbb{E}_u[L(\Gamma(u), Y)] \le \mathbb{E}_u[L(\Gamma(v), Y)]$ for all $u, v \in P$),
   $$\mathbb{E}_{p^*}[L((1, 0), Y)] = \mathbb{E}_{p^*}[L((0, 0), Y)].$$
4. *Explicit reversible move and grid dichotomy (`reverse_move`, `grid_dichotomy`, `grid_infinite`):* For every $P \supseteq G$, the transfer $e^* = (p^*, q^*)$ from $\Gamma(p^*) = (1, 0)$ to $\Gamma(q^*) = (0, 0)$ satisfies $-w_{e^*} \in \overline{\operatorname{cone}}^{\,w} D_w$. The grid $G$ is countably infinite, every finite subset of $G$ is strictly elicitable, $0 \notin \operatorname{conv} D$ on $G$, and $\Gamma|_G$ is not elicitable.

**Proof.** *Part 1.* Apply Proposition 1 with $g((a, t)) = t^2 - 2t X_2$ and $h((a, t)) = a^2 - 2a(X_0 + f(t) X_1)$. The first expected gap is $(t_q - t_p)^2 \ge 0$, vanishing iff $t_q = t_p$, in which case the second expected gap is $(a_q - a_p)^2 > 0$. Thus $0 \notin \operatorname{conv} D$ on every $P \subseteq \Delta_4$, and Theorem 2 gives strict elicitability of every finite restriction.

*Part 2.* Any loss $L : \mathbb{R}^2 \times \{0, 1, 2, 3\} \to \mathbb{R}$ induces an affine score $s = \mathrm{fromLoss}(L)$ satisfying $s(a, z;\, x(p), y(p), z(p)) = -\mathbb{E}_p[L((a, z), Y)]$ (`fromLoss_eval`), with $A = (L_3 - L_0)/20$, $B = (L_3 - L_1)/20$, $C = (L_3 - L_2)/20$, and $D = -(L_0 + L_1 + L_2 + L_3)/4$. For $a, y \in [-1, 1]$ and $z \in (-1, 1)$ with $|f(z)| \le 1$, $(a - f(z)y, y, z)$ lies in $|x| \le 2, |y| \le 1, |z| \le 1$, which maps into $\Delta_4$ (`in_simplex`). Theorem 5(1) forces $f$ constant on $(-1, 1)$.

*Part 3.* Let $L$ be weakly truthful among occupied reports on $P \supseteq G$, and set $s = \mathrm{fromLoss}(L)$. Then $s$ supports $\mathrm{id}$ on $X \times X$, where $X = \mathbb{Q} \cap [-1, 1]$ is midpoint-closed and contains $\{-1, 0, 1\}$. We prove $s(1, 0;\, 1, 0, 0) \le s(0, 0;\, 1, 0, 0)$ (`Scores.forced_tie`); combined with the opposite weak inequality at $p^*$, this forces equality.

Suppose for contradiction that $s(0, 0;\, 1, 0, 0) < s(1, 0;\, 1, 0, 0)$. Adding the weak inequality $s(0, 0;\, -1, 0, 0) \le s(-1, 0;\, -1, 0, 0)$ gives $J(0) = G(1, 0) + G(-1, 0) - 2G(0, 0) > 0$. Using the supporting lines $G(\pm 1, z) \ge G(\pm 1, 0) + C(\pm 1, 0)z$ at height $0$ and the chord $G(0, z) \le (1 - z) G(0, 0) + z G(0, 1)$ on $X \cap [0, 1]$ (obtained by combining the supporting bounds at $0$ and $1$ with weights $1 - z$ and $z$) gives

$$J(z) \ge J(0) + k z, \qquad k = C(1, 0) + C(-1, 0) - 2\bigl(G(0, 1) - G(0, 0)\bigr).$$

Pick $n \in \mathbb{N}$ large enough that $u = 2^{-n} \in X \cap (0, 1]$ satisfies $|k| u < J(0)/2$. Then $J(z) \ge J(0)/2 > 0$ on the midpoint-closed set $W = X \cap [0, u]$. For all $z \le w$ in $W$, `gap_le` gives $A(1, w) - A(-1, w) \ge J(0)/2$, so Lemma 4(2) and Lemma 3 on $W$ force $u = 0$, a contradiction.

*Part 4.* If $-w_{e^*} \notin \overline{\operatorname{cone}}^{\,w} D_w$, then `expose` produces a weakly truthful array $g \in V^R$ with $w_{e^*}(g) > 0$, contradicting Part 3. The dichotomy on $G$ follows from Parts 1 and 4 together with countability of $G$ (`grid_countable`); since every finite subset of $G$ is elicitable while $G$ is not, $G$ is infinite (`grid_infinite`). ∎

**Priority note on full-simplex inelicitation (Jia, 2026).** As shown in [11], Theorem 2 of Jia already implies Part 2 of Theorem 6 for $f = \mathrm{id}$ on $\Delta_4$ (and on every open convex neighborhood of the uniform law). Take outcomes $u \in \{-2, -1, 1, 2\}$ with raw moments $m_j = \mathbb{E}[u^j]$, and set

$$x = m_3, \qquad y = -3\bigl(m_2 - \tfrac{5}{2}\bigr), \qquad z = m_1, \qquad a = x + zy.$$

By Vandermonde invertibility, $(m_1, m_2, m_3)$ are affine coordinates on the simplex mapping the uniform law to $(0, 0, 0)$, so on a sufficiently small open convex neighborhood $U$ of the uniform law, $(x+5, y+5, z+5, 5-x-y-z)/20$ are strictly positive probabilities. Any real loss strictly eliciting $(a, z)$ on $U$ has affine expectation $h_r(m_1, m_2, m_3)$ at report $r$, realized on $\{-2, -1, 1, 2\}$ by $u \mapsto h_r(u, u^2, u^3)$. Because $(a, z)$ is identifiable via $u^3 - 3t(u^2 - 5/2) - b$ and $u - t$, and the third central moment satisfies

$$\mu_3 = m_3 - 3 m_1 m_2 + 2 m_1^3 = a - \tfrac{15}{2} z + 2 z^3,$$

strict elicitability of $(a, z)$ on $U$ would give a two-dimensional identifiable indirect elicitation of $\mu_3$, contradicting Jia's Theorem 2 at $n = 3$.

Parts 3 and 4 go beyond [11]: Jia's theorem assumes an open convex domain and a unique optimal report at every law, whereas Theorem 6(3)–(4) operates on the countable, nonconvex, empty-interior grid $G$ and forces a specified tie for every weakly truthful real loss. Part 4 invokes the necessity direction of (6) by duality without constructing a common approximating sequence for $-w_{e^*}$; Theorem 4A guarantees that absence of all such weak-cone obstructions on $G$ would suffice for elicitability.

---

## 8. Limitations, Scope, and Formal Verification

### 8.1 Limitations and Open Boundaries

1. **Discrete choices in Theorem 1.** For completely general uncountable spaces, equation (2) requires choosing a panel $(S_r, a_r)$ and move dilations $n_d$; it is a geometric characterization rather than a finite decision procedure. Only the finite-law, finite-outcome case of Theorem 2 reduces immediately to a finite linear program.
2. **Closed-simplex boundary.** Theorem 4B requires openness of the positive mass cone $C \subseteq \mathbb{R}^Y$ for continuity of concave Bayes risks and two-sided coordinate secants. The closed finite-alphabet simplex is outside Theorem 4B and is resolved in the companion paper [17].
3. **Dual closure without explicit sequence.** In Theorem 6(4), membership $-w_{e^*} \in \overline{\operatorname{cone}}^{\,w} D_w$ is proved by duality via `expose`; for each finite list of test arrays and tolerance $\varepsilon > 0$ there is a finite nonnegative combination approximating $-w_{e^*}$, with no single common approximating sequence constructed.
4. **Formalized vs. prose-only material.** All six numbered theorems and the auxiliary statements in Section 1.1 are formally verified in Lean 4. The Bernoulli illustrations in Section 4, the finite-valued constancy remark, the compact-cube minimax interpretation in Section 3, the full-line shortcut in Section 6, the affine transport from Jia's Theorem 2, the identification formulas, and the sharp $3/20$ tightening of the $1/20$ grid mass bound are mathematical explanations outside the Lean statements.

### 8.2 Lean 4 Formalization and Audit

All eight local modules compile from source under Lean 4.33.0 with Mathlib `v4.33.0` (`db584cd6d46c92f209a44c0f1c829460d327499d`) and kernel trust level `--trust=0`. Running `./run.sh` builds every local module with `--trust=0` and executes [Audit.lean](Audit.lean), which scans all eight source files for forbidden tokens (`sorry`, `admit`, `native_decide`) and walks every constant in every local module—including private and generated declarations—checking for custom axioms and verifying that transitive axiom dependencies lie strictly within Lean's three standard classical axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Module | Declarations | Theorem constants | Source theorems (pub + priv) | Custom axioms |
|---|---:|---:|---:|---:|
| [Statement.lean](Statement.lean) | 52 | 11 | $0 + 0$ | 0 |
| [Proof.lean](Proof.lean) | 21 | 19 | $9 + 1$ | 0 |
| [Geometry.lean](Geometry.lean) | 35 | 26 | $7 + 9$ | 0 |
| [Countable.lean](Countable.lean) | 12 | 11 | $6 + 3$ | 0 |
| [Continuum.lean](Continuum.lean) | 24 | 19 | $3 + 14$ | 0 |
| [Twist.lean](Twist.lean) | 46 | 21 | $3 + 13$ | 0 |
| [Simplex.lean](Simplex.lean) | 35 | 28 | $8 + 2$ | 0 |
| [Grid.lean](Grid.lean) | 17 | 14 | $6 + 6$ | 0 |
| **Total (8 modules)** | **242** | **149** | **$42 + 48 = 90$** | **0** |

---

## References

1. S. Borgwardt and R. M. Frongillo. Power diagram detection with applications to information elicitation. *Journal of Optimization Theory and Applications*, 181(1):184–196, 2019. [doi:10.1007/s10957-018-1442-y](https://doi.org/10.1007/s10957-018-1442-y).
2. M. D. Fajardo, M. A. Goberna, M. M. L. Rodríguez, and J. Vicente-Pérez. *Even Convexity and Optimization: Handling Strict Inequalities*. Springer, 2020. [doi:10.1007/978-3-030-53456-1](https://doi.org/10.1007/978-3-030-53456-1).
3. J. Finocchiaro and R. Frongillo. Convex elicitation of continuous real properties. In *Advances in Neural Information Processing Systems 31 (NeurIPS)*, pages 10425–10434, 2018. [PDF](https://proceedings.neurips.cc/paper_files/paper/2018/file/e9510081ac30ffa83f10b68cde1cac07-Paper.pdf).
4. T. Fissler and Y. Hoga. Backtesting systemic risk forecasts using multi-objective elicitability. *Journal of Business & Economic Statistics*, 42(2):485–498, 2024. Preprint: [arXiv:2104.10673](https://arxiv.org/abs/2104.10673).
5. R. Frongillo and I. A. Kash. Vector-valued property elicitation. In *Proceedings of the 28th Conference on Learning Theory (COLT)*, PMLR 40:710–727, 2015. [PDF](https://proceedings.mlr.press/v40/Frongillo15.pdf).
6. R. M. Frongillo and I. A. Kash. Elicitation complexity of statistical properties. *Biometrika*, 108(4):857–879, 2021. Preprint: [arXiv:1506.07212](https://arxiv.org/abs/1506.07212).
7. R. M. Frongillo and I. A. Kash. General truthfulness characterizations via convex analysis. *Games and Economic Behavior*, 130:636–662, 2021. Preprint: [arXiv:1211.3043](https://arxiv.org/abs/1211.3043).
8. R. Frongillo, I. A. Kash, and S. Becker. Open problem: Property elicitation and elicitation complexity. In *Proceedings of the 29th Conference on Learning Theory (COLT)*, PMLR 49:1655–1658, 2016. [PDF](https://proceedings.mlr.press/v49/frongillo16.pdf).
9. R. Frongillo and B. Waggoner. Recent trends in information elicitation. *ACM SIGecom Exchanges*, 22(1):122–134, 2024. [PDF](https://sigecom.org/exchanges/volume_22/1/FRONGILLO.pdf).
10. M. A. Goberna and M. M. L. Rodríguez. Analyzing linear systems containing strict inequalities via evenly convex hulls. *European Journal of Operational Research*, 169(3):1079–1095, 2006. [ScienceDirect](https://www.sciencedirect.com/science/article/abs/pii/S0377221705002754).
11. J. Jia. An unbounded gap between identification and identifiable elicitation: Central moments. Preprint, [arXiv:2610.24009v1](https://arxiv.org/abs/2610.24009), 2026.
12. E. Jouini, C. Napp, and W. Schachermayer. Arbitrage and state price deflators in a general intertemporal framework. *Journal of Mathematical Economics*, 41(6):722–734, 2005. [ScienceDirect](https://www.sciencedirect.com/science/article/abs/pii/S0304406804000849).
13. N. S. Lambert. Elicitation and evaluation of statistical forecasts. Working paper, Stanford Graduate School of Business, 2019. [PDF](https://ai.stanford.edu/~nlambert/papers/elicitation_statistical_forecasts.pdf).
14. N. S. Lambert, D. M. Pennock, and Y. Shoham. Eliciting properties of probability distributions. In *Proceedings of the 9th ACM Conference on Electronic Commerce (EC)*, pages 129–138, 2008. [PDF](https://ai.stanford.edu/~nlambert/papers/Lambert_Pennock_Shoham_(EC_2008).pdf).
15. R. T. Rockafellar. Characterization of the subdifferentials of convex functions. *Pacific Journal of Mathematics*, 17(3):497–510, 1966. [doi:10.2140/pjm.1966.17.497](https://doi.org/10.2140/pjm.1966.17.497).
16. D. B. Rokhlin. The Kreps–Yan theorem for $L^\infty$. *International Journal of Mathematics and Mathematical Sciences*, 2005(17):2749–2756, 2005. Preprint: [arXiv:math/0412551](https://arxiv.org/abs/math/0412551).
17. Seinari Research. When does cancellation characterize property elicitation? Companion manuscript in this repository ([`../../elicitation/01-universal-elicitation/`](../../elicitation/01-universal-elicitation/)), December 2026.
18. I. Steinwart, C. Pasin, R. C. Williamson, and S. Zhang. Elicitation and identification of properties. In *Proceedings of the 27th Conference on Learning Theory (COLT)*, PMLR 35:482–526, 2014. [PDF](https://proceedings.mlr.press/v35/steinwart14.pdf).
