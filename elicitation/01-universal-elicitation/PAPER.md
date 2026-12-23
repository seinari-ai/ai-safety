# When Does Cancellation Characterize Property Elicitation?

Seinari Research · December 2026 · [PDF](PAPER.pdf) · [Source](PAPER.tex)

# Abstract

On a space with just nine outcomes, a statistical property admits a truthful real-valued loss on every countable collection of distributions, yet no single real-valued loss makes truthful reporting uniquely optimal on the entire closed probability simplex $`\Delta_9`$ (realizable as a Borel-measurable scalar map into $`\mathbb{R}`$, whereas every continuous scalar property on $`\Delta_k`$ satisfying $`\mathbf{C}`$ is globally elicitable; see the analytic remark in Section [7](PAPER.pdf#page=15)). Addressing Question 1 of Frongillo, Kash, and Becker (COLT 2016), we determine when local cancellation conditions on the level sets of a property $`\Gamma : \mathcal{P}\to \mathcal{R}`$ suffice for global elicitability. Four natural conditions form a strict hierarchy: whether one loss works everywhere ($`\mathbf{G}`$), whether a countable menu of weakly truthful losses penalizes every wrong report somewhere in the menu ($`\mathbf{S}`$), whether each wrong move can be ruled out individually ($`\mathbf{I}`$), and whether every countable restriction works ($`\mathbf{C}`$), where the eliciting loss may depend on the chosen countable collection. Instantiating classical evenly convex separation in the weak dual pair of $`\mathcal{P}`$-integrable outcome functions shows that $`\mathbf{G}`$ holds if and only if the origin lies outside the evenly convex hull of all directed transfers, whereas $`\mathbf{S}`$ lifts to $`\mathbf{G}`$ if and only if some covering sequence has $`\sigma`$-bounded absolute cost profiles (reducing to vertex regrets on any full finite simplex).

The boundary governs the divide: on any open finite simplex (more generally, any midpoint-closed finite-alphabet family with at most countably many level sets trapped in proper exposed faces), all four conditions coincide; complete collapse also holds for one-dimensional affine families (including $`|Y|=2`$), countably controlled families with countable reports, and convex families whose occupied reports do not admit an injection of $`\mathbb{R}`$. Conversely, on the closed nine-outcome simplex $`\Delta_9`$, $`\mathbf{S}`$, $`\mathbf{I}`$, and $`\mathbf{C}`$ all hold while $`\mathbf{G}`$ fails because every countable cover demands unbounded slopes along a boundary line. Low-dimensional finite-alphabet constructions ($`\operatorname{int}(\Delta_3)`$ and $`\operatorname{int}(\Delta_4)`$) and infinite-alphabet examples complete the separation of every implication in $`\mathbf{G} \Rightarrow \mathbf{S} \Rightarrow \mathbf{I} \Rightarrow \mathbf{C}`$. All main theorems are formally verified in Lean 4 (`--trust=0`, standard axioms only).

# Introduction

On a space with just nine outcomes, a statistical property admits a truthful loss on every countable collection of distributions. Yet no single real-valued loss makes truthful reporting uniquely optimal on the entire closed probability simplex.

The surprise sharpens immediately when we place this nine-outcome boundary counterexample (Theorem [5](PAPER.pdf#page=9)) beside our positive open-simplex theorem (Theorem [3](PAPER.pdf#page=7)). On any *open* finite probability simplex, local cancellation and global elicitability coincide completely: if every countable subcollection of distributions admits a truthful loss, then one global loss works everywhere. On the *closed* nine-outcome simplex $`\Delta_9`$, they separate: every countable subcollection admits a truthful loss—note that this loss may depend on the chosen countable collection—and even a single countable menu of weakly truthful losses separates every wrong move, yet no single real-valued loss works across all of $`\Delta_9`$. That contrast focuses the entire paper on one question: *which boundary points break the passage from local cancellation to a single global loss?*

#### Definitions and scope.

In empirical risk minimization, a *report* is the value or vector $`r \in \mathcal{R}`$ that a loss asks a model to predict. A statistical property $`\Gamma : \mathcal{P}\to \mathcal{R}`$ is *elicitable* if there exists a real-valued loss $`L : \mathcal{R}\times Y \to \mathbb{R}`$, with each $`L(r,\cdot)`$ measurable and $`\mu`$-integrable for every $`\mu \in \mathcal{P}`$, such that
``` math
\label{eq:elicit}
\forall \mu \in \mathcal{P}, \qquad \{\Gamma(\mu)\} = \operatorname*{argmin}_{r \in \mathcal{R}} \mathbb{E}_{y \sim \mu}[L(r,y)].
```
Throughout this series, we distinguish correctness at *exact optima* (the strict singleton-argmin elicitability [1](PAPER.pdf#page=2) studied here) from guarantees for *nearly optimal reports* (calibration, studied in our companion convex-surrogate papers); report dimension or report-set cardinality alone gives no runtime or sample-complexity bound. This convention follows Frongillo and Kash \[7\] and Frongillo, Kash, and Becker \[9\], who asked at COLT 2016 (Question 1) for a geometric characterization of elicitable properties $`\Gamma : \mathcal{P}\to \mathbb{R}^k`$ via their level sets $`\Gamma^{-1}(r)`$. Because [1](PAPER.pdf#page=2) depends only on the level-set partition and imposes no topology on $`\mathcal{R}`$, our nine-outcome counterexample encodes into scalar real reports $`\tilde{\Gamma} : \Delta_9 \to \mathbb{R}`$ via an injection $`\mathcal{R}\hookrightarrow \mathbb{R}`$; an analytic remark in Section [7](PAPER.pdf#page=15) (outside the Lean audit) shows that this encoding can be chosen *Borel measurable*, whereas no *continuous* scalar counterexample exists on any closed simplex $`\Delta_k`$.

Classical characterizations resolve [1](PAPER.pdf#page=2) under strong structural hypotheses: Osband \[19\], Lambert, Pennock, and Shoham \[18\], and Steinwart, Pasin, Williamson, and Zhang \[26\] characterize continuous or regular scalar properties via convex level sets and identification functions; Lambert \[17\] characterizes finite-valued properties via power diagrams; and Frongillo and Kash \[6, 8\] establish convex-potential representations. Outside those regular or finite-range settings—especially when $`\mathcal{P}`$ contains simplex boundary faces—four concrete questions separate local truthfulness from global elicitability:

1.  *Can one loss work everywhere?* (Global elicitability, formally $`\mathbf{G}`$.)

2.  *Can a countable menu of weakly truthful losses penalize every wrong report somewhere in the menu?* (Countable covering, formally $`\mathbf{S}`$.)

3.  *Can each wrong move be ruled out individually by some weakly truthful loss?* (Individual irreversibility, formally $`\mathbf{I}`$.)

4.  *Does every countable restriction $`\Gamma|_{\mathcal{Q}}`$ admit a truthful loss (allowed to depend on $`\mathcal{Q}`$)?* (Countable determination, formally $`\mathbf{C}`$.)

Figure [1](PAPER.pdf#page=3) maps the universal implications $`\mathbf{G} \Rightarrow \mathbf{S} \Rightarrow \mathbf{I} \Rightarrow \mathbf{C}`$ together with the exact theorems that collapse them on open simplices and break every reverse arrow.

<figure id="fig:implications">

<figcaption>The four conditions <span class="math inline"><strong>G</strong>, <strong>S</strong>, <strong>I</strong>, <strong>C</strong></span> (defined precisely in Section 2) with exact theorem numbers for universal implications, open-simplex collapse, and separating counterexamples. On closed <span class="math inline"><em>Δ</em><sub><em>k</em></sub></span>, <span class="math inline"><strong>I</strong> ⇔ <strong>S</strong></span> automatically (Theorem [2](PAPER.pdf#page=6)(2)), isolating <span class="math inline"><strong>S</strong> ⇏ <strong>G</strong></span> at <span class="math inline"><em>k</em> = 9</span>.</figcaption>
</figure>

#### Reading route and summary of main results.

We proceed from the formal hierarchy and summation criterion (Section 2), to the positive open-simplex and low-complexity collapse regimes (Section [3](PAPER.pdf#page=7)), to the nine-outcome boundary proof (Section [4](PAPER.pdf#page=9)), to low-dimensional finite-alphabet separations (Section [5](PAPER.pdf#page=13)), and finally to infinite-alphabet separations organized by the implication each breaks (Section [6](PAPER.pdf#page=14)):

1.  *Universal evenly convex criterion and $`\sigma`$-bounded summation (Theorems [1](PAPER.pdf#page=5) and [2](PAPER.pdf#page=6)).* Instantiating classical evenly convex separation \[3, 12\] in the product topology on $`\mathbb{R}^{V_{\mathcal{P}}^{\mathcal{R}}}`$ yields $`\mathbf{G} \Leftrightarrow 0 \notin H(D_{\mathcal{P}})`$ with no auxiliary basis, supports, or margins. Lifting $`\mathbf{S}`$ to $`\mathbf{G}`$ is equivalent to $`\sigma`$-boundedness of the absolute cost matrix $`M_{(\mu,r),n} = \int |g^n_r|\,d\mu`$ (Theorem [2](PAPER.pdf#page=6)(1)). On any midpoint-closed family finitely generated by countably many laws in $`\mathcal{P}`$—in particular any full closed simplex $`\Delta_k`$—$`\mathbf{I} \Leftrightarrow \mathbf{S}`$ holds automatically, and $`\mathbf{G}`$ on $`\Delta_k`$ is equivalent to existence of a cover with $`\sigma`$-bounded *vertex regrets* (Theorem [2](PAPER.pdf#page=6)(2)).

2.  *Positive equivalence regimes (Theorems [3](PAPER.pdf#page=7) and [4](PAPER.pdf#page=8)).* On any finite alphabet, call an occupied cell *trapped* if it lies in a proper exposed face of $`\operatorname{cone}(\mathcal{P})`$. With at most countably many trapped cells, $`\mathbf{C} \Leftrightarrow \mathbf{I}`$ holds without convexity, and adding midpoint closure gives full collapse $`\mathbf{G} \Leftrightarrow \mathbf{S} \Leftrightarrow \mathbf{I} \Leftrightarrow \mathbf{C}`$ (Theorem [3](PAPER.pdf#page=7)), subsuming open simplices without requiring nonempty interior of $`\operatorname{cone}(\mathcal{P})`$. Complete collapse also holds for one-dimensional affine families (including all subfamilies on $`|Y|=2`$), for countably controlled families with countable $`\Gamma(\mathcal{P})`$ on countably generated spaces, and for convex families whose occupied reports do not admit an injection of $`\mathbb{R}`$ (Theorem [4](PAPER.pdf#page=8)), recovering Sierpiński’s \[25\] continuum partition obstruction without any topology on $`\mathcal{R}`$.

3.  *Closed nine-outcome simplex counterexample (Theorem [5](PAPER.pdf#page=9)).* On the full closed simplex $`\Delta_9`$, there exists a property $`\Gamma`$ for which every distinct pair of occupied cells admits a weak loss strict in *both* directions at the two prescribed laws—so $`\mathbf{I}`$, $`\mathbf{C}`$, and $`\mathbf{S}`$ all hold—yet $`\Gamma`$ is not elicitable ($`\mathbf{G}`$ fails, and every countable cover fails $`\sigma`$-boundedness of vertex regrets). Unlike twisted-flat obstructions \[6, 16\], this example has zero forced weak ties; the obstruction is purely the Baire-category impossibility of keeping the one-sided price of an extra outcome finite along a boundary line. Via an injection $`\mathcal{R}\hookrightarrow \mathbb{R}`$, this yields a scalar real-valued property (as noted in the analytic remark in Section [7](PAPER.pdf#page=15), the encoding can be chosen Borel measurable, whereas no continuous scalar counterexample exists on any $`\Delta_k`$).

4.  *Low-dimensional finite-alphabet and infinite-alphabet separations (Sections [5](PAPER.pdf#page=13)–[6](PAPER.pdf#page=14)).* A compact nonconvex Cantor-graph family inside $`\operatorname{int}(\Delta_3)`$ satisfies $`\mathbf{I},\mathbf{C}`$ while $`\mathbf{S} \Leftrightarrow \mathbf{G} \Leftrightarrow (\text{split set countable})`$ (Theorem [6](PAPER.pdf#page=13)), making $`|Y|=3`$ sharp for arbitrary subfamilies; a compact convex curved-rim body inside $`\operatorname{int}(\Delta_4)`$ separates both $`\mathbf{I} \not\Rightarrow \mathbf{S}`$ and $`\mathbf{S} \not\Rightarrow \mathbf{G}`$ using Borel split sets (Theorem [7](PAPER.pdf#page=13)). On infinite alphabets (Section [6](PAPER.pdf#page=14)), nonatomic mass on $`\mathbb{R}`$ breaks $`\mathbf{C} \Rightarrow \mathbf{I}`$ (Theorem [8](PAPER.pdf#page=15)) and non-Borel point-mass sets break $`\mathbf{I} \Rightarrow \mathbf{G}`$ with two reports (Proposition [1](PAPER.pdf#page=15)).

<div id="tab:hierarchy">

| Example | Domain $`\mathcal{P}`$ | $`\mathbf{G}`$ | $`\mathbf{S}`$ | $`\mathbf{I}`$ | $`\mathbf{C}`$ |
|:---|:---|:--:|:--:|:--:|:--:|
| Nonatomic mass (Thm. [8](PAPER.pdf#page=15)) | Borel laws on $`\mathbb{R}`$ (or atoms + $`\mathrm{Unif}[0,1]`$) | $`-`$ | $`-`$ | $`-`$ | $`+`$ |
| Cantor graphs, $`S = C`$ (Thm. [6](PAPER.pdf#page=13)) | Compact nonconvex $`\subset \operatorname{int}(\Delta_3)`$ | $`-`$ | $`-`$ | $`+`$ | $`+`$ |
| Curved rim, $`S = [0,1]\setminus D`$ (Thm. [7](PAPER.pdf#page=13)) | Compact convex $`\subset \operatorname{int}(\Delta_4)`$ | $`-`$ | $`-`$ | $`+`$ | $`+`$ |
| Curved rim, $`S = D`$ dense countable (Thm. [7](PAPER.pdf#page=13)) | Compact convex $`\subset \operatorname{int}(\Delta_4)`$ | $`-`$ | $`+`$ | $`+`$ | $`+`$ |
| Boundary lifting construction (Thm. [5](PAPER.pdf#page=9)) | Full closed simplex $`\Delta_9`$ | $`-`$ | $`+`$ | $`+`$ | $`+`$ |

Complete separation of the four conditions $`\mathbf{G} \Rightarrow \mathbf{S} \Rightarrow \mathbf{I} \Rightarrow \mathbf{C}`$.

</div>

<div id="tab:thresholds">

| Family class | Always collapses ($`\mathbf{G} \Leftrightarrow \mathbf{C}`$) | Counterexample | Open range |
|:---|:---|:---|:---|
| Arbitrary subfamily $`\mathcal{P}\subseteq \Delta_k`$ | $`k \le 2`$ (Thm. [4](PAPER.pdf#page=8)(1)) | $`k = 3`$ (Thm. [6](PAPER.pdf#page=13)) | None (sharp) |
| Compact convex $`\mathcal{P}\subset \operatorname{int}(\Delta_k)`$ | $`k \le 2`$ (Thm. [4](PAPER.pdf#page=8)(1)) | $`k = 4`$ (Thm. [7](PAPER.pdf#page=13)) | $`k = 3`$ |
| Full closed simplex $`\Delta_k`$ | $`k \le 2`$ (Thm. [4](PAPER.pdf#page=8)(1)) | $`k = 9`$ (Thm. [5](PAPER.pdf#page=9)) | $`3 \le k \le 8`$ |

Alphabet-size thresholds for the collapse of cancellation and elicitability.

</div>

#### Related work and positioning.

Proper scoring rule theory links truthfulness to convex potentials and subgradient selections \[23, 11, 8, 20, 21, 27\]. On closed simplices, Ovcharov \[20, 21\] and Waghmare and Ziegel \[27\] emphasize that pointwise finite supporting hyperplanes at boundary points are stronger than continuity of the potential; Theorem [5](PAPER.pdf#page=9) demonstrates that this exact boundary subgradient obstruction defeats global elicitability even when every pair of cells is strictly separated by weak losses and a countable cover exists. For scalar and finite properties, Lambert, Pennock, and Shoham \[18\], Steinwart et al. \[26\], Casalaina-Martin et al. \[2\], Borgwardt and Frongillo \[1\], and Lambert \[17\] treat convex level sets and power diagrams under domain or finiteness hypotheses. For vector-valued properties, Frongillo and Kash \[6\] exhibit twisted flats defeating smooth scores, Fissler and Ziegel \[5\] link regular score gradients to identification functions, Fissler and Hoga \[4\] develop multi-objective (lexicographic) elicitability, and Frongillo and Waggoner \[10\] survey recent advances. Recently, Jia \[16\] resolved the central-moment elicitation complexity conjecture on open convex simplex subdomains via supporting-slope rigidity of affine fibers; that obstruction yields weak ties on a countable grid, whereas Theorem [5](PAPER.pdf#page=9) has zero forced weak ties. Recent work on imprecise probabilities \[24\], parametric indirect elicitation \[14\], and swap multicalibration given an elicitable property \[15\] addresses orthogonal questions. Finally, evenly convex sets and strict linear alternatives are classical \[3, 12, 13\], as is the countable-subcover norm-damping method of Rokhlin \[22\]; our contribution is instantiating evenly convex separation canonically in $`V_{\mathcal{P}}^{\mathcal{R}}`$, sharpening countable summation to exact $`\sigma`$-boundedness, and establishing the sharp collapse and separation theorems in Tables [1](PAPER.pdf#page=4)–[2](PAPER.pdf#page=4).

# Setup, the Four-Level Hierarchy, and the Summation Criterion

Let $`(Y,\mathcal{A})`$ be a measurable space, $`\mathcal{P}`$ a set of probability measures on $`(Y,\mathcal{A})`$, $`\mathcal{R}`$ an arbitrary set of reports (with no topology or $`\sigma`$-algebra), and $`\Gamma : \mathcal{P}\to \mathcal{R}`$ a single-valued property. Write $`\Gamma(\mathcal{P}) = \{\Gamma(\mu) : \mu \in \mathcal{P}\}`$ for the occupied reports and $`\Gamma^{-1}(r) = \{\mu \in \mathcal{P}: \Gamma(\mu) = r\}`$ for the level set (*cell*) of $`r \in \mathcal{R}`$. Define the real vector space of eligible outcome functions
``` math
V_{\mathcal{P}} = \Bigl\{f : Y \to \mathbb{R}\;\Big|\; f \text{ is }\mathcal{A}\text{-measurable and } \int_Y |f|\,d\mu < \infty \text{ for all } \mu \in \mathcal{P}\Bigr\}.
```
A *loss* is a map $`L : \mathcal{R}\to V_{\mathcal{P}}`$, written $`y \mapsto L_r(y)`$; it *elicits* $`\Gamma`$ if [1](PAPER.pdf#page=2) holds, i.e., $`\int (L_s - L_{\Gamma(\mu)})\,d\mu > 0`$ for all $`\mu \in \mathcal{P}`$ and $`s \in \mathcal{R}\setminus \{\Gamma(\mu)\}`$. Throughout, losses $`L`$ are minimized. In geometric constructions (Sections [4](PAPER.pdf#page=9) and [5](PAPER.pdf#page=13)) where it is cleaner to maximize affine *scores* $`S_r = -L_r`$ with convex potential $`F(\mu) = \sup_r \mathbb{E}_\mu[S_r]`$, we always write $`S`$ for scores and $`F`$ for potentials to avoid sign ambiguity.

For each pair $`(\mu,\nu) \in \mathcal{P}^2`$ with $`\Gamma(\mu) \neq \Gamma(\nu)`$, define the *directed transfer* $`d_{\mu,\nu} \in \mathbb{R}^{V_{\mathcal{P}}^{\mathcal{R}}}`$ by
``` math
d_{\mu,\nu}(g) = \int_Y \bigl(g_{\Gamma(\nu)} - g_{\Gamma(\mu)}\bigr)\,d\mu, \qquad g \in V_{\mathcal{P}}^{\mathcal{R}}.
```
Let $`D_{\mathcal{P}} = \{d_{\mu,\nu} : \mu,\nu \in \mathcal{P},\ \Gamma(\mu) \neq \Gamma(\nu)\}`$ inside $`\mathbb{R}^{V_{\mathcal{P}}^{\mathcal{R}}}`$ equipped with the product (pointwise) topology. A *weak loss* (or *witness*) is an array $`g \in V_{\mathcal{P}}^{\mathcal{R}}`$ with $`d(g) \ge 0`$ for all $`d \in D_{\mathcal{P}}`$; it *exposes* $`d`$ if $`d(g) > 0`$. Unoccupied reports impose no obstruction: if $`\mathcal{P}\neq \emptyset`$ and $`g`$ strictly separates all occupied reports, assigning $`g_{r_0} + 1`$ (for any fixed $`r_0 \in \Gamma(\mathcal{P})`$) to every $`r \notin \Gamma(\mathcal{P})`$ yields an eliciting loss on $`\mathcal{R}`$.

Formally, the four questions from Section 1 correspond to four progressively weaker conditions on $`(\mathcal{P}, \Gamma)`$:

- $`\mathbf{G}`$ (*Global elicitability*): some single loss $`L : \mathcal{R}\to V_{\mathcal{P}}`$ elicits $`\Gamma`$ in the sense of [1](PAPER.pdf#page=2).

- $`\mathbf{S}`$ (*Countable covering*): some countable menu $`(g^n)_{n \in \mathbb{N}}`$ of weak losses exposes every directed transfer $`d \in D_{\mathcal{P}}`$.

- $`\mathbf{I}`$ (*Individual irreversibility*): every directed transfer $`d \in D_{\mathcal{P}}`$ is exposed by some weak loss $`g`$ (allowed to depend on $`d`$).

- $`\mathbf{C}`$ (*Countable determination*): every countable restriction $`\Gamma|_{\mathcal{Q}}`$ ($`\mathcal{Q}\subseteq \mathcal{P}`$ countable) is elicitable by some loss $`L^{\mathcal{Q}}`$ (allowed to depend on $`\mathcal{Q}`$).

In any real locally convex topological vector space $`E`$, define the *evenly convex hull* $`H(A)`$ and *closed pointed cone* $`K(A)`$ of $`A \subseteq E`$ by
``` math
H(A) = \bigcap\bigl\{U \subseteq E : U \text{ open, convex, } A \subseteq U\bigr\}, \qquad K(A) = \overline{\operatorname{cone}}(A),
```
where $`\operatorname{cone}(A)`$ consists of finite nonnegative linear combinations of elements of $`A`$ (including $`0`$). By geometric Hahn–Banach separation, $`0 \notin H(A)`$ if and only if some continuous linear functional $`\varphi \in E^*`$ satisfies $`\varphi(a) > 0`$ for all $`a \in A`$, and $`K(A) = H(\operatorname{cone}(A))`$.

<div id="thm:universal" class="theorem">

**Theorem 1** (Universal Evenly Convex Criterion and Hierarchy). *For any measurable space $`(Y,\mathcal{A})`$, law family $`\mathcal{P}`$, report set $`\mathcal{R}`$, and property $`\Gamma : \mathcal{P}\to \mathcal{R}`$:*

1.  **Global ($`\mathbf{G}`$):* $`\Gamma`$ is elicitable if and only if $`0 \notin H(D_{\mathcal{P}})`$.*

2.  **Individual ($`\mathbf{I}`$):* Every wrong move is exposed by some weak loss if and only if $`-d \notin K(D_{\mathcal{P}})`$ for every $`d \in D_{\mathcal{P}}`$.*

3.  **Countable ($`\mathbf{C}`$):* Every countable restriction $`\Gamma|_{\mathcal{Q}}`$ ($`\mathcal{Q}\subseteq \mathcal{P}`$ countable) is elicitable if and only if for every countable $`\mathcal{Q}\subseteq \mathcal{P}`$ and every $`d \in D_{\mathcal{Q}}`$, $`-d \notin K(D_{\mathcal{Q}})`$ in $`\mathbb{R}^{V_{\mathcal{Q}}^{\mathcal{R}}}`$.*

4.  **Hierarchy:* $`\mathbf{G} \Rightarrow \mathbf{S} \Rightarrow \mathbf{I} \Rightarrow \mathbf{C}`$.*

</div>

<div class="proof">

*Proof.* Every continuous linear functional $`\varphi`$ on the product space $`\mathbb{R}^{V_{\mathcal{P}}^{\mathcal{R}}}`$ is a finite linear combination of coordinate projections $`\pi_{g^{(j)}}`$. Because $`d_{\mu,\nu}(g)`$ is linear in $`g \in V_{\mathcal{P}}^{\mathcal{R}}`$, any such combination $`\sum_j c_j \pi_{g^{(j)}}`$ agrees on $`D_{\mathcal{P}}`$ with evaluation at $`g = \sum_j c_j g^{(j)} \in V_{\mathcal{P}}^{\mathcal{R}}`$.

For (1), if $`L`$ elicits $`\Gamma`$ then $`\{x : x(L) > 0\}`$ is an open convex superset of $`D_{\mathcal{P}}`$ missing $`0`$, so $`0 \notin H(D_{\mathcal{P}})`$. Conversely, $`0 \notin H(D_{\mathcal{P}})`$ yields a continuous linear $`\varphi`$ strictly positive on $`D_{\mathcal{P}}`$, represented by $`g \in V_{\mathcal{P}}^{\mathcal{R}}`$; extending $`g`$ to unoccupied reports by $`g_{r_0}+1`$ elicits $`\Gamma`$. For (2), separating $`-d`$ from the closed convex cone $`K(D_{\mathcal{P}})`$ produces $`\varphi`$ nonnegative on $`D_{\mathcal{P}}`$ with $`\varphi(d) > 0`$, represented by a weak loss exposing $`d`$; the converse is immediate by evaluation.

For (3) and $`\mathbf{I} \Rightarrow \mathbf{C}`$, we prove *countable-law cancellation*: if $`\mathcal{Q}`$ is countable and satisfies $`\mathbf{I}`$, then $`\Gamma|_{\mathcal{Q}}`$ is elicitable. If $`D_{\mathcal{Q}} = \emptyset`$, the zero loss (plus $`1`$ on unoccupied reports) suffices. Otherwise enumerate the wrong-move pairs as $`(\mu_n,\nu_n)_{n \in \mathbb{N}}`$ (repeating if finite) and $`\mathcal{Q}\times \mathcal{Q}`$ as $`(\alpha_j,\beta_j)_{j \in \mathbb{N}}`$. By (2), choose weak losses $`g^n \in V_{\mathcal{Q}}^{\mathcal{R}}`$ exposing $`(\mu_n,\nu_n)`$, and set
``` math
M_{j,n} = \int_Y \bigl|g^n_{\Gamma(\beta_j)}\bigr|\,d\alpha_j, \qquad w_n = \frac{2^{-n}}{1 + \sum_{j=0}^{n} M_{j,n}} > 0.
```
For every $`j`$ and all $`n \ge j`$, $`w_n M_{j,n} \le 2^{-n}`$, so $`\sum_{n=0}^\infty w_n M_{j,n} < \infty`$. For each $`r \in \Gamma(\mathcal{Q})`$, set $`G_r(y) = \sum_{n=0}^\infty w_n g^n_r(y)`$ where the series converges and $`0`$ otherwise. Then $`G_r`$ is measurable, Tonelli’s theorem implies $`\int \sum_n w_n |g^n_r|\,d\alpha < \infty`$ for all $`\alpha \in \mathcal{Q}`$ (so $`G_r \in V_{\mathcal{Q}}`$), and dominated convergence gives $`\int G_r\,d\alpha = \sum_n w_n \int g^n_r\,d\alpha`$. Every wrong move on $`\mathcal{Q}`$ has transfer equal to a sum of nonnegative terms with at least one positive term; extending $`G`$ to unoccupied reports elicits $`\Gamma|_{\mathcal{Q}}`$. Applying this to every countable $`\mathcal{Q}\subseteq \mathcal{P}`$ yields (3), and restricting global weak witnesses to $`\mathcal{Q}`$ gives $`\mathbf{I} \Rightarrow \mathbf{C}`$. Finally, $`\mathbf{G} \Rightarrow \mathbf{S}`$ (constant cover) and $`\mathbf{S} \Rightarrow \mathbf{I}`$ (select the exposing index) are immediate. ◻

</div>

Call a nonnegative matrix $`M : \mathcal{I} \times \mathbb{N}\to [0,\infty)`$ *$`\sigma`$-bounded* if there exist sequences $`(B^k)_{k \in \mathbb{N}}`$ in $`\mathbb{R}^{\mathbb{N}}`$ such that every $`i \in \mathcal{I}`$ satisfies $`M_{i,n} \le B^k_n`$ for all $`n \in \mathbb{N}`$ and some $`k`$.

<div id="thm:series" class="theorem">

**Theorem 2** (Exact Summation Criterion and Closed-Simplex Covering).

1.  **General summation criterion.* A nonnegative matrix $`M : \mathcal{I} \times \mathbb{N}\to [0,\infty)`$ admits positive weights $`(w_n)_{n \in \mathbb{N}}`$ with $`\sum_{n=0}^\infty w_n M_{i,n} < \infty`$ for all $`i \in \mathcal{I}`$ if and only if $`M`$ is $`\sigma`$-bounded. Hence $`\Gamma`$ satisfies $`\mathbf{G}`$ if and only if there exists a countable cover $`(g^n)_{n \in \mathbb{N}}`$ whose cost matrix $`M_{(\mu,r),n} = \int_Y |g^n_r|\,d\mu`$ (on $`\mathcal{P}\times \Gamma(\mathcal{P})`$) is $`\sigma`$-bounded.*

2.  **Countably generated midpoint families and closed simplices.* Call $`\mathcal{P}`$ *midpoint-closed* if for all $`\mu,\nu \in \mathcal{P}`$ some $`m \in \mathcal{P}`$ satisfies $`\int f\,d\mu + \int f\,d\nu = 2\int f\,dm`$ for all $`f \in V_{\mathcal{P}}`$, and *finitely generated by countably many laws in $`\mathcal{P}`$* if there exist $`(\alpha_j)_{j \in J} \subseteq \mathcal{P}`$ ($`J`$ countable) such that each $`\mu \in \mathcal{P}`$ has a finite support $`s(\mu) \subset J`$ and weights $`w_\mu(j) \ge 0`$ with $`\int f\,d\mu = \sum_{j \in s(\mu)} w_\mu(j) \int f\,d\alpha_j`$ for all $`f \in V_{\mathcal{P}}`$. Under both hypotheses, $`\mathbf{I} \Leftrightarrow \mathbf{S}`$. In particular, on the full closed finite simplex $`\Delta_k`$ ($`|Y|=k`$), $`\mathbf{I} \Leftrightarrow \mathbf{S}`$, and $`\Gamma`$ satisfies $`\mathbf{G}`$ if and only if some cover $`(g^n)`$ has $`\sigma`$-bounded *vertex regrets*
    ``` math
    \rho_{(y,r),n} = g^n_r(y) - g^n_{\Gamma(\delta_y)}(y) \ge 0, \qquad (y,r) \in Y \times \Gamma(\Delta_k).
    ```*

</div>

<div class="proof">

*Proof.* (1) Given positive weights $`(w_n)`$ summing every row, each $`i`$ has $`\sup_n w_n M_{i,n} \le k`$ for some $`k \in \mathbb{N}`$, so $`M_{i,n} \le k/w_n =: B^k_n`$. Conversely, given $`(B^k)`$, set $`w_n = 2^{-n}/(1 + \max_{0 \le k \le n} |B^k_n|) > 0`$; if $`M_{i,n} \le B^k_n`$ for all $`n`$, then $`w_n M_{i,n} \le 2^{-n}`$ for $`n \ge k`$. Applying Tonelli and dominated convergence as in Theorem [1](PAPER.pdf#page=5) yields an eliciting loss $`G_r = \sum_n w_n g^n_r`$ on $`\Gamma(\mathcal{P})`$, extended to $`\mathcal{R}`$. Conversely, an eliciting loss supplies the constant cover, trivially $`\sigma`$-bounded by $`B^k_n = k`$.

\(2\) Assume $`\mathcal{P}`$ is midpoint-closed, generated by $`(\alpha_j)_{j \in J}`$, and satisfies $`\mathbf{I}`$. For each finite $`F \subset J`$, topologize the stratum $`\mathcal{P}_F = \{\mu \in \mathcal{P}: s(\mu) = F\}`$ by the weight map $`\mu \mapsto (w_\mu(j))_{j \in F} \in [0,\infty)^F`$, which is second-countable. For any weak loss $`g`$, set
``` math
q_g(\mu,\nu) = \int g_{\Gamma(\nu)}\,d\mu - \sum_{j \in s(\mu)} w_\mu(j) \int g_{\Gamma(\alpha_j)}\,d\alpha_j \ge 0,
```
nonnegative by weak truthfulness at each $`\alpha_j`$. Then $`q_g(\mu,\nu) - q_g(\mu,\eta) = \int(g_{\Gamma(\nu)} - g_{\Gamma(\eta)})\,d\mu`$ and $`q_g(\mu,\mu) \le q_g(\mu,\nu)`$. For any $`\mu \in \mathcal{P}_F`$ and $`t \in (0,1)`$, all $`\mu' \in \mathcal{P}_F`$ sufficiently near $`\mu`$ satisfy $`w_{\mu'}(j) \ge t\,w_\mu(j)`$ on $`F`$, hence $`q_g(\mu',\eta) \ge t\,q_g(\mu,\eta)`$ uniformly in $`\eta \in \mathcal{P}`$.

Given $`(\mu,\nu) \in \mathcal{P}_{F_1} \times \mathcal{P}_{F_2}`$ with $`\Gamma(\mu) \neq \Gamma(\nu)`$, let $`m`$ be their midpoint; $`\Gamma(m)`$ differs from at least one endpoint label, so $`\mathbf{I}`$ yields a weak loss $`g`$ with $`q_g(\mu,\mu) + q_g(\nu,\nu) < q_g(\mu,m) + q_g(\nu,m)`$. Moreover, by midpoint closure and weak truthfulness at $`m`$, $`q_g(\mu,m) + q_g(\nu,m) \le q_g(\mu,\eta) + q_g(\nu,\eta)`$ for every $`\eta \in \mathcal{P}`$. Choosing $`t \in (0,1)`$ with $`q_g(\mu,\mu) + q_g(\nu,\nu) < t\,[q_g(\mu,m) + q_g(\nu,m)]`$, and combining continuity of $`\mu' \mapsto q_g(\mu',\mu)`$ and $`\nu' \mapsto q_g(\nu',\nu)`$ (with $`q_g(\mu',\mu') \le q_g(\mu',\mu)`$ and $`q_g(\nu',\nu') \le q_g(\nu',\nu)`$) against the uniform lower bound $`q_g(\mu',\eta) + q_g(\nu',\eta) \ge t\,[q_g(\mu,\eta) + q_g(\nu,\eta)]`$, yields an open neighborhood $`U \subseteq \mathcal{P}_{F_1} \times \mathcal{P}_{F_2}`$ of $`(\mu,\nu)`$ on which $`q_g(\mu',\mu') + q_g(\nu',\nu') < q_g(\mu',\eta) + q_g(\nu',\eta)`$ for all $`\eta \in \mathcal{P}`$. Taking $`\eta = \nu'`$ cancels $`q_g(\nu',\nu')`$ and gives $`q_g(\mu',\mu') < q_g(\mu',\nu')`$, so $`g`$ exposes every wrong move in $`U`$. Second-countability on each of the countably many pairs $`(\mathcal{P}_{F_1}, \mathcal{P}_{F_2})`$ yields a countable cover $`\mathbf{S}`$.

On $`\Delta_k`$ (generated by the $`k`$ Dirac masses $`\delta_y`$), subtracting the vertex baseline $`b(y) = g^n_{\Gamma(\delta_y)}(y)`$ preserves all transfers while making every occupied row equal to the nonnegative vertex regret $`\rho_{(y,r),n}`$. Each law’s absolute cost $`\sum_y \mu(\{y\})\rho_{(y,r),n}`$ is a convex combination of vertex regrets, so $`\sigma`$-boundedness of $`\rho`$ is equivalent to $`\sigma`$-boundedness of the anchored costs and hence to $`\mathbf{G}`$ by (1). ◻

</div>

# Positive Regimes Where Cancellation Suffices

<div id="thm:faces" class="theorem">

**Theorem 3** (Relative Faces on Finite Alphabets). *Let $`Y`$ be a finite alphabet with all singletons measurable, and identify each $`\mu \in \mathcal{P}`$ with its mass vector $`x_\mu \in \mathbb{R}^Y`$. Call an occupied cell $`\Gamma^{-1}(r)`$ ($`r \in \Gamma(\mathcal{P})`$) *trapped* if there exists $`v \in \mathbb{R}^Y`$ such that $`x_\mu \cdot v \ge 0`$ for all $`\mu \in \mathcal{P}`$, $`x_\mu \cdot v = 0`$ for all $`\mu \in \Gamma^{-1}(r)`$, and $`x_{\mu_0} \cdot v > 0`$ for some $`\mu_0 \in \mathcal{P}`$ (i.e., $`\Gamma^{-1}(r)`$ lies in a proper exposed face of $`\operatorname{cone}(\mathcal{P})`$); otherwise call $`\Gamma^{-1}(r)`$ *free*.*

1.  *If at most countably many occupied cells are trapped, then $`\mathbf{C} \Leftrightarrow \mathbf{I}`$ (without any convexity assumption).*

2.  *If at most countably many occupied cells are trapped and $`\mathcal{P}`$ is midpoint-closed, then $`\mathbf{G} \Leftrightarrow \mathbf{S} \Leftrightarrow \mathbf{I} \Leftrightarrow \mathbf{C}`$.*

*In particular, if the positive ray cone $`\mathbb{R}_{>0}\mathcal{P}= \{c\,x_\mu : \mu \in \mathcal{P},\, c > 0\}`$ is open in $`\mathbb{R}^Y`$, no cell is trapped, so $`\mathbf{C} \Leftrightarrow \mathbf{I}`$ holds unconditionally and $`\mathbf{G} \Leftrightarrow \mathbf{S} \Leftrightarrow \mathbf{I} \Leftrightarrow \mathbf{C}`$ holds whenever $`\mathcal{P}`$ is convex (including $`\operatorname{int}(\Delta_k)`$). Part (2) does not require $`\operatorname{cone}(\mathcal{P})`$ to have nonempty interior.*

</div>

<div class="proof">

*Proof.* Let $`N = \{v \in \mathbb{R}^Y : x_\mu \cdot v = 0 \;\forall \mu \in \mathcal{P}\}`$ be the annihilator of $`\mathcal{P}`$, choose a complement $`M \subseteq \mathbb{R}^Y`$ with $`\mathbb{R}^Y = N \oplus M`$, and compactify rows in $`M`$ onto the upper hemisphere
``` math
\Sigma = \bigl\{(v,\lambda) \in M \times [0,\infty) : \|v\|^2 + \lambda^2 = 1\bigr\}.
```
A point $`(v,\lambda) \in \Sigma`$ represents $`v/\lambda \in M`$ when $`\lambda > 0`$ and a *ray at infinity* when $`\lambda = 0`$. The central observation is that no ray at infinity $`(v,0) \in \Sigma`$ can satisfy $`x_\mu \cdot v \ge 0`$ on $`\mathcal{P}`$ and $`x_\mu \cdot v = 0`$ on a whole free cell: since $`v \in M \setminus \{0\}`$, $`v \notin N`$, so $`x_{\mu_0}\cdot v > 0`$ for some $`\mu_0 \in \mathcal{P}`$, making the cell trapped.

*Step 1 ($`\mathbf{C} \Rightarrow \mathbf{I}`$ via sample extension).* Given a countable $`A \subseteq \mathcal{P}`$, enlarge $`A`$ to a countable $`C \subseteq \mathcal{P}`$ such that: (i) $`C`$ meets every trapped cell (and is nonempty if $`\mathcal{P}\neq \emptyset`$); (ii) for every $`n \ge 1`$, same-label $`n`$-tuples from $`C`$ are dense in all same-label $`n`$-tuples from $`\mathcal{P}`$ in $`(\mathbb{R}^Y)^n`$; and (iii) for every $`r \in \Gamma(C)`$, $`\{x_\mu : \mu \in C \cap \Gamma^{-1}(r)\}`$ is dense in $`\{x_\mu : \mu \in \Gamma^{-1}(r)\}`$. Any loss $`L`$ weak on $`C`$ extends to a loss $`G`$ weak on $`\mathcal{P}`$ agreeing with $`L`$ on $`\Gamma(C)`$: let $`\mathcal{U}(C,L) = \{w \in \mathbb{R}^Y : x_\mu \cdot L_{\Gamma(\mu)} \le x_\mu \cdot w\;\forall \mu \in C\}`$ be the set of rows weakly above $`L`$ on $`C`$, and let $`U = \{(v,\lambda) \in \Sigma : x_\mu \cdot v \ge \lambda (x_\mu \cdot L_{\Gamma(\mu)})\;\forall \mu \in C\}`$. Say that $`(v,\lambda) \in U`$ *contacts* $`z \in \mathbb{R}^Y`$ if $`z \cdot v \le \lambda (z \cdot w)`$ for all $`w \in \mathcal{U}(C,L)`$; this relation is closed in $`(z,(v,\lambda))`$. For any $`r \in \Gamma(\mathcal{P})`$ and any finite tuple $`(\mu_1,\dots,\mu_n)`$ in $`\Gamma^{-1}(r)`$, approximating by same-label tuples in $`C`$ (whose projected rows in $`U`$ contact each entry) and taking a limit in compact $`U`$ yields $`(v,\lambda) \in U`$ contacting every $`x_{\mu_i}`$. Compactness of $`U`$ gives a single $`(v,\lambda) \in U`$ contacting all of $`\Gamma^{-1}(r)`$. For $`r \notin \Gamma(C)`$, $`\Gamma^{-1}(r)`$ is free by (i), so $`\lambda > 0`$ (otherwise $`x_\mu \cdot v \ge 0`$ on $`C`$ extends to $`\mathcal{P}`$ by arity-1 density while $`x_\mu \cdot v \le 0`$ on $`\Gamma^{-1}(r)`$ against any $`L_{\Gamma(a)} \in \mathcal{U}(C,L)`$); thus $`G_r = v/\lambda \in \mathcal{U}(C,L)`$ satisfies $`x_\mu \cdot G_r \le x_\mu \cdot w`$ on $`\Gamma^{-1}(r)`$ for every $`w \in \mathcal{U}(C,L)`$. For $`r \in \Gamma(C)`$, keep $`G_r = L_r \in \mathcal{U}(C,L)`$, which satisfies the same inequality throughout $`\Gamma^{-1}(r)`$ by (iii). Because every occupied $`G_s`$ lies in $`\mathcal{U}(C,L)`$, $`G`$ is mutually weak on all of $`\mathcal{P}`$. Taking $`A = \{\mu,\nu\}`$ for any wrong move shows $`\mathbf{C} \Rightarrow \mathbf{I}`$.

*Step 2 ($`\mathbf{I} \Rightarrow \mathbf{S}`$ under midpoint closure).* For each weak loss $`g`$, let $`U_g \subseteq \Sigma`$ be the compact set of rays satisfying $`x_\mu \cdot v \ge \lambda \mathbb{E}_\mu[g_{\Gamma(\mu)}]`$ on $`\mathcal{P}`$, and say $`(v,\lambda) \in U_g`$ *hits* $`z \in \mathbb{R}^Y`$ if $`z \cdot v \le \lambda (z \cdot g_r)`$ for all $`r \in \Gamma(\mathcal{P})`$. For $`\Gamma(\mu) \neq \Gamma(\nu)`$ with midpoint $`m`$, exposing one endpoint against $`\Gamma(m)`$ yields a weak loss $`g`$ with $`\mathbb{E}_\mu[g_{\Gamma(\mu)}] + \mathbb{E}_\nu[g_{\Gamma(\nu)}] < 2\mathbb{E}_m[g_{\Gamma(m)}]`$, so no finite ray in $`U_g`$ can hit both $`x_\mu`$ and $`x_\nu`$. If $`\Gamma^{-1}(\Gamma(\nu))`$ is free, no ray at infinity in $`U_g`$ can hit all of $`\Gamma^{-1}(\Gamma(\nu))`$ either. By compactness of $`U_g`$, some finite tuple $`\nu_1,\dots,\nu_n \in \Gamma^{-1}(\Gamma(\nu))`$ has no common hitting ray in $`U_g`$ together with $`x_\mu`$. Because hitting is closed in $`(z,(v,\lambda))`$ independently of $`\Gamma`$ and $`U_g`$ is compact, the excluded set in $`(\mathbb{R}^Y)^{n+1}`$ is open; second-countability over each $`n \ge 1`$ gives countably many weak losses exposing every move into a free cell (if $`g`$ tied $`\Gamma(\mu)`$ and $`\Gamma(\nu)`$ at $`\mu`$, the projection of $`g_{\Gamma(\nu)}`$ modulo $`N`$ into $`U_g`$ would hit $`x_\mu`$ and all of $`\Gamma^{-1}(\Gamma(\nu))`$). For each of the countably many trapped target cells $`r`$, the sets $`W_{r,g} = \bigcup_{a \in \mathcal{P}} \{z \in \mathbb{R}^Y : z \cdot g_{\Gamma(a)} < z \cdot g_r\}`$ are open in $`\mathbb{R}^Y`$ and cover $`\{x_\mu : \Gamma(\mu) \neq r\}`$; second-countability extracts countably many witnesses. Together these give $`\mathbf{S}`$.

*Step 3 ($`\mathbf{S} \Rightarrow \mathbf{G}`$ via projective norm control).* Assuming $`\mathcal{P}\neq \emptyset`$ (else $`\mathbf{G}`$ is vacuous), reduce a cover $`(g^n)`$ modulo $`N`$ so $`g^n_r \in M`$, pick a countable sample $`C`$ meeting every trapped cell with arity-1 density, and rescale each $`g^n`$ so that $`\sup_n \|g^n_r\| < \infty`$ for every $`r \in \Gamma(C)`$ (enumerating $`\Gamma(C)`$ as $`(r_j)`$ and dividing $`g^n`$ by $`1 + \max_{j \le n}\|g^n_{r_j}\|`$). Fix any $`r \notin \Gamma(C)`$ (hence free) and any $`r_0 \in \Gamma(C)`$. For every $`n`$, $`x_\mu \cdot g^n_r \ge x_\mu \cdot g^n_{\Gamma(\mu)}`$ bounds $`x_\mu \cdot g^n_r`$ below uniformly on $`C`$, while $`x_\mu \cdot g^n_r \le x_\mu \cdot g^n_{r_0}`$ bounds $`x_\mu \cdot g^n_r`$ above uniformly on $`\Gamma^{-1}(r)`$. If $`\|g^n_r\|`$ were unbounded, any unit cluster point $`v \in M`$ of $`g^n_r/\|g^n_r\|`$ would satisfy $`x_\mu \cdot v \ge 0`$ on $`\mathcal{P}`$ (by density of $`C`$) and $`x_\mu \cdot v \le 0`$ on $`\Gamma^{-1}(r)`$, contradicting that $`\Gamma^{-1}(r)`$ is free. Hence every occupied row norm $`\sup_n \|g^n_r\|`$ is finite, bounding $`\int |g^n_r|\,d\mu \le \|g^n_r\|`$ uniformly in $`n`$ (thus $`\sigma`$-bounded), and Theorem [2](PAPER.pdf#page=6)(1) yields $`\mathbf{G}`$. ◻

</div>

<div id="thm:positive" class="theorem">

**Theorem 4** (One-Dimensional, Countably Controlled, and Sub-Continuum Convex Regimes).

1.  **One-dimensional affine families and binary alphabets.* Suppose there exists $`u \in V_{\mathcal{P}}`$ such that every measurable $`f : Y \to \mathbb{R}`$ admits $`a,b \in \mathbb{R}`$ with $`\int f\,d\mu = a + b\int u\,d\mu`$ whenever $`f`$ is $`\mu`$-integrable. Put $`x(\mu) = \int u\,d\mu`$, and let $`I_r = \{t \in \mathbb{R}: \exists \alpha,\beta \in \Gamma^{-1}(r),\ x(\alpha) \le t \le x(\beta)\}`$. Then all four conditions $`\mathbf{G}, \mathbf{S}, \mathbf{I}, \mathbf{C}`$ are equivalent, and they hold if and only if $`x(\mu) \notin \overline{I_r}`$ for every $`\mu \in \mathcal{P}`$ and every $`r \neq \Gamma(\mu)`$. In particular, every subfamily $`\mathcal{P}`$ on $`|Y| = 2`$ satisfies this hypothesis and enjoys complete collapse.*

2.  **Countably controlled families.* If $`(Y,\mathcal{A})`$ is countably generated, $`\Gamma(\mathcal{P})`$ is countable, and there exist $`(\mu_k)_{k \in \mathbb{N}} \subseteq \mathcal{P}`$ such that every $`\mu \in \mathcal{P}`$ satisfies $`\mu \le c\,\mu_k`$ for some $`k \in \mathbb{N}`$ and finite $`c > 0`$, then $`\mathbf{G} \Leftrightarrow \mathbf{S} \Leftrightarrow \mathbf{I} \Leftrightarrow \mathbf{C}`$. (The same collapse holds on any finite alphabet with countable $`\Gamma(\mathcal{P})`$ regardless of convexity.)*

3.  **Convex families below continuum.* If $`\mathcal{P}`$ is convex on arbitrary $`(Y,\mathcal{A})`$ and $`\mathcal{R}`$ and $`\Gamma`$ satisfies $`\mathbf{C}`$, then either $`\Gamma`$ is constant or there exists an injection $`\mathbb{R}\hookrightarrow \Gamma(\mathcal{P})`$. Hence whenever $`|\Gamma(\mathcal{P})| < \mathfrak{c}`$, $`\mathbf{G} \Leftrightarrow \mathbf{S} \Leftrightarrow \mathbf{I} \Leftrightarrow \mathbf{C} \Leftrightarrow (\Gamma \text{ is constant})`$.*

</div>

<div class="proof">

*Proof.* (1) If $`x(\mu)`$ lies in the closure of the interval spanned by a rival cell $`\Gamma^{-1}(r)`$, pick $`(\alpha_n),(\beta_n)`$ in $`\Gamma^{-1}(r)`$ with $`x(\alpha_n) \le t_n \le x(\beta_n)`$ and $`t_n \to x(\mu)`$; on this countable set, the affine expected gap between $`\Gamma(\mu)`$ and $`r`$ is negative at $`x(\mu)`$ and positive at $`t_n`$, contradicting $`t_n \to x(\mu)`$. Conversely, call $`t \in \mathbb{R}`$ a *cut* if $`t`$ lies in no open span $`I_r^\circ = \{s : \exists \alpha,\beta \in \Gamma^{-1}(r),\, x(\alpha) < s < x(\beta)\}`$. The open sets $`I_r^\circ`$ are pairwise disjoint by the closed-span condition; hence for $`\Gamma(\mu) \neq \Gamma(\nu)`$ with $`x(\mu) < x(\nu)`$, connectedness of $`(x(\mu),x(\nu))`$ gives a cut $`t \in (x(\mu),x(\nu))`$ (otherwise $`(x(\mu),x(\nu)) \subseteq I_r^\circ \subseteq I_r`$ for one $`r`$, placing both $`x(\mu)`$ and $`x(\nu)`$ in $`\overline{I_r}`$). Each cut $`t`$ yields a weak hinge loss assigning $`t - u`$ to reports with a law above $`t`$ and $`0`$ otherwise. If $`\Gamma`$ is constant, the zero loss suffices; otherwise the set of cuts is nonempty and choosing a countable dense sequence of cuts $`(t_n)`$ (in the subspace topology on cuts) gives a countable cover $`(g^n)`$ satisfying $`\int |g^n_r|\,d\mu \le |t_n| + \int |u|\,d\mu`$. Taking $`B^k_n = |t_n| + k`$ shows the cost matrix is $`\sigma`$-bounded, so Theorem [2](PAPER.pdf#page=6)(1) elicits $`\Gamma`$.

\(2\) Since $`(Y,\mathcal{A})`$ is countably generated, each $`L^1(\mu_k)`$ is separable, so $`\prod_{r \in \Gamma(\mathcal{P})} \prod_{k \in \mathbb{N}} L^1(\mu_k)`$ is second-countable. Pull back this topology to $`V_{\mathcal{P}}^{\Gamma(\mathcal{P})}`$. Domination makes every expectation $`g \mapsto \int g_r\,d\mu`$ continuous, so each violation $`\{g : d_{\mu,\nu}(g) < 0\}`$ is open. Countably many violations cover all violations; combining their endpoints with $`(\mu_k)`$ (which determines integrability on $`\mathcal{P}`$) and a target move yields a countable $`\mathcal{Q}\subseteq \mathcal{P}`$ whose eliciting loss is globally weak and exposes the move, proving $`\mathbf{I}`$. Restricting the same topology to weak losses gives a countable dense cover $`\mathbf{S}`$, and damping the $`n`$-th witness by $`2^{-n}/(1 + \sum_{k,j \le n} \|g^n_{r_j}\|_{L^1(\mu_k)})`$ controls every $`L^1(\mu)`$ norm by domination, giving $`\mathbf{G}`$.

\(3\) For $`\Gamma(\mu_0) \neq \Gamma(\mu_1)`$, put $`\gamma(t) = \Gamma((1-t)\mu_0 + t\mu_1)`$ on $`[0,1]`$. On countable subsets of $`[0,1]`$, $`\mathbf{C}`$ gives affine expected losses in $`t`$; testing sequences and triples shows each fiber $`\gamma^{-1}(r)`$ is a closed interval. By connectedness of $`[0,1]`$, any two distinct fibers $`[a_1,b_1] < [a_2,b_2]`$ leave a gap $`(b_1,a_2)`$ not covered by one closed interval, hence containing a third fiber strictly between them. Order-embedding $`\mathbb{Q}`$ into fiber representatives $`e : \mathbb{Q}\hookrightarrow [0,1]`$ and setting $`c(u) = \sup\{e(q) : q < u\}`$ injects $`\mathbb{R}\hookrightarrow \Gamma(\mathcal{P})`$: for $`u < v`$, rationals $`u < a < b < v`$ give $`c(u) \le e(a) < e(b) \le c(v)`$, so fiber convexity forces $`\gamma(c(u)) \neq \gamma(c(v))`$ (else $`e(a),e(b)`$ share a fiber). ◻

</div>

# The Closed Nine-Outcome Simplex Counterexample

We now construct the main counterexample separating $`\mathbf{S}`$ from $`\mathbf{G}`$ on a full closed finite simplex.

<div id="thm:nine" class="theorem">

**Theorem 5** (Closed Nine-Outcome Simplex Counterexample). *On the full closed probability simplex $`\Delta_9`$ over nine outcomes:*

1.  *There exists a property $`\Gamma : \Delta_9 \to \mathcal{R}`$ such that:*

    - *for every $`\mu,\nu \in \Delta_9`$ with $`\Gamma(\mu) \neq \Gamma(\nu)`$, some weak loss is strict in *both* directions at $`\mu`$ and $`\nu`$ (hence $`\mathbf{I}`$, $`\mathbf{C}`$, and—by Theorem [2](PAPER.pdf#page=6)(2)—$`\mathbf{S}`$ all hold);*

    - *$`\Gamma`$ is not elicitable ($`\mathbf{G}`$ fails), and every countable cover of $`\Gamma`$ fails $`\sigma`$-boundedness of vertex regrets.*

2.  *Two-sided strict weak separation (hence $`\mathbf{I}, \mathbf{C}`$) and failure of $`\mathbf{G}`$ transfer to all probability measures on any measurable space $`(Y,\mathcal{A})`$ with nine distinct measurable singletons, and to any family closed under the prescribed mixtures of nine laws separated by eight measurable sets $`E_1,\dots,E_8`$ with $`\mu_j(E_i) = \mathbf{1}_{j=i}`$.*

3.  *Since $`|\mathcal{R}| \le \mathfrak{c}`$, composing $`\Gamma`$ with any injection $`\mathcal{R}\hookrightarrow \mathbb{R}`$ yields a scalar real-valued property $`\tilde{\Gamma} : \Delta_9 \to \mathbb{R}`$ with the same properties under the topology-free report convention of [1](PAPER.pdf#page=2). (An analytic remark in Section [7](PAPER.pdf#page=15), outside the Lean audit, shows that $`\Gamma`$ already admits a *Borel-measurable* scalar encoding into $`\mathbb{R}`$, whereas no *continuous* scalar counterexample exists on any closed simplex $`\Delta_k`$.)*

</div>

#### Geometric blueprint.

Throughout this section we maximize affine scores ($`S_r = -L_r`$) and write $`F(z) = \sup_r S_r(z)`$ for the convex potential on the half-space $`D = \{z \in \mathbb{R}^8 : t \ge 0\}`$ embedded affinely in $`\Delta_9`$. Four ingredients drive the proof:

1.  *Compact-to-domain extension (Lemma [1](PAPER.pdf#page=10)).* We define countably many affine score menus with unique optima on a compact test set $`K \subset D`$, close each label class by its closed convex hull, and assign exterior points unique fresh labels; compact separation gives two-sided strict weak separation across all of $`D`$.

2.  *Perturbation-invariant base charts force quadratic curvature (Lemma [2](PAPER.pdf#page=12)).* On the boundary $`t=0`$, countably many colors $`m \in \mathbb{N}`$ sit along the moment curve $`v_m = (1, 2^{-m}, 2^{-2m}) \in \mathbb{R}^3`$ (converging to $`v_\infty=(1,0,0)`$ to preserve compactness, while quadratic functionals $`\ell_m`$ linearly isolate each color). Each base point has coordinates $`(x,p,q) \in [0,1]^3`$ and auxiliary perturbations $`(A,B) \in [0,1]^2`$ that leave its label invariant. Having the same supporting affine row at $`(A,B) \in \{(0,0),(1,0),(0,1)\}`$ forces $`p \mapsto F(\mathrm{base}_m(x,p,0))`$ to be exactly quadratic on dyadic scales with curvature $`C_m > 0`$ independent of $`x`$.

3.  *Lifted points transfer quadratic undershoot to the boundary line $`t=0`$.* Along the central line $`(x,0,\dots,0,0)`$ we place dense dyadic sites $`(c_i)`$ of color $`m_i`$ and scale $`e_i = 2^{-n_i}`$, and add lifted points $`T_i = (c_i, 0, \dots, 0, h_i)`$ at cubic height $`h_i = e_i^3 \ll e_i^2`$. An open-patch fee $`b_m(u,p) = 2/e_i`$ forces $`T_i`$ to share the label of $`\mathrm{base}_{m_i}(c_i, e_i, 0)`$.

4.  *Baire category contradiction on vertical slopes.* Quadratic curvature makes the optimal row at $`T_i`$ undershoot $`F(c_i,0,\dots,0,0)`$ by at least $`C_{m_i} e_i^2`$, across a vertical lift of height only $`h_i = e_i^3`$ (Figure [2](PAPER.pdf#page=10)); their ratio demands slopes of order $`e_i^2/e_i^3 = 1/e_i \to \infty`$. Because every boundary point $`(x,0,\dots,0)`$ would carry some finite vertical slope bound $`N(x)`$ if a global loss existed, the Baire category theorem traps a nonempty open interval $`I_0 \subseteq (0,1)`$ under a single common finite bound $`N`$, forcing $`(1-h_i)C_m e_i^2 \le 2 N h_i = 2 N e_i^3`$ and hence $`C_m \le 4 N e_i \to 0`$, contradiction.

<figure id="fig:slope">

<figcaption>Why no countable menu can be combined into a single real-valued loss on <span class="math inline"><em>Δ</em><sub>9</sub></span> (Theorem [5](PAPER.pdf#page=9)). At site <span class="math inline"><em>c</em><sub><em>i</em></sub></span> of scale <span class="math inline"><em>e</em><sub><em>i</em></sub> = 2<sup>−<em>n</em><sub><em>i</em></sub></sup></span>, quadratic curvature forces a score gap of order <span class="math inline"><em>e</em><sub><em>i</em></sub><sup>2</sup></span> across a lift of cubic height <span class="math inline"><em>h</em><sub><em>i</em></sub> = <em>e</em><sub><em>i</em></sub><sup>3</sup></span>, demanding vertical slopes of order <span class="math inline">1/<em>e</em><sub><em>i</em></sub> → ∞</span>. A single global loss would induce a finite vertical slope at every boundary point, and Baire category would yield a common finite bound <span class="math inline"><em>N</em></span> on an open interval <span class="math inline"><em>I</em><sub>0</sub></span>, contradicting <span class="math inline">1/<em>e</em><sub><em>i</em></sub> → ∞</span>.</figcaption>
</figure>

<div id="lem:ext" class="lemma">

**Lemma 1** (Compact-to-Domain Extension). *Let $`K`$ be a compact subset of a finite-dimensional convex domain $`D \subseteq \mathbb{R}^d`$. Suppose each $`m \in M`$ indexes a menu of affine scores on $`\mathbb{R}^d`$ whose supremum $`F_m(z)`$ is finite and attained at every $`z \in D`$, with a unique optimal index $`r_m(z) \in T`$ for each $`z \in K`$. Put $`r(z) = (r_m(z))_{m \in M}`$ on $`K`$, let $`H_b = \overline{\operatorname{conv}}\{z \in K : r(z) = b\}`$ for $`b \in T^M`$, and define $`\Lambda : D \to T^M \sqcup D`$ by $`\Lambda(z) = b`$ if $`z \in H_b`$ and $`\Lambda(z) = z`$ otherwise. Then the hulls $`H_b`$ are pairwise disjoint, $`\Lambda`$ agrees with $`r`$ on $`K`$, and every pair $`x,y \in D`$ with $`\Lambda(x) \neq \Lambda(y)`$ admits a weakly truthful family of affine scores on $`D`$ strict in both directions at $`x`$ and $`y`$.*

</div>

<div class="proof">

*Proof.* *Case 1: Distinct hulls.* Each fiber $`K_b = \{z \in K : r(z) = b\}`$ is closed in compact $`K`$, hence compact. If $`b \neq b'`$, choose $`m`$ with $`b_m \neq b'_m`$. Then $`S_{m,b_m} - S_{m,b'_m} > 0`$ on compact $`K_b`$, so it has a positive minimum on $`K_b`$ and hence on $`H_b`$; conversely, $`S_{m,b'_m} > S_{m,b_m}`$ on $`H_{b'}`$. Thus $`H_b \cap H_{b'} = \emptyset`$. Assigning $`S_{m,b_m}`$ to each hull $`H_b`$ and any optimal row of menu $`m`$ to exterior points separates $`H_b`$ and $`H_{b'}`$ strictly in both directions.

*Case 2: An exterior point.* Suppose $`x \in D`$ lies outside every hull $`H_b`$ and $`\Lambda(y) \neq \Lambda(x)`$. For each $`m \in M`$, pick an optimal row $`A_m`$ of menu $`m`$ at $`x`$. The simultaneous contact set $`C_x = \{z \in K : \forall m,\, F_m(z) = A_m(z)\}`$ lies in at most one fiber $`K_b`$ (by uniqueness on $`K`$), so $`x \notin \overline{\operatorname{conv}}(C_x)`$. Choose an affine functional $`\psi`$ with $`\psi(x) > 0 > \psi(z)`$ on $`C_x`$ ($`\psi \equiv 1`$ if $`C_x = \emptyset`$). The compact set $`K_+ = K \cap \{\psi \ge 0\}`$ is covered by the sets $`\{F_m > A_m\}`$, which are open by lower semicontinuity of $`F_m`$; extract a finite subcover $`M_0 \subset M`$ and set $`F = \sum_{m \in M_0} F_m`$ and $`A = \sum_{m \in M_0} A_m`$. As a lower semicontinuous function strictly positive on compact $`K_+`$, $`F - A`$ has a positive minimum $`\delta > 0`$ on $`K_+`$ (when $`K_+ \neq \emptyset`$). Pick $`\eta > 0`$ small enough that $`B = A + \eta \psi`$ satisfies $`B < F`$ on $`K`$ while $`B(x) > F(x)`$. Since $`x \neq y`$, choose an affine functional $`\phi`$ with $`\phi(x) < 0 < \phi(y)`$ and set $`B' = B + \varepsilon \phi`$ with $`\varepsilon > 0`$ small enough that $`B' < F`$ on compact $`K`$ while $`B'(x) < B(x)`$ and $`B'(y) > B(y)`$. Enlarge the finite-sum menu $`\{\sum_{m \in M_0} S_{m,t_m}\}`$ by adding $`B`$ and $`B'`$. On every hull $`H_b`$, its assigned finite-sum row strictly beats both $`B`$ and $`B'`$ (by affine comparison on compact $`K_b`$). Assign $`B`$ to $`x`$, any optimal row of the enlarged menu to every other exterior point, and the assigned finite-sum row to each hull. At $`x`$, $`B`$ strictly beats every other row; at $`y`$, its optimal row is at least $`B'(y) > B(y)`$ (if $`y`$ is exterior) or strictly beats $`B(y)`$ (if $`y \in H_b`$). ◻

</div>

#### Dyadic sites, menus, and compact test set.

Fix a sequence of anchors $`(a_m)_{m \in \mathbb{N}}`$ dense in $`(0,1)`$ and enumerate $`\mathbb{N}^2`$ by $`i \mapsto (m_i, k_i)`$, calling $`m_i`$ the *color* of site $`i`$. Recursively choose integers $`n_i > i`$ and set
``` math
e_i = 2^{-n_i}, \qquad c_i = a_{m_i} + 8 e_i, \qquad h_i = e_i^3, \qquad J_i = (c_i - 2e_i,\, c_i + 2e_i),
```
taking $`n_i`$ large enough that $`c_i \in (0,1)`$ and, for every $`j < i`$: (i) $`2e_i < e_j`$, (ii) $`c_j \notin J_i`$, and (iii) if $`c_i \in J_j`$ then $`|c_i - c_j| + 2e_i \le 2e_j`$. Since $`J_i = (a_{m_i} + 6e_i, a_{m_i} + 10e_i)`$ shrinks into $`(a_{m_i}, a_{m_i}+\varepsilon)`$, such $`n_i`$ exists at each step. Same-color intervals $`J_i`$ are pairwise disjoint (if $`j < i`$ and $`m_i = m_j`$, then $`c_i + 2e_i = a_{m_i} + 10e_i < a_{m_i} + 6e_j = c_j - 2e_j`$). Whenever $`i \neq j`$ and $`c_i \in J_j`$, we have $`j < i`$, hence $`2e_i < e_j`$, $`m_i \neq m_j`$, and $`\operatorname{dist}(c_i, \mathbb{R}\setminus J_j) \ge 2e_i`$. Every nonempty open subinterval of $`(0,1)`$ contains some anchor $`a_m`$ and thus sites $`c_i`$ of color $`m`$ with arbitrarily small $`e_i`$.

In $`\mathbb{R}^8`$, write coordinates as $`z = (x, y_0, y_1, y_2, \zeta, A, B, t)`$ with $`y = (y_0,y_1,y_2) \in \mathbb{R}^3`$ and $`D = \{t \ge 0\}`$. Put $`s_m = 2^{-m}`$, $`v_m = (1, s_m, s_m^2)`$ for $`m \in \mathbb{N}`$, and $`v_\infty = (1,0,0)`$. Let $`\ell_m : \mathbb{R}^3 \to \mathbb{R}`$ be the linear functional representing $`s \mapsto 1 - (s - s_m)^2/(s_m - s_{m+1})^2`$, so $`\ell_m(v_m) = 1`$ and $`\ell_m(v_j) \le 0`$ for all $`j \in (\mathbb{N}\cup \{\infty\}) \setminus \{m\}`$. Set
``` math
P_m(y,\zeta) = \ell_m(y) - y_0 + \zeta, \qquad Q_m(y,\zeta) = \ell_m(y) - \zeta.
```
On $`y = (P+Q)v_j`$, $`\zeta = P`$ ($`P,Q \ge 0`$), these equal $`(P,Q)`$ when $`j=m`$ and are both nonpositive when $`j \neq m`$. For each color $`m \in \mathbb{N}`$, menu $`m`$ has compact report cube $`(u,p,q) \in [0,1]^3`$ and affine score
``` math
S_{m,(u,p,q)}(z) = 2ux - u^2 + 2p P_m(y,\zeta) + 2q Q_m(y,\zeta) - p^2 - q^2 - A p^2 - B(p+q)^2 - t\,b_m(u,p),
```
where $`b_m(u,p) = 2/e_i`$ if some site $`i`$ of color $`m`$ has $`u \in J_i`$ and $`p < e_i`$, and $`b_m(u,p) = 0`$ otherwise. By same-color disjointness, $`b_m`$ is well-defined, nonnegative, and lower semicontinuous on $`[0,1]^3`$; thus $`S_{m,\cdot}(z)`$ is upper semicontinuous and attains its finite maximum on $`[0,1]^3`$ for every $`z \in D`$.

Define the test set $`K \subset D`$ to contain:

1.  *Base points:* for $`j \in \mathbb{N}\cup \{\infty\}`$ and $`(x,p,q,A,B) \in [0,1]^5`$, put $`\mathrm{base}(j,x,p,q,A,B)`$ by
    ``` math
    P = (1+A)p + B(p+q), \quad Q = q + B(p+q), \quad y = (P+Q)v_j, \quad \zeta = P, \quad t = 0.
    ```
    For $`m = j`$, $`S_{m,(x,p,q)}(z) - S_{m,(u,r,s)}(z) = (u-x)^2 + (1+A)(r-p)^2 + (s-q)^2 + B(r+s-p-q)^2`$, uniquely maximized at $`(x,p,q)`$. For $`m \neq j`$, $`P_m, Q_m \le 0`$ and $`A,B \ge 0`$ give unique maximizer $`(x,0,0)`$. Hence the label of $`\mathrm{base}(j,x,p,q,A,B)`$ is independent of $`(A,B)`$.

2.  *Lifted points:* for each $`i \in \mathbb{N}`$, put $`T_i = (c_i, 0, 0, 0, 0, 0, 0, h_i)`$. Maximizing menu $`m`$ at $`T_i`$ minimizes $`(u-c_i)^2 + p^2 + q^2 + h_i b_m(u,p)`$ over $`[0,1]^3`$. For $`m = m_i`$, $`(c_i, e_i, 0)`$ gives cost $`e_i^2`$; any point with $`p < e_i`$ either stays in $`J_i`$ (cost $`\ge h_i(2/e_i) = 2e_i^2`$) or leaves $`J_i`$ (cost $`\ge 4e_i^2`$). For $`m \neq m_i`$, if $`c_i`$ lies outside all patches of color $`m`$ then $`(c_i,0,0)`$ costs $`0`$; otherwise $`c_i \in J_k`$ for a unique site $`k`$ of color $`m`$, with $`2e_i < e_k`$ and $`\operatorname{dist}(c_i, \mathbb{R}\setminus J_k) \ge 2e_i`$. Inside $`J_k \times [0,e_k)`$ the unique minimum is $`2e_i^3/e_k < e_i^2`$ at $`(c_i,0,0)`$, while leaving $`J_k`$ in $`u`$ costs $`\ge 4e_i^2`$ and leaving $`[0,e_k)`$ in $`p`$ costs $`\ge e_k^2 > 4e_i^2`$. Therefore $`\Lambda(T_i) = \Lambda(\mathrm{base}(m_i, c_i, e_i, 0, 0, 0))`$.

Because the base set is the continuous image of $`(\{0\} \cup \{2^{-m}\}) \times [0,1]^5`$ and $`h_i \to 0`$, $`K`$ is compact; moreover $`K \subseteq [0,8]^8`$ since $`P \le 4`$, $`Q \le 3`$, and $`P+Q \le 7`$.

<div id="lem:quad" class="lemma">

**Lemma 2** (Calculus-Free Quadratic Rigidity). *Suppose a strictly truthful family of affine scores on $`[0,8]^8`$ elicits $`\Lambda`$, with convex potential $`F`$. Fix $`m \in \mathbb{N}`$ and put $`f(x,p,q) = F(\mathrm{base}(m,x,p,q,0,0))`$. Then there exists $`C_m > 0`$ such that for all $`x \in [0,1]`$ and every dyadic $`e = 2^{-n}`$,
``` math
f(x,0,0) - 2f(x,e/2,0) + f(x,e,0) = C_m e^2.
```*

</div>

<div class="proof">

*Proof.* First observe that if $`G_1, G_2 : [0,1] \to \mathbb{R}`$ share a supporting slope function $`d : [0,1] \to \mathbb{R}`$ with $`(b-a)d(a) \le G_j(b) - G_j(a)`$ for all $`a,b \in [0,1]`$, then $`|(G_1-G_2)(b)-(G_1-G_2)(a)| \le (b-a)(d(b)-d(a))`$ for $`a < b`$; subdividing $`[0,1]`$ into $`2^r`$ equal intervals and summing gives $`|(G_1-G_2)(1)-(G_1-G_2)(0)| \le 2^{-r}(d(1)-d(0)) \to 0`$, so $`G_1(1)-G_1(0) = G_2(1)-G_2(0)`$.

Write $`k(x,p,q) = F(\mathrm{base}(m,x,p,q,1,0))`$ and $`\ell(x,p,q) = F(\mathrm{base}(m,x,p,q,0,1))`$. Because $`\Lambda`$ is independent of $`(A,B)`$, the same affine row supports $`F`$ on all three charts at $`(x,p,q)`$. Along lines varying $`x`$ or $`q`$, the displacement in $`k`$ matches $`f`$, so $`k - f`$ is constant in $`x,q`$; along lines varying $`p`$, the $`(y,\zeta)`$-displacement in $`k`$ doubles, so $`k - 2f`$ is constant in $`p`$. Eliminating $`k`$ gives $`f(x,p,q) = f(x,0,q) + g(p)`$ with $`g(p) = f(0,p,0) - f(0,0,0)`$ independent of $`(x,q)`$ and $`g(0)=0`$. Similarly, in chart $`\ell`$, along $`(p,q)`$ variations $`(t,-t)`$ the displacement matches $`f`$ ($`\ell - f`$ constant), while along $`(t,t)`$ the $`(y,\zeta)`$-displacement triples ($`\Delta P=\Delta Q=3t`$, $`\ell - 3f`$ constant). Thus $`f(x,p+t,q+t) - f(x,p,q)`$ depends only on $`p+q`$ and $`t`$. Comparing $`(p,q)`$ with $`(p+q,0)`$ and subtracting the $`p=0`$ case yields
``` math
D_t(p+q) = D_t(p) + D_t(q), \qquad D_t(p) := g(p+t) - g(p) - g(t) \qquad (p,q,t \ge 0,\ p+q+t \le 1).
```
Since $`D_t(p) = D_p(t)`$, $`D`$ is bi-additive, so $`D_{2v}(2v) = 4 D_v(v)`$ whenever $`4v \le 1`$. By induction, $`f(x,0,0) - 2f(x,e/2,0) + f(x,e,0) = D_{e/2}(e/2) = C_m e^2`$ for every $`e = 2^{-n}`$, where $`C_m := D_{1/2}(1/2)`$. Finally, evaluating the optimal affine row at $`p=1/2`$ against the distinct labels at $`p=0`$ and $`p=1`$ gives strict inequalities whose average is $`C_m > 0`$. ◻

</div>

<div class="proof">

*Proof of Theorem [5](PAPER.pdf#page=9).* *Step 1 (Baire contradiction on $`[0,8]^8`$).* Suppose a strictly truthful family of affine scores on $`[0,8]^8`$ elicits $`\Lambda`$, with convex potential $`F`$. Put $`U(x,t) = F(x,0,\dots,0,t)`$ for $`x \in (0,1)`$, $`t \in [0,1]`$. Each horizontal slice $`x \mapsto U(x,t)`$ is finite and convex on $`(0,1)`$, hence continuous. At each $`x \in (0,1)`$, the finite supporting row at $`t=0`$ supplies an integer $`N \in \mathbb{N}`$ such that $`U(x,1) - U(x,0) \le N`$ and $`U(x,t) \ge U(x,0) - Nt`$ for all $`t \in [0,1]`$. The set $`E_N \subseteq (0,1)`$ of such $`x`$ is closed in $`(0,1)`$ and $`\bigcup_{N \in \mathbb{N}} E_N = (0,1)`$. By Baire category, some $`E_N`$ contains a nonempty open interval $`I_0 \subseteq (0,1)`$.

Pick a color $`m`$ with anchor $`a_m \in I_0`$. For any site $`i`$ of color $`m`$ with $`c_i \in I_0`$, let $`R`$ be the optimal affine score at $`T_i`$. Since $`\Lambda(T_i) = \Lambda(\mathrm{base}(m,c_i,e_i,0,0,0))`$, $`R`$ equals $`f(c_i,e_i,0)`$ at $`p=e_i`$ and is at most $`f(c_i,e_i/2,0)`$ at $`p=e_i/2`$. By affinity of $`R`$ and Lemma [2](PAPER.pdf#page=12),
``` math
R(c_i,0,\dots,0,0) = 2R(\mathrm{base}(m,c_i,e_i/2,0,0,0)) - R(\mathrm{base}(m,c_i,e_i,0,0,0)) \le U(c_i,0) - C_m e_i^2.
```
At $`t=1`$, $`R(c_i,0,\dots,0,1) \le U(c_i,1) \le U(c_i,0) + N`$. Interpolating linearly to $`T_i`$ at height $`h_i \in (0,1/2]`$ yields
``` math
U(c_i,0) - N h_i \le U(c_i,h_i) = R(T_i) \le U(c_i,0) - (1-h_i) C_m e_i^2 + N h_i,
```
whence $`(1-h_i)C_m e_i^2 \le 2 N h_i = 2 N e_i^3`$. Since $`1 - h_i \ge 1/2`$, $`C_m \le 4 N e_i`$; sending $`e_i \downarrow 0`$ forces $`C_m \le 0`$, contradicting Lemma [2](PAPER.pdf#page=12).

*Step 2 (Embedding in $`\Delta_9`$, general spaces, and scalar reports).* Embed $`[0,8]^8 \hookrightarrow \Delta_9`$ via $`w(z) = (1 - \frac{1}{64}\sum_{j=1}^8 z_j, z_1/64, \dots, z_8/64)`$ and decode $`\pi : \Delta_9 \to D`$ by $`\pi(\mu) = (64\,\mu(\{1\}),\dots,64\,\mu(\{8\}))`$, so $`\pi(\mu)_8 \ge 0`$ everywhere and $`\pi(w(z)) = z`$. Setting $`\Gamma = \Lambda \circ \pi : \Delta_9 \to \mathcal{R}`$ with $`\mathcal{R}= ([0,1]^3)^{\mathbb{N}} \sqcup D`$ pulls back Lemma [1](PAPER.pdf#page=10) to give two-sided strict weak separation on $`\Delta_9`$ (hence $`\mathbf{I}`$, $`\mathbf{C}`$, and $`\mathbf{S}`$ by Theorem [2](PAPER.pdf#page=6)(2)), whereas any eliciting loss on $`\Delta_9`$ evaluates via $`w`$ as a strictly truthful affine family on $`[0,8]^8`$, contradicting Step 1. By Theorem [2](PAPER.pdf#page=6)(2), every cover of $`\Gamma`$ fails $`\sigma`$-boundedness of vertex regrets. The same decoding $`\mu \mapsto (64\,\mu(E_1),\dots,64\,\mu(E_8))`$ transfers the result to any family containing all $`w(z)`$-mixtures of nine laws separated by eight measurable sets $`E_1,\dots,E_8`$ (in particular, all laws on any space with nine measurable singletons). Finally, $`|\mathcal{R}| = |([0,1]^3)^{\mathbb{N}}| + |D| = \mathfrak{c}`$, so composing $`\Gamma`$ with any injection $`\mathcal{R}\hookrightarrow \mathbb{R}`$ proves (3). ◻

</div>

# Low-Dimensional Finite-Alphabet Sharp Separations

<div id="thm:three" class="theorem">

**Theorem 6** (Sharp Three-Outcome Nonconvex Threshold). *Let $`C \subset [0,1]`$ be the middle-thirds Cantor set, $`d(x) = \operatorname{dist}(x,C)`$, and $`h(x) = 1 + d(x)`$. Define the compact nonconvex family $`\mathcal{P}_{\mathrm{C}} \subset \operatorname{int}(\Delta_3)`$ of laws
``` math
\mu(x,\sigma) = \frac{1}{12}\bigl(4+x,\ 4+\sigma h(x),\ 4-x-\sigma h(x)\bigr), \qquad x \in [0,1],\ \sigma \in \{-1,+1\}.
```
For any $`S \subseteq C`$, set $`\Gamma_S(\mu(x,\sigma)) = (x,\sigma)`$ if $`x \in S`$ and $`(x,-1)`$ otherwise. Then $`\Gamma_S`$ satisfies $`\mathbf{I}`$ and $`\mathbf{C}`$, and $`\mathbf{G} \Leftrightarrow \mathbf{S} \Leftrightarrow (S \text{ is countable})`$. Taking $`S = C`$ gives a Borel separation strictly inside $`\Delta_3`$.*

</div>

<div class="proof">

*Proof.* Maximize affine scores $`ax + by + c`$ on $`(x,y) \in [0,1] \times [-2,2]`$. The menu $`2ux - u^2`$ exposes all distinct-$`x`$ moves. For each $`u \in S`$, assign $`u-x`$ to reports with first coordinate $`< u`$, $`x-u`$ to those $`> u`$, $`y-1`$ to $`(u,+1)`$, and $`-y-1`$ to $`(u,-1)`$. Everywhere on the two graphs, $`\pm h(x) - 1 \le d(x) \le |x-u|`$ (as $`u \in C`$), with equality at $`x=u`$ for the matching sign and gap $`2`$ for the opposite sign. Thus $`\mathbf{I}`$ (and $`\mathbf{C}`$) always hold. If $`S`$ is countable, these menus form a countable cover with $`|a|,|b|,|c| \le 2`$ on occupied reports (outcome losses bounded by $`26`$), so a geometrically weighted sum elicits $`\Gamma_S`$.

Conversely, for any weak score menu $`f`$, write $`a_\pm(x)x + b_\pm(x)y + c_\pm(x)`$ for the row at $`(x,\pm h(x))`$, and put $`A(x) = a_+(x)+a_-(x)`$, $`B(x) = b_+(x)-b_-(x)`$. Within-column comparisons give $`B \ge 0`$ (strict whenever the split at $`x`$ is exposed) and $`B(x)d(x) = 0`$. Summing the four weak comparisons $`(x,+1)\leftrightarrow(t,+1)`$ and $`(x,-1)\leftrightarrow(t,-1)`$ cancels all intercepts and yields
``` math
(A(t)-A(x))(t-x) \ge B(x)d(t) + B(t)d(x) \ge 0,
```
so $`A`$ is nondecreasing on $`[0,1]`$. For $`x \in S \subseteq C`$ and any $`n \in \mathbb{N}`$, let $`t`$ be the midpoint of the length-$`3^{-n}`$ Cantor interval containing $`x`$; then $`|t-x| \le 3^{-n}`$ and $`d(t) \ge 3^{-n}/6`$, forcing $`|A(t)-A(x)| \ge B(x)/6`$. Every exposed split is a discontinuity of the monotone function $`A`$, of which there are at most countably many. Hence $`\mathbf{S}`$ implies $`S`$ is countable. ◻

</div>

<div id="thm:four" class="theorem">

**Theorem 7** (Separating $`\mathbf{I} \not\Rightarrow \mathbf{S}`$ and $`\mathbf{S} \not\Rightarrow \mathbf{G}`$ Inside $`\operatorname{int}(\Delta_4)`$). *Let $`B = \{(x,y,z) \in [0,1]^3 : x^2 \le z\}`$ with parabolic rim $`r(x,y) = (x,y,x^2)`$, embedded affinely into $`\operatorname{int}(\Delta_4)`$ by $`w(x,y,z) = \frac{1}{20}(5+x, 5+y, 5+z, 5-x-y-z)`$. For any $`S \subseteq [0,1]`$, let $`\Gamma_S`$ collapse each rim segment $`r(x,[0,1])`$ to $`r(x,0)`$ when $`x \notin S`$ and keep every other point distinct. Then:*

1.  *$`\Gamma_S`$ satisfies $`\mathbf{I}`$ and $`\mathbf{C}`$ for every $`S \subseteq [0,1]`$.*

2.  *$`\Gamma_S`$ satisfies $`\mathbf{S}`$ if and only if $`S`$ is $`F_\sigma`$ (equivalently, $`\sigma`$-compact in $`[0,1]`$).*

3.  *$`\Gamma_S`$ satisfies $`\mathbf{G}`$ if and only if both $`S`$ and $`[0,1]\setminus S`$ are $`F_\sigma`$.*

*Taking $`D \subset [0,1]`$ countable dense, $`S = [0,1]\setminus D`$ separates $`\mathbf{I}`$ from $`\mathbf{S}`$, while $`S = D`$ separates $`\mathbf{S}`$ from $`\mathbf{G}`$, both with Borel split sets.*

</div>

<div class="proof">

*Proof.* Maximize affine scores on $`B`$.

*Necessity.* For any weak score $`f`$, let $`V_v(x)`$ be its optimal value at $`r(x,v)`$ ($`v \in \{0,1/2,1\}`$) and put $`G_f(x) = V_0(x) + V_1(x) - 2V_{1/2}(x) \ge 0`$. On a collapsed segment ($`x \notin S`$), $`G_f(x) = 0`$; exposing $`r(x,0)`$ against $`r(x,1/2)`$ forces $`G_f(x) > 0`$. For each $`n \in \mathbb{N}`$, the set
``` math
E_n = \bigl\{x \in [0,1] : \forall v \in \{0,1/2,1\},\ \forall u \in [0,1],\ V_v(x) \le V_v(u) + n\|r(x,v)-r(u,v)\|\bigr\}
```
is closed (as each $`V_v`$ is lower semicontinuous), and $`\bigcup_n E_n = [0,1]`$ (pick $`n`$ bounding the linear parts of the three winning rows at $`x`$). On each $`E_n`$, every $`V_v`$ is Lipschitz, so $`G_f|_{E_n}`$ is continuous. Thus $`\{G_f = 0\} = \bigcup_n (E_n \cap \{G_f = 0\})`$ and $`\{G_f > 0\} = \bigcup_{n,k} (E_n \cap \{G_f \ge 1/(k+1)\})`$ are $`F_\sigma`$. Hence $`\mathbf{S}`$ forces $`S = \bigcup_n \{G_{f^n} > 0\}`$ to be $`F_\sigma`$, and $`\mathbf{G}`$ forces both $`S`$ and $`S^c`$ to be $`F_\sigma`$.

*Sufficiency.* Put $`\delta(p) = z - x^2 \ge 0`$ and $`\tau(p) = \delta(p)/(2-y) \in [0,1]`$ for $`p=(x,y,z)\in B`$. For $`q=(u,v,w)\in B`$ with $`t = \tau(q)`$, define the affine score
``` math
A_q(p) = (3-2t)(2ux - u^2) + 2wz - w^2 + 2tz - t^2(2-y),
```
which is constant along each rim segment ($`t=0`$). Direct expansion gives
``` math
A_p(p) - A_q(p) = (3-2t)(x-u)^2 + (z-w)^2 + (2-y)(\tau(p)-t)^2 \ge 0,
```
vanishing for $`p \neq q`$ only on a common rim segment.

Now suppose $`S`$ and $`S^c`$ are both $`F_\sigma`$. Enumerate their closed pieces jointly as $`(K_j)_{j \in \mathbb{N}}`$, each lying wholly in $`S`$ or wholly in $`S^c`$, set $`j(x) = \min\{j : x \in K_j\}`$, and define $`H(x,y) = (1 - 2^{-j(x)}) + \mathbf{1}_S(x)\,2^{-j(x)} y^2/4 \in [0,1]`$, nondecreasing in $`j(x)`$. Let $`\mathcal{F}`$ be the set of affine planes
``` math
P_{a,b,u,v,R}(x,y,z) = a + b(2vy - v^2) - R(z - 2ux + u^2) \qquad (a,b,u,v \in [0,1],\ R \ge 0)
```
satisfying $`P_{a,b,u,v,R}(r(x,y)) \le H(x,y)`$ on $`[0,1]^2`$; note $`z - 2ux + u^2 = \delta(x,y,z) + (x-u)^2 \ge 0`$ and $`0 \in \mathcal{F}`$. At each $`r(u,v)`$, choosing $`a = 1 - 2^{-j(u)}`$, $`b = \mathbf{1}_S(u)\,2^{-j(u)}/4`$, and $`R \ge 0`$ with $`R(x-u)^2 \ge 1`$ on the disjoint closed set $`\bigcup_{j < j(u)} K_j`$ puts $`P_{a,b,u,v,R} \in \mathcal{F}`$ with value $`H(u,y) - b(y-v)^2`$ along its rim segment. At any bulk point ($`\delta(p) > 0`$), any plane in $`\mathcal{F}`$ scoring $`\ge 0`$ has $`R \le 2/\delta(p)`$, so $`\sup_{\mathcal{F}} P(p)`$ is attained on a compact coefficient set. Taking a maximizer in the bulk and the tangent plane on each rim report (with $`v=0`$ on collapsed segments) yields a weak score strict between distinct reports on the same rim segment; adding $`A`$ yields $`\mathbf{G}`$.

Finally, for any closed $`K \subseteq S`$, $`K^c`$ is open (hence $`F_\sigma`$), so the strict score for $`\Gamma_K`$ pulls back to a weak score for $`\Gamma_S`$ exposing every split in $`K`$. Taking $`K = \emptyset`$ or a singleton yields $`\mathbf{I}`$ (and $`\mathbf{C}`$) for arbitrary $`S`$, and covering an $`F_\sigma`$ set $`S = \bigcup_n K_n`$ yields $`\mathbf{S}`$. ◻

</div>

# Infinite-Alphabet Separations by Implication Broken

On infinite outcome spaces, measurability and integrability constraints break two further implications that collapse on finite alphabets with finitely many trapped cells. We organize these examples by the implication each breaks.

## Breaking $`\mathbf{C} \Rightarrow \mathbf{I}`$: Nonatomic Mass on $`\mathbb{R}`$

<div id="thm:atoms" class="theorem">

**Theorem 8** (Separating $`\mathbf{C}`$ from $`\mathbf{I}`$: Nonatomic Mass on $`\mathbb{R}`$). *For each Borel probability measure $`\mu`$ on $`\mathbb{R}`$, let $`A(\mu) = \{y \in \mathbb{R}: \mu(\{y\}) > 0\}`$ and define the bounded affine property $`\Gamma(\mu) = \mu(\mathbb{R}\setminus A(\mu)) \in [0,1]`$.*

1.  *On all Borel probability measures on $`\mathbb{R}`$, $`\Gamma`$ satisfies $`\mathbf{C}`$ yet violates $`\mathbf{I}`$: every weak loss ties $`\Gamma(\mu)`$ with report $`0`$ at every $`\mu`$.*

2.  *On $`\mathcal{P}_0 = \{\mathrm{Unif}[0,1]\} \cup \{\delta_y : y \in \mathbb{R}\}`$, $`\Gamma`$ takes only two values $`\{0,1\}`$, satisfies $`\mathbf{C}`$, and violates $`\mathbf{I}`$.*

</div>

<div class="proof">

*Proof.* For any countable $`\mathcal{Q}\subseteq \mathcal{P}`$, the set $`A_{\mathcal{Q}} = \bigcup_{\mu \in \mathcal{Q}} A(\mu)`$ is countable (hence Borel), and $`\Gamma(\mu) = \mu(A_{\mathcal{Q}}^c)`$ for all $`\mu \in \mathcal{Q}`$; thus squared loss $`L_r(y) = (r - \mathbf{1}_{A_{\mathcal{Q}}^c}(y))^2`$ elicits $`\Gamma|_{\mathcal{Q}}`$, giving $`\mathbf{C}`$. Conversely, for any weak loss $`g`$ on $`\mathcal{P}`$ (or $`\mathcal{P}_0`$), truthfulness at every $`\delta_y`$ (where $`\Gamma(\delta_y)=0`$) forces $`g_0(y) \le g_r(y)`$ for all $`y \in \mathbb{R}`$ and all occupied $`r`$. Integrating against $`\mu`$ gives $`\int g_0\,d\mu \le \int g_{\Gamma(\mu)}\,d\mu`$, forcing equality with weak truthfulness at $`\mu`$. Hence no weak loss exposes the move from $`\Gamma(\mu)`$ to $`0`$ when $`\Gamma(\mu) > 0`$. ◻

</div>

## Breaking $`\mathbf{I} \Rightarrow \mathbf{G}`$ via Measurability: Point Masses

<div id="prop:dirac" class="proposition">

**Proposition 1** (Point Masses and Measurability). *On $`\mathcal{P}_\delta = \{\delta_y : y \in Y\}`$ over a space $`(Y,\mathcal{A})`$ with measurable singletons, every property satisfies $`\mathbf{I}`$ (and $`\mathbf{C}`$). When $`\Gamma(\mathcal{P}_\delta)`$ is countable, $`\Gamma`$ satisfies $`\mathbf{G}`$ if and only if $`\{y \in Y : \Gamma(\delta_y) = r\} \in \mathcal{A}`$ for every $`r`$. A non-Borel subset of $`\mathbb{R}`$ gives a binary-report separation of $`\mathbf{I}`$ from $`\mathbf{G}`$.*

</div>

<div class="proof">

*Proof.* For $`\Gamma(\delta_x) \neq \Gamma(\delta_z)`$, setting $`g_{\Gamma(\delta_z)} = \mathbf{1}_{\{x\}}`$ and $`g_r = 0`$ elsewhere exposes $`(\delta_x,\delta_z)`$. With countable $`\Gamma(\mathcal{P}_\delta)`$, an eliciting loss $`L`$ expresses each cell as $`\bigcap_{s \in \Gamma(\mathcal{P}_\delta) \setminus \{r\}} \{y : L_r(y) < L_s(y)\} \in \mathcal{A}`$; conversely $`L_r = -\mathbf{1}_{\{\Gamma(\delta_y)=r\}}`$ elicits $`\Gamma`$. ◻

</div>

# Formal Verification and Open Questions

#### Lean 4 verification.

Every numbered theorem, lemma, and proposition in Sections 2–[6](PAPER.pdf#page=14) is formalized and machine-checked in Lean 4.33.0 against Mathlib with `--trust=0`, zero `sorry`, `admit`, or `native_decide`, and only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), separately from informal remarks, open questions, and illustrative diagrams. From the companion Lean 4 artifact, the single command `./check` rebuilds all local modules and dependencies from source with `lean --trust=0` and executes `Audit.lean`, auditing all 30 modules in `Universal/` (including private and generated constants). Table [3](PAPER.pdf#page=16) maps each paper result to its Lean declarations.

<div id="tab:audit">

| Paper result | Lean module(s) | Key declaration(s) | Fidelity notes |
|:---|:---|:---|:---|
| Thm. [1](PAPER.pdf#page=5) (Criterion & hierarchy) | `Space`, `Basics` | `universal`, `reverse_iff`, `countable_iff`, `no_reverse_iff` | Exact |
| Thm. [2](PAPER.pdf#page=6)(1) ($`\sigma`$-boundedness) | `Series` | `weights_iff`, `Covers.elicit`, `series_iff` | Exact |
| Thm. [2](PAPER.pdf#page=6)(2) (Generated / $`\Delta_k`$) | `Cover`, `Closed` | `Generated.cover`, `closed_cover`, `closed_iff` | Exact |
| Thm. [3](PAPER.pdf#page=7) (Relative faces) | `Selection`, `Detection`, `Faces` | `detection`, `open_detection`, `Faces.elicit`, `Faces.countable_iff` | Exact |
| Thm. [4](PAPER.pdf#page=8)(1) (1D / binary) | `Line` | `Line.classification`, `Line.binary` | Exact |
| Thm. [4](PAPER.pdf#page=8)(2) (Controlled) | `Countable` | `detect`, `Controls.equivalences`, `finite_alphabet`, `dominated` | Exact |
| Thm. [4](PAPER.pdf#page=8)(3) (Convex $`<\mathfrak{c}`$) | `Segments` | `report_dichotomy`, `below_continuum` | Exact |
| Thm. [5](PAPER.pdf#page=9) ($`\Delta_9`$ counterexample) | `Extension`, `Sites`, `Patches`, `Points`, `Menu`, `Slopes`, `Rigidity`, `Counter`, `Nine`, `Closed` | `Menus.separate`, `Truth.gap`, `Truth.contradiction`, `Nine.closed_simplex`, `Nine.two_sided`, `Nine.full_family`, `Nine.closed_simplex_real`, `closed_obstruction` | Real variant uses `Label `$`\hookrightarrow \mathbb{R}`$ (non-topological) |
| Thm. [8](PAPER.pdf#page=15) (Nonatomic mass) | `Atoms` | `Atoms.restrictions`, `Atoms.tie`, `Atoms.all_real`, `Atoms.binary` | Exact |
| Prop. [1](PAPER.pdf#page=15) (Dirac masses) | `Dirac` | `Dirac.all_moves`, `Dirac.measurable_classes`, `Dirac.binary` | Exact |
| Thm. [6](PAPER.pdf#page=13) (Cantor $`\Delta_3`$) | `Holes`, `Plane`, `Three` | `Three.irreversible`, `Three.cover_iff`, `Three.elicit_iff`, `Three.failure` | Exact |
| Thm. [7](PAPER.pdf#page=13) (Curved rim $`\Delta_4`$) | `Strata`, `Cylinder`, `Fusion`, `Classify`, `Four` | `Four.cover_iff`, `Four.elicit_iff`, `Four.no_cover`, `Four.no_sum` | `IsSigmaCompact` $`\Leftrightarrow F_\sigma`$ on $`[0,1]`$ |

One-to-one audit mapping between paper statements and verified Lean 4 declarations in `Universal/`.

</div>

#### Analytic remark on regular scalar reports (not formalized in Lean).

The Borel and continuous cases for scalar reports $`\Delta_k \to \mathbb{R}`$ split sharply:

- *Borel-measurable counterexample on $`\Delta_9`$ (yes).* Theorem [5](PAPER.pdf#page=9)’s property $`\Lambda : D \to T^\mathbb{N}\sqcup D`$ is already Borel measurable. On the compact base $`K_{\mathrm{base}}`$ ($`t = 0`$), the fee term vanishes, so each menu score is jointly continuous with a unique maximizer on compact $`T = [0,1]^3`$; hence $`r|_{K_{\mathrm{base}}} : K_{\mathrm{base}} \to T^\mathbb{N}`$ is continuous. By Carathéodory’s theorem in $`\mathbb{R}^8`$, the base hull graph $`G_0 = \{(z,b) : z \in \operatorname{conv}(K_{b,\mathrm{base}})\}`$ is the continuous image of a compact set and thus compact. Each of the countably many lifted points $`T_i`$ enlarges a single compact hull $`H_{b^{(i)}}`$, so the full hull graph $`G = G_0 \cup \bigcup_{i\in\mathbb{N}}(H_{b^{(i)}} \times \{b^{(i)}\})`$ is $`\sigma`$-compact. Consequently, $`H = \pi_D(G)`$ is $`F_\sigma`$, $`\Lambda^{-1}(F) = \pi_D(G \cap (D \times F))`$ is $`F_\sigma`$ for every closed $`F \subseteq T^\mathbb{N}`$, and $`\Lambda|_{D\setminus H}`$ is the identity. Encoding $`T^\mathbb{N}\sqcup D`$ via indicators of a countable separating basis as ternary digits in $`\{0,2\}^\mathbb{N}\hookrightarrow [0,1]`$ yields a Borel-measurable scalar $`\tilde{\Gamma} : \Delta_9 \to \mathbb{R}`$ satisfying $`\mathbf{S}`$ and violating $`\mathbf{G}`$.

- *Continuous scalar reports on any closed simplex $`\Delta_k`$ (no counterexample).* If $`\Gamma : \Delta_k \to \mathbb{R}`$ is continuous and satisfies $`\mathbf{C}`$ (in fact, truthfulness on every triple), then level sets are convex, and by the intermediate value theorem along segments every sublevel and superlevel set is convex. For every rational $`q \in \mathbb{Q} \cap (\inf\Gamma, \sup\Gamma)`$, both $`\{\Gamma < q\}`$ and $`\{\Gamma > q\}`$ are nonempty and relatively open (hence full-dimensional) in $`\Delta_k`$. Any nonconstant affine functional separating $`\{\Gamma < q\}`$ from $`\{\Gamma \ge q\}`$ therefore takes a strictly positive value somewhere on $`\{\Gamma > q\}`$, which forces it to be *strictly* negative on all of $`\{\Gamma < q\}`$ (mixing a boundary zero slightly toward that positive point stays in $`\{\Gamma < q\}`$); the same argument separates $`\{\Gamma \le q\}`$ from $`\{\Gamma > q\}`$ strictly on $`\{\Gamma > q\}`$. Normalizing each separator by its maximum magnitude on the $`k`$ vertices of $`\Delta_k`$ and summing the resulting cut scores over an enumeration of $`\mathbb{Q} \cap (\inf\Gamma, \sup\Gamma)`$ with weights $`2^{-n}`$ gives a single bounded global eliciting loss ($`\mathbf{G}`$).

#### Open questions.

Two questions remain open:

1.  *Closed-simplex alphabet threshold.* Collapse $`\mathbf{G} \Leftrightarrow \mathbf{C}`$ holds on $`\Delta_2`$ (Theorem [4](PAPER.pdf#page=8)(1)) and fails on $`\Delta_9`$ (Theorem [5](PAPER.pdf#page=9)). What is the smallest $`k \in \{3,\dots,9\}`$ for which $`\Delta_k`$ admits a counterexample?

2.  *Convex three-outcome threshold.* Does every convex (or compact convex) subfamily of $`\Delta_3`$ satisfy $`\mathbf{G} \Leftrightarrow \mathbf{I}`$, or does an analogue of Theorem [7](PAPER.pdf#page=13) exist on three outcomes?

## References

99

**[1]** S. Borgwardt and R. M. Frongillo. Power diagram detection with applications to information elicitation. *Journal of Optimization Theory and Applications*, 181(1):184–196, 2019.

**[2]** S. Casalaina-Martin, R. Frongillo, T. Morgan, and B. Waggoner. Multi-observation elicitation. In *Proceedings of the 30th Conference on Learning Theory (COLT)*, PMLR 65:449–464, 2017.

**[3]** W. Fenchel. A remark on convex sets and polarity. *Meddelanden från Lunds Universitets Matematiska Seminarium*, Supplementband tillägnat Marcel Riesz, pages 82–89, 1952.

**[4]** T. Fissler and Y. Hoga. Backtesting systemic risk forecasts using multi-objective elicitability. *Journal of Business & Economic Statistics*, 42(2):485–498, 2024.

**[5]** T. Fissler and J. F. Ziegel. Higher order elicitability and Osband’s principle. *The Annals of Statistics*, 44(4):1680–1707, 2016.

**[6]** R. Frongillo and I. A. Kash. Vector-valued property elicitation. In *Proceedings of the 28th Conference on Learning Theory (COLT)*, PMLR 40:710–727, 2015.

**[7]** R. M. Frongillo and I. A. Kash. Elicitation complexity of statistical properties. *Biometrika*, 108(4):857–879, 2021.

**[8]** R. M. Frongillo and I. A. Kash. General truthfulness characterizations via convex analysis. *Games and Economic Behavior*, 130:636–662, 2021.

**[9]** R. Frongillo, I. A. Kash, and S. Becker. Open problem: Property elicitation and elicitation complexity. In *Proceedings of the 29th Conference on Learning Theory (COLT)*, PMLR 49:1655–1658, 2016.

**[10]** R. Frongillo and B. Waggoner. Recent trends in information elicitation. *ACM SIGecom Exchanges*, 22(1):122–134, 2024.

**[11]** T. Gneiting. Making and evaluating point forecasts. *Journal of the American Statistical Association*, 106(494):746–762, 2011.

**[12]** M. A. Goberna and M. M. L. Rodríguez. Analyzing linear systems containing strict inequalities via evenly convex hulls. *European Journal of Operational Research*, 169(3):1079–1095, 2006.

**[13]** M. A. Goberna, M. M. L. Rodríguez, and J. Vicente-Pérez. Evenly convex sets, and evenly quasiconvex functions, revisited. *Journal of Nonlinear and Variational Analysis*, 4(2):189–206, 2020.

**[14]** L. Hu and I. A. Kash. Choice of scoring rules for indirect elicitation of properties with parametric assumptions. arXiv:2506.17880, 2025.

**[15]** L. Hu, H. Luo, S. Senapati, and V. Sharan. Efficient swap multicalibration of elicitable properties. In *Proceedings of the 39th Conference on Learning Theory (COLT)*, PMLR 336:3314–3348, 2026.

**[16]** J. Jia. An unbounded gap between identification and identifiable elicitation: Central moments. arXiv:2610.24009, 2026.

**[17]** N. S. Lambert. Elicitation and evaluation of statistical forecasts. Working paper, Stanford Graduate School of Business, 2019.

**[18]** N. S. Lambert, D. M. Pennock, and Y. Shoham. Eliciting properties of probability distributions. In *Proceedings of the 9th ACM Conference on Electronic Commerce (EC)*, pages 129–138, 2008.

**[19]** K. Osband. *Providing Incentives for Better Cost Forecasting*. PhD dissertation, University of California, Berkeley, 1985.

**[20]** E. Y. Ovcharov. Existence and uniqueness of proper scoring rules. *Journal of Machine Learning Research*, 16:2207–2230, 2015.

**[21]** E. Y. Ovcharov. Proper scoring rules and Bregman divergence. *Bernoulli*, 24(1):53–79, 2018.

**[22]** D. B. Rokhlin. The Kreps–Yan theorem for $`L^\infty`$. *International Journal of Mathematics and Mathematical Sciences*, 2005(17):2749–2756, 2005.

**[23]** L. J. Savage. Elicitation of personal probabilities and expectations. *Journal of the American Statistical Association*, 66(336):783–801, 1971.

**[24]** M. J. Schervish, T. Seidenfeld, R. Gong, J. B. Kadane, and R. B. Stern. Elicitation for sets of probabilities and distributions. In *Proceedings of the 14th International Symposium on Imprecise Probabilities (ISIPTA)*, PMLR 290:242–251, 2025.

**[25]** W. Sierpiński. Un théorème sur les continus. *Tôhoku Mathematical Journal*, 13:300–303, 1918.

**[26]** I. Steinwart, C. Pasin, R. C. Williamson, and S. Zhang. Elicitation and identification of properties. In *Proceedings of the 27th Conference on Learning Theory (COLT)*, PMLR 35:482–526, 2014.

**[27]** K. Waghmare and J. Ziegel. Proper scoring rules for estimation and forecast evaluation. *Annual Review of Statistics and Its Application*, 13:271–296, 2026.
