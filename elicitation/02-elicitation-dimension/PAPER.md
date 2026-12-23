# The Identifiable Elicitation Dimension of Polynomial Targets

Seinari Research · December 2026 · [PDF](PAPER.pdf) · [Source](PAPER.tex)

# Abstract

The determinant of a $`100 \times 100`$ mean matrix is a single real number, yet recovering it through an identifiable report scored on one observation on a convex family of distributions whose means fill an open set requires $`10{,}000`$ coordinates. We determine the identifiable elicitation dimension of every polynomial map $`P = (P_i)_{i \in I}`$ on a finite-dimensional open convex affine chart $`U \subseteq \mathbb{R}^n`$, resolving Question 3 of Frongillo, Kash, and Becker (COLT 2016) for polynomial targets under identifiable intermediates. Both the global dimension $`e_U(P)`$ and every local germ dimension $`g_x(P)`$ equal $`\dim \mathop{\mathrm{span}}\{DP_i(z) : z \in U,\ i \in I\}`$, computable as an ordinary matrix rank and achieved by linear expectations. Every optimal report is constant along the common null space $`N(P)`$, and on an open dense subset of $`U`$ its level sets agree with the affine slices $`(x + N(P)) \cap U`$. The formula transfers to polynomials of finitely many expectations on any convex law class with full-dimensional moment image.

Our proof runs through an exact equality-flat characterization (Theorem [1](PAPER.pdf#page=4)), partial minimization (Lemma [1](PAPER.pdf#page=5)), and a coefficient-gradient recursion driven by a $`C^1`$ straight-characteristic lemma for nonconvex Hamiltonians (Theorem [2](PAPER.pdf#page=9)). The same partial-minimization method yields universal germ additivity $`g_{(a,b)}(G \oplus H) = g_a(G) + g_b(H)`$ and a mixed global-plus-germ lower bound on affine products (Theorem [3](PAPER.pdf#page=12)), together with a regularity-free transport theorem for moving linear maps $`(M(z)y, z)`$ showing that the $`m`$-block twist $`(x_i + z_i y_i, z_i)_{i=1}^m`$ costs $`3m`$ despite fiber codimension $`2m`$ (Theorem [4](PAPER.pdf#page=13)). As a second, distinct payoff, we give an exact stacked-row rank for Bayes risks and a smooth four-outcome report whose pointwise loss is nonconvex and whose turning fibers $`(1, u, -u^2)`$ reveal its own Bayes risk while excluding any invertible link of an expectation, refuting the conjecture of Frongillo and Kash (2021, §6) (Theorem [5](PAPER.pdf#page=16)). All main theorems and corollaries are machine-checked in Lean 4 (`--trust=0`, zero custom axioms).

# Introduction

The determinant of a mean matrix is one number. For a $`100 \times 100`$ matrix on a convex family of distributions whose possible means fill an open set, recovering that number through an identifiable report scored on one observation requires $`10{,}000`$ coordinates. Even a tiny open neighborhood has the same cost.

A $`2 \times 2`$ matrix already reveals why. For $`\det\bigl(\begin{smallmatrix} a & b \\ c & d \end{smallmatrix}\bigr) = ad - bc`$, the gradient with respect to $`(a, b, c, d)`$ is $`(d, -c, -b, a)`$. As the matrix varies over any nonempty open set, these gradient vectors span all four dimensions. The calculation shows why elicitation complexity depends on the span of gradients *across the domain*: a derivative at a single point would miss the entire surprise. More generally, for an $`m \times m`$ matrix, perturbing a permutation matrix with one $`1`$ replaced by $`0`$ isolates every cofactor $`D\det(X) = \pm e_{ij}^*`$, forcing dimension $`m^2`$ on every open convex chart.

#### Definitions and scope.

A *report* is the vector $`r \in \mathbb{R}^k`$ that a loss (or equivalently a score to be maximized) asks a model to predict. A statistical property $`\Gamma`$ is *directly elicitable* if it uniquely minimizes an expected loss $`\mathbb{E}_p[L(r, Y)]`$ \[20, 17\]; because direct elicitability requires convex level sets, nonlinear targets such as variance, covariance, central moments, and determinants must be elicited indirectly through an intermediate report $`R : \mathcal{P} \to \mathbb{R}^k`$ determining $`\Gamma`$. Frongillo and Kash \[10, 11\] defined the *identifiable elicitation complexity* $`\mathop{\mathrm{elic}}_{\mathcal{I}}(\Gamma)`$ as the least dimension $`k`$ of an identifiable, directly elicitable intermediate report, and Frongillo, Kash, and Becker \[12, Question 3\] asked to characterize the classes $`\mathcal{C}_k = \{\Gamma : \mathop{\mathrm{elic}}_{\mathcal{I}}(\Gamma) = k\}`$. Throughout this series, we distinguish correctness at *exact optima* (studied here via strict elicitability and identification) from guarantees for *nearly optimal reports* (calibration, studied in our companion convex-surrogate papers). Report dimension counts real coordinates alone and by itself gives no runtime or sample-complexity bound.

Let $`E`$ be an $`n`$-dimensional real vector space and $`U \subseteq E`$ a nonempty open convex chart. In our one-observation affine model (Section [2](PAPER.pdf#page=3)), $`e_U(G)`$ is the least $`k \ge 0`$ admitting a report $`R : U \to \mathbb{R}^k`$ that determines $`G`$, uniquely maximizes affine expected scores $`S_r(x)`$ over attained reports, and is identified on $`U`$ by $`k`$ affine equations $`V_r x + c_r = 0`$ (constants cost $`0`$). The *germ dimension* is $`g_x(G) = \min_{W \ni x} e_W(G)`$ over open convex $`W \subseteq U`$.

#### Main polynomial theorem and optimal-report rigidity.

For any family of polynomials $`P = (P_i)_{i \in I}`$ on $`E`$ and any nonempty open convex chart $`U \subseteq E`$, both the global dimension $`e_U(P)`$ and every local germ dimension $`g_x(P)`$ equal $`\dim \mathop{\mathrm{span}}\{DP_i(z) : z \in U,\ i \in I\} = \mathop{\mathrm{codim}}_E N(P)`$, and linear expectations achieve this exact cost (Theorem [2](PAPER.pdf#page=9)). Moreover, every optimal $`r`$-dimensional report is constant along the common null directions $`N(P)`$, and on an open dense subset of $`U`$ its level sets agree with the corresponding affine slices $`(x + N(P)) \cap U`$. The same gradient-span rank transfers to polynomials of finitely many expectations on any convex law class with full-dimensional moment image (Corollary [1](PAPER.pdf#page=11)), to nonpolynomial targets locked to a polynomial along constant lines (Corollary [2](PAPER.pdf#page=12)), and to perspective ratios $`P(x/s)`$ with a shared positive denominator $`s > 0`$ (Corollary [3](PAPER.pdf#page=12)).

#### Reading route and remaining results.

To give readers the shortest path to the polynomial theorem before cataloging additional constructions, we organize the paper in five parts:

1.  **Forgotten directions, equality flats, and partial minimization (Section [2](PAPER.pdf#page=3)).** Asking which directions an intermediate report can forget leads directly to the equality-flat formula $`e_U(G) = \min_{(f, K)} \max_{x \in U} \mathop{\mathrm{codim}}_E K_x`$ (Theorem [1](PAPER.pdf#page=4)) and the partial-minimization projection lemma (Lemma [1](PAPER.pdf#page=5)).

2.  **Polynomial elicitation dimension and rigidity (Section [3](PAPER.pdf#page=6)).** Combining partial dual potentials (Lemma [2](PAPER.pdf#page=7)) with a $`C^1`$ straight-characteristic lemma for nonconvex Hamiltonians (Lemma [3](PAPER.pdf#page=8)) turns local constancy along a flat into global invariance along $`N(P)`$, proving Theorem [2](PAPER.pdf#page=9) and Corollaries [1](PAPER.pdf#page=11)–[3](PAPER.pdf#page=12).

3.  **Direct sums and moving linear observations (Section [4](PAPER.pdf#page=12)).** Applying the same partial-minimization engine establishes universal germ additivity $`g_{(a,b)}(G \oplus H) = g_a(G) + g_b(H)`$, a mixed global-plus-germ lower bound (Theorem [3](PAPER.pdf#page=12), giving global additivity for every polynomial factor), and a regularity-free transport theorem for $`(M(z)y, z)`$ showing that $`(x_i + z_i y_i, z_i)_{i=1}^m`$ costs $`3m`$ despite fiber codimension $`2m`$ (Theorem [4](PAPER.pdf#page=13), Corollary [4](PAPER.pdf#page=14)).

4.  **Bayes-risk rank and refutation of the Frongillo–Kash conjecture (Section [5](PAPER.pdf#page=15)).** As a second, distinct payoff, Proposition [1](PAPER.pdf#page=15) gives an exact stacked-row rank for Bayes risks, and Theorem [5](PAPER.pdf#page=16) exhibits a smooth four-outcome report $`\Gamma(x, y, z) = (y/x,\, z + y^2/x)`$ with a nonconvex pointwise loss whose turning level sets $`(1, u, -u^2)`$ reveal its own Bayes risk while excluding any invertible link of a linear expectation, refuting Frongillo and Kash \[11, §6, p. 18 of preprint v3\].

5.  **Machine-checked Lean 4 audit (Section [6](PAPER.pdf#page=17)).** All theorems and corollaries are formally verified in Lean 4 (`--trust=0`); Table [1](PAPER.pdf#page=18) identifies the audited formal statements separately from contextual remarks.

#### Prior art and scope.

- *Jia (2026).* Jia \[15\] resolved the central-moment conjecture of Frongillo and Kash \[10\] (see also the survey \[13\]; $`\mathop{\mathrm{elic}}_{\mathcal{I}}(\mu_n) = n`$ for $`n \ge 2`$; standardized moments $`n \ge 3`$) via a dual coefficient graph and a moment-specific mean-recovery lemma. Section [3](PAPER.pdf#page=6) builds on that dual-graph geometry (re-derived via partial minimization), eliminates mean recovery via $`\nabla_x C_j = \nabla_u C_{j+1}`$ and a $`C^1`$ characteristic lemma, and classifies all polynomials and optimal reports. We credit central and standardized moments to Jia \[15\].

- *Product model & global gap.* Theorem [3](PAPER.pdf#page=12) uses Cartesian products of affine charts (operationally, a tagged draw from one of two experiments with fixed positive weights), not joint draws $`(Y_1, Y_2) \sim p \otimes q`$ where interaction scores yield bilinear expectations \[1\]. When both factors have strict local-to-global gaps ($`\sup_x g_x < e_U`$), global additivity remains open; any saving is bounded by the smaller gap.

- *Regularity subclasses.* In the hierarchy $`\mathcal{C}_{\mathrm{lin}} \subseteq \mathcal{C}_{\mathrm{strong}} \subseteq \mathcal{C}_{\mathrm{strict}} \subseteq \mathcal{I}`$ \[11, Def. 8 & Prop. 2\], our quadratic linear upper bounds put Theorems [2](PAPER.pdf#page=9) and [4](PAPER.pdf#page=13) in all four classes on bounded charts, while Theorem [1](PAPER.pdf#page=4)’s converse and Corollary [3](PAPER.pdf#page=12) use $`\mathcal{I}`$. In Theorem [5](PAPER.pdf#page=16), the pointwise loss is nonconvex in the report, matching the §6 conjecture which imposes no pointwise convexity condition. Related work on scalar criteria \[21, 16\], convex surrogate $`d`$-flats \[3\], multi-objective scores \[5\], tail risks \[7, 19, 6\], modes \[2\], and Lipschitz approximate discrete calibration \[4\] treats distinct classes or objectives.

# Model, Forgotten Directions, and Equality Flats

Before characterizing the sets of equal reports, ask a simple geometric question: *which perturbation directions $`v \in E`$ can an intermediate report $`R : U \to \mathbb{R}^k`$ afford to forget at a distribution $`x \in U`$?* Because $`R`$ determines the target $`G`$, any direction along which $`R`$ remains constant must keep $`G`$ constant. Because $`R`$ is identified by $`k`$ affine equations $`V_{R(x)} y + c_{R(x)} = 0`$, the set of points sharing the same report as $`x`$ must be a full affine slice $`(x + K_x) \cap U`$ of codimension at most $`k`$. And because $`R`$ uniquely maximizes affine expected scores $`S_r(x)`$, those affine slices are forced to coincide with the flat faces (midpoint-equality sets) of the single convex optimal-score potential $`f(x) = S_{R(x)}(x)`$. Theorem [1](PAPER.pdf#page=4) shows that these three constraints are both necessary and sufficient.

Let $`E`$ be a finite-dimensional real vector space with $`\dim E = n`$, and let $`U \subseteq E`$ be a nonempty open convex set. We work with scores to be maximized (equivalently, losses of opposite sign to be minimized).

<div class="definition">

**Definition 1** (Identifiable elicitation scheme, cost, and germ). For a target $`G : U \to A`$ and integer $`k \ge 0`$, a *$`k`$-dimensional scheme* on $`U`$ consists of a report map $`R : U \to \mathbb{R}^k`$, affine expected scores $`S_r(x) = a_r(x) + b_r`$ (with $`a_r \in E^*`$, $`b_r \in \mathbb{R}`$), and affine identification maps $`x \mapsto V_r x + c_r \in \mathbb{R}^k`$ (with $`V_r : E \to \mathbb{R}^k`$ linear, $`c_r \in \mathbb{R}^k`$) indexed by $`r \in \mathbb{R}^k`$, such that for all $`x, y \in U`$:

1.  *Strict elicitability:* $`R(x) \ne R(y) \implies S_{R(y)}(x) < S_{R(x)}(x)`$.

2.  *Identifiability:* $`V_{R(x)} y + c_{R(x)} = 0 \iff R(x) = R(y)`$.

3.  *Link:* $`R(x) = R(y) \implies G(x) = G(y)`$.

No continuity or measurability is assumed on $`R`$, $`r \mapsto (a_r, b_r, V_r, c_r)`$, or the link, and redundant equations in $`V_r`$ are permitted. The *elicitation dimension* (or *cost*) is
``` math
e_U(G) = \min\{k \in \mathbb{N}: \text{there exists a } k\text{-dimensional scheme for } G \text{ on } U\}.
```
The *germ dimension* at $`x \in U`$ is $`g_x(G) = \min\{e_W(G) : x \in W \subseteq U,\ W \text{ open convex}\}`$.

</div>

Because reporting all $`n`$ coordinates of $`E`$ with quadratic score $`2r \cdot x - \|r\|^2`$ and equations $`x - r = 0`$ is always feasible, $`0 \le g_x(G) \le e_U(G) \le n`$. More generally, any $`d`$-row linear map $`M : E \to \mathbb{R}^d`$ determining $`G`$ yields $`e_U(G) \le d`$ via score $`2r \cdot Mx - \|r\|^2`$ and equations $`Mx - r = 0`$. Constants have cost $`0`$.

#### Operational realization on probability laws.

On the open $`(n+1)`$-outcome simplex $`\mathop{\mathrm{int}}(\Delta_{n+1})`$ parameterized by independent coordinates $`(p_1, \dots, p_n)`$, affine functions of $`p`$ are precisely expectations $`\mathbb{E}_p[h(Y)]`$ of functions on the outcome space. More generally, on an injective affine chart of mixtures of finitely many fixed laws $`\mu_0, \dots, \mu_n`$, integrals of bounded measurable test functions span the dual of $`\mathop{\mathrm{span}}\{\mu_i\}`$ (since they separate signed measures), so every affine score and equation is realized by a one-observation score and identification function. Conversely, any one-observation expected score or identification equation restricts to an affine function on any affine subchart, allowing finite charts to certify lower bounds on arbitrary larger distribution classes.

<div class="definition">

**Definition 2** (Equality-flat atlas). For a finite convex function $`f : U \to \mathbb{R}`$, define its *midpoint-equality set* at $`x \in U`$ by
``` math
F_f(x) = \bigl\{y \in U : 2f\bigl(\tfrac{x+y}{2}\bigr) = f(x) + f(y)\bigr\}.
```
A *$`k`$-dimensional atlas* for $`G`$ on $`U`$ consists of a finite convex $`f : U \to \mathbb{R}`$ and linear subspaces $`K_x \subseteq E`$ ($`x \in U`$) such that for all $`x, y \in U`$: (1) $`\mathop{\mathrm{codim}}_E K_x \le k`$ (equivalently, $`\dim E \le k + \dim K_x`$); (2) $`y \in F_f(x) \iff y - x \in K_x`$; (3) $`y \in F_f(x) \implies G(x) = G(y)`$.

</div>

<div id="thm:flat" class="theorem">

**Theorem 1** (Equality-flat characterization). *For every target $`G : U \to A`$ on a nonempty open convex chart $`U \subseteq E`$,
``` math
e_U(G) = \min_{(f, K)} \max_{x \in U} \mathop{\mathrm{codim}}_E K_x,
```
where the minimum ranges over all atlases $`(f, K)`$ for $`G`$ on $`U`$.*

</div>

This builds on the convex-potential representation of truthful mechanisms \[8\], sharpening it to exact equality flats when identifiability is also required.

<div class="proof">

*Proof.* Given a $`k`$-dimensional scheme, set $`f(x) = \sup_{y \in U} S_{R(y)}(x) = S_{R(x)}(x)`$. As a pointwise supremum of affine functions, $`f`$ is convex and finite on $`U`$. Let $`m = \frac{x+y}{2}`$ for $`x, y \in U`$. By affinity of $`S_{R(m)}`$,
``` math
2f(m) = 2S_{R(m)}(m) = S_{R(m)}(x) + S_{R(m)}(y) \le S_{R(x)}(x) + S_{R(y)}(y) = f(x) + f(y),
```
with equality if and only if $`S_{R(m)}(x) = S_{R(x)}(x)`$ and $`S_{R(m)}(y) = S_{R(y)}(y)`$, which by strict elicitability holds if and only if $`R(x) = R(m) = R(y)`$, i.e., $`R(x) = R(y)`$ (since $`R(x) = R(y)`$ implies $`V_{R(x)} m + c_{R(x)} = 0`$ by affinity, hence $`R(m) = R(x)`$). Putting $`K_x = \ker V_{R(x)}`$, identifiability gives $`y \in F_f(x) \iff R(x) = R(y) \iff V_{R(x)}(y - x) = 0 \iff y - x \in K_x`$. Since $`V_{R(x)} : E \to \mathbb{R}^k`$, $`\mathop{\mathrm{codim}}_E K_x \le k`$, and the link yields condition (3).

Conversely, let $`(f, K)`$ be a $`k`$-dimensional atlas on $`U`$. Because $`f`$ is finite and convex on open $`U`$, $`f`$ is continuous on $`U`$, and separating its open strict epigraph from $`(x, f(x))`$ yields a supporting linear functional $`p \in E^*`$ at every $`x \in U`$: $`f(x) + p(y - x) \le f(y)`$ for all $`y \in U`$. We claim that for any support $`p`$ at $`x`$, equality $`f(x) + p(y - x) = f(y)`$ holds if and only if $`y \in F_f(x)`$. If equality holds, then at $`m = \frac{x+y}{2}`$ we have $`f(m) \ge f(x) + p(m-x) = \frac{1}{2}(f(x)+f(y)) \ge f(m)`$, so $`y \in F_f(x)`$. For the reverse direction, assume $`y \in F_f(x)`$. Interchanging $`x`$ and $`y`$ leaves the midpoint equation $`2f(\frac{x+y}{2}) = f(x) + f(y)`$ unchanged, so $`x \in F_f(y) = (y + K_y) \cap U`$, whence $`x - y \in K_y`$. Because $`U`$ is open and $`x \in U`$, for sufficiently small $`\epsilon > 0`$ the point $`z = x + \epsilon(x - y) = y + (1+\epsilon)(x - y)`$ lies in $`(y + K_y) \cap U = F_f(y)`$. Writing $`x = \frac{1}{1+\epsilon} z + \frac{\epsilon}{1+\epsilon} y`$ and noting that $`f`$ is affine on the segment $`[y, z]`$ (midpoint equality forces affinity along the chord of a convex function), we get
``` math
f(x) = \frac{1}{1+\epsilon} f(z) + \frac{\epsilon}{1+\epsilon} f(y) \ge \frac{1}{1+\epsilon}\bigl(f(x) + p(z-x)\bigr) + \frac{\epsilon}{1+\epsilon}\bigl(f(x) + p(y-x)\bigr) = f(x),
```
forcing $`f(x) + p(y - x) = f(y)`$.

It follows that any support at $`x`$ also supports $`f`$ at every $`y \in F_f(x)`$ with exact pricing, so the relation $`y \in F_f(x)`$ is an equivalence relation on $`U`$. If $`k = 0`$, then $`K_x = E`$, every class is all of $`U`$, and $`G`$ is constant, giving a $`0`$-dimensional scheme. If $`k \ge 1`$, $`|U| \le |\mathbb{R}| = |\mathbb{R}^k|`$, so we may assign distinct labels in $`\mathbb{R}^k`$ to distinct equivalence classes. For each occupied class, pick one representative $`x_r`$, one support $`p_r`$ at $`x_r`$, and a linear injection $`\iota_r : E/K_{x_r} \hookrightarrow \mathbb{R}^k`$ (possible since $`\dim(E/K_{x_r}) \le k`$). Setting $`S_r(x) = f(x_r) + p_r(x - x_r)`$ and $`V_r x + c_r = \iota_r((x - x_r) + K_{x_r})`$ defines a $`k`$-dimensional scheme for $`G`$ on $`U`$. ◻

</div>

Two invariances of atlases will be used repeatedly: (i) *tilting* $`f`$ by subtracting an affine functional preserves every equality set $`F_f(x)`$ and space $`K_x`$; (ii) *pulling back* along an affine map $`j : W \to U`$ produces an atlas $`(f \circ j,\, j_{\mathrm{lin}}^{-1}(K_{j(\cdot)}))`$ on $`W`$ with the same dimension budget $`k`$.

## Partial Minimization

How can we lower-bound a joint scheme on a product $`U \times V \subseteq E \times F`$ when every score and every identification equation is allowed to couple $`x \in U`$ and $`y \in V`$ arbitrarily? Geometrically, a joint atlas $`(f, K)`$ partitions $`U \times V`$ into affine flats. If at some point $`(a, 0)`$ the flat has no purely vertical direction ($`K_{(a,0)} \cap (\{0\} \times F) = \{0\}`$), then after tilting $`f`$ by a support at $`(a, 0)`$, the vertical slice $`v \mapsto f(a, v)`$ has a strict minimum at $`0`$. Minimizing $`f(x, v) - p(v)`$ over $`v`$ in a small vertical ball then eliminates the entire vertical space $`F`$ while projecting every equality flat *injectively* into $`E`$. Because projection loses zero flat dimensions while removing $`\dim F`$ ambient coordinates, the codimension budget drops by exactly $`\dim F`$.

<div id="lem:proj" class="lemma">

**Lemma 1** (Projection lemma). *Let $`(f, K)`$ be a $`k`$-dimensional atlas on an open convex product $`U \times V \subseteq E \times F`$ with $`(a, 0) \in U \times V`$, and assume $`(0, v) \in K_{(a,0)} \implies v = 0`$. After subtracting a supporting affine functional of $`f`$ at $`(a, 0)`$, there exist $`r > 0`$ (with $`\overline{B}_F(0, r) \subseteq V`$), an open convex neighborhood $`W \subseteq U`$ of $`a`$, and an open neighborhood $`\Omega \subseteq F^*`$ of $`0`$ such that for all $`x \in W`$, $`p \in \Omega`$, and $`\|v\| = r`$,
``` math
f(x, 0) < f(x, v) - p(v).
```
For each $`p \in \Omega`$, define $`f_p(x, v) = f(x, v) - p(v)`$ and $`w_p(x) = \min_{\|v\| \le r} f_p(x, v)`$. Then:*

1.  *For every $`x \in W`$, the minimum is attained at a unique interior point $`m_p(x) \in B_F(0, r)`$, which also minimizes $`f_p(x, \cdot)`$ over all of $`V`$.*

2.  *The function $`w_p : W \to \mathbb{R}`$ is finite and convex.*

3.  *For every $`x \in W`$, the first projection $`\pi_E : E \times F \to E`$ is injective on $`K_{(x, m_p(x))}`$, and
    ``` math
    F_{w_p}(x) = \bigl(x + \pi_E K_{(x, m_p(x))}\bigr) \cap W.
    ```
    Moreover, if $`y \in W`$ and $`(y - x, v) \in K_{(x, m_p(x))}`$, then $`m_p(y) = m_p(x) + v`$.*

</div>

<div class="proof">

*Proof.* Subtracting a support at $`(a, 0)`$ leaves $`f(a, 0) < f(a, v)`$ for all nonzero $`v \in V`$ (since a tie at $`(a, v)`$ would give $`(0, v) \in K_{(a,0)}`$). Pick $`r > 0`$ with $`\overline{B}_F(0, r) \subseteq V`$. By continuity of $`f`$ and compactness of the sphere $`S_r = \{v \in F : \|v\| = r\}`$, the strict gap $`f(x, 0) < f(x, v) - p(v)`$ persists for all $`(x, p, v) \in W \times \Omega \times S_r`$ on small convex neighborhoods $`W \ni a`$ and $`\Omega \ni 0`$.

For fixed $`x \in W`$ and $`p \in \Omega`$, continuity of $`f_p(x, \cdot)`$ on compact $`\overline{B}_F(0, r)`$ gives a minimizer $`m`$ with $`f_p(x, m) \le f_p(x, 0) < f_p(x, v)`$ on $`S_r`$, so $`\|m\| < r`$. If $`v \in V`$ satisfied $`\|v\| \ge r`$ and $`f_p(x, v) \le f_p(x, m)`$, then the segment $`[0, v]`$ would cross $`S_r`$ at some $`v' = \theta v`$ ($`\theta \in (0, 1]`$), yielding $`f_p(x, v') \le (1-\theta) f_p(x, 0) + \theta f_p(x, v) \le f_p(x, 0)`$, contradicting the sphere barrier. Convexity of $`w_p`$ follows directly from convexity of $`f_p`$: for $`x_1, x_2 \in W`$ and $`\theta \in [0, 1]`$,
``` math
w_p(\theta x_1 + (1-\theta) x_2) \le f_p\bigl(\theta x_1 + (1-\theta) x_2,\, \theta m_1 + (1-\theta) m_2\bigr) \le \theta w_p(x_1) + (1-\theta) w_p(x_2).
```

Now fix $`x \in W`$ and a minimizer $`m`$ of $`f_p(x, \cdot)`$. Let $`q \in E^*`$ support $`w_p`$ at $`x`$. Then $`(q, 0)`$ supports $`f_p`$ at $`(x, m)`$ because for every $`(y, u) \in W \times V`$,
``` math
f_p(x, m) + q(y - x) = w_p(x) + q(y - x) \le w_p(y) \le f_p(y, u).
```
Suppose $`(y - x, v) \in K_{(x, m)}`$ with $`y \in W`$. We claim $`\|m + v\| < r`$. Otherwise, since $`\|m\| < r`$, there exists $`t \in (0, 1]`$ such that $`u_t = m + tv \in S_r`$. Put $`z_t = x + t(y - x) \in W`$. Since $`(t(y-x), tv) \in K_{(x,m)}`$ and $`(q, 0)`$ supports $`f_p|_{W \times V}`$ at $`(x, m)`$, the support-transfer property from Theorem [1](PAPER.pdf#page=4) (applied to the restricted atlas on the open convex set $`W \times V`$) gives exact pricing at $`(z_t, u_t) \in W \times V`$:
``` math
f_p(z_t, u_t) = f_p(x, m) + q(z_t - x) = w_p(x) + q(z_t - x) \le w_p(z_t) \le f_p(z_t, 0) < f_p(z_t, u_t),
```
a contradiction. Thus $`\|m + v\| < r`$. In particular, if $`(0, v) \in K_{(x, m)}`$ with $`v \ne 0`$, scaling $`v`$ so that $`\|m + tv\| = r`$ gives the same contradiction, proving $`\pi_E`$ is injective on $`K_{(x, m)}`$. Likewise, any second minimizer $`m'`$ of $`f_p(x, \cdot)`$ ties the support $`(q, 0)`$, forcing $`(0, m' - m) \in K_{(x, m)}`$ and hence $`m' = m`$. For $`(y - x, v) \in K_{(x, m)}`$ with $`y \in W`$, the point $`(y, m + v) \in W \times B_F(0, r)`$ ties the support $`(q, 0)`$, so $`f_p(y, m + v) = w_p(x) + q(y - x) \le w_p(y)`$, forcing $`m_p(y) = m_p(x) + v`$ and $`w_p(y) = w_p(x) + q(y - x)`$, hence $`y \in F_{w_p}(x)`$.

Conversely, if $`y \in F_{w_p}(x)`$, then at the midpoint $`\bar{x} = \frac{x+y}{2}`$ and $`\bar{m} = \frac{m_p(x)+m_p(y)}{2}`$ we have
``` math
\tfrac{1}{2}(w_p(x) + w_p(y)) = w_p(\bar{x}) \le f_p(\bar{x}, \bar{m}) \le \tfrac{1}{2}\bigl(f_p(x, m_p(x)) + f_p(y, m_p(y))\bigr) = \tfrac{1}{2}(w_p(x) + w_p(y)),
```
so $`(y, m_p(y)) \in F_{f_p}(x, m_p(x))`$, giving $`y - x \in \pi_E K_{(x, m_p(x))}`$. ◻

</div>

# Polynomial Elicitation Dimension and Optimal-Report Rigidity

How does a polynomial target turn local constancy into a common global set of directions? Pick a point $`c \in U`$ minimizing the flat dimension $`\dim K_x`$, and write $`S = K_c`$ for the directions forgotten at $`c`$. Expanding a polynomial $`P(rs, x + ru) = \sum_{j=0}^D r^j C_j(x, u)`$ along the lifted equality flats $`(s, a(x)) \in K_{(0,x)}`$ forces every coefficient $`C_j(x, a(x)) = 0`$ ($`j \ge 1`$) and links consecutive coefficients by the exact gradient recursion $`\nabla_x C_j(x, u) = \nabla_u C_{j+1}(x, u)`$. Applying a $`C^1`$ straight-characteristic lemma to the dual potential $`Q_s`$ (obtained via Lemma [1](PAPER.pdf#page=5)) propagates constancy downward from $`j = D`$ to $`j = 1`$, forcing $`C_j(z, 0) = 0`$ identically for all $`z`$ and hence $`K_c \subseteq N(P)`$.

We now determine the exact identifiable elicitation dimension of every polynomial map $`P = (P_i)_{i \in I}`$ on $`E`$, where $`I`$ is an arbitrary (possibly infinite) index set and each $`P_i : E \to \mathbb{R}`$ is a real polynomial.

#### Roadmap of the proof.

Let $`(f, K)`$ be a $`k`$-dimensional atlas on $`U`$ whose equality flats keep $`P`$ constant, and pick a point $`c \in U`$ attaining the minimum flat dimension $`\ell = \min_{x \in U} \dim K_x \ge n - k`$. We prove that *every* direction $`v \in K_c`$ lies in the common kernel
``` math
N(P) = \bigcap_{z \in U,\, i \in I} \ker DP_i(z) = \{v \in E : P_i(z + v) = P_i(z) \text{ for all } z \in E,\ i \in I\}.
```
Split $`E = S \oplus T`$ with $`S = K_c`$ and equip $`T`$ with an inner product. On a small neighborhood of $`c`$, each equality flat is the graph of a continuous linear map $`A(x) : S \to T`$ over $`S`$. Fixing $`s \in S`$ and setting $`a(x) = A(x)s`$, constancy of a scalar component $`P_i`$ along the flat gives $`P_i(rs, x + ra(x)) = P_i(0, x)`$ for all $`r \in \mathbb{R}`$. Expanding in powers of $`r`$, $`P_i(rs, x + ru) = \sum_{j=0}^{D} r^j C_j(x, u)`$, yields $`C_j(x, a(x)) = 0`$ for all $`j \ge 1`$. Our goal is to decouple the base point $`x`$ from the direction $`a(x)`$—proving $`C_j(z, a(x)) = 0`$ for *all* $`z \in T`$—by downward induction on $`j`$ from $`D`$ to $`1`$. Evaluating at $`x = 0`$ (where $`a(0) = 0`$) then forces $`P_i(rs, z) = P_i(0, z)`$ identically, so $`s \in N(P)`$.

Three ingredients execute the downward induction: (1) partial dual potentials (Lemma [2](PAPER.pdf#page=7), following \[15, Lemma 7\]) express $`x(p) = \nabla \phi(p)`$ and $`a(x(p)) = \nabla Q_s(p)`$ as gradients of $`C^1`$ functions of the dual price $`p`$; (2) differentiating the expansion of $`P_i(rs, x + ru)`$ in $`x`$ versus $`u`$ gives the exact recursion $`\nabla_x C_j(x, u) = \nabla_u C_{j+1}(x, u)`$, turning the induction hypothesis $`C_{j+1}(z, \nabla Q_s(p)) = 0`$ into an autonomous Hamilton–Jacobi equation for $`Q_s`$; and (3) a self-contained $`C^1`$ straight-characteristic lemma (Lemma [3](PAPER.pdf#page=8)) freezes $`\nabla Q_s`$ along straight characteristics even when $`H = C_{j+1}(z, \cdot)`$ is nonconvex.

## Partial dual potentials

<div id="lem:dual" class="lemma">

**Lemma 2** (Partial dual). *Let $`(f, K)`$ be an atlas on an open convex neighborhood of $`(0, 0) \in S \times T`$ (with $`T`$ Euclidean) such that $`\dim K_{(s, x)} \ge \dim S`$ everywhere, $`S \times \{0\} = K_{(0, 0)}`$, and $`\{0\} \times T`$ is transverse to $`K_{(0, 0)}`$. Then on a small open product $`B_S(0, r_0) \times B_T(0, \rho_0)`$:*

1.  *For every $`x \in B_T(0, \rho_0)`$ and $`s \in S`$, there is a unique $`A(x)s \in T`$ with $`(s, A(x)s) \in K_{(0, x)}`$, and $`x \mapsto A(x)s`$ is continuous.*

2.  *The slice $`g(x) = f(0, x)`$ is strictly convex, and the set of points $`x_* \in B_T(0, \rho_0)`$ where $`g`$ has a unique supporting functional $`p_* \in \partial g(x_*)`$ is dense.*

3.  *For every such $`(x_*, p_*)`$, there exist a ball $`U_p \ni p_*`$ and $`C^1`$ functions $`\phi, Q_s : U_p \to \mathbb{R}`$ (for each $`s \in S`$) with convex $`\phi(p) = \max_{x \in B_T(0, \rho_0)} (p \cdot x - g(x)) = p \cdot x(p) - g(x(p))`$ such that $`\nabla \phi(p) = x(p) \in B_T(0, \rho_0)`$, $`x(p_*) = x_*`$, $`p \in \partial g(x(p))`$, and $`\nabla Q_s(p) = A(x(p))s`$ on $`U_p`$.*

</div>

<div class="proof">

*Proof.* By the closed graph of $`K`$ and compactness of the unit sphere in $`T`$, transversality $`K_{(s,x)} \cap (\{0\} \times T) = \{0\}`$ persists on a small product $`B_S(0, r_0) \times B_T(0, \rho_0)`$. Comparing dimensions forces $`\dim K_{(s, x)} = \dim S`$, so $`\pi_S : K_{(0, x)} \to S`$ is an isomorphism; this defines $`A(x) : S \to T`$. If $`A(x_m)s`$ were unbounded along $`x_m \to x`$, normalizing $`(s, A(x_m)s)`$ would yield a nonzero unit vector in $`(\{0\} \times T) \cap K_{(0, x)}`$, impossible; every subsequential limit lies in $`K_{(0, x)}`$, proving continuity of $`A(\cdot)s`$.

Transversality makes $`g(x) = f(0, x)`$ strictly convex (any midpoint equality would put a nonzero vertical vector in $`K_{(0, x)}`$). To see density of uniquely supported points, fix any closed ball $`\overline{B}_T(c, \delta) \subseteq B_T(0, \rho_0)`$ and maximize $`g(x) - M\|x - c\|^2`$ over $`\overline{B}_T(c, \delta)`$. For $`M > (\max_{\overline{B}} g - g(c))/\delta^2`$, the maximum occurs at an interior point $`x_* \in B_T(c, \delta)`$. At $`x_*`$, $`g(x_* + h) - g(x_*) \le 2M(x_* - c) \cdot h + M\|h\|^2`$, so every $`p \in \partial g(x_*)`$ satisfies $`p \cdot h \le 2M(x_* - c) \cdot h + M\|h\|^2`$ for all small $`h`$ of either sign, forcing $`p = 2M(x_* - c)`$.

Now fix $`x_* \in B_T(0, \rho_0)`$ and $`p_* \in \partial g(x_*)`$. Since $`g`$ is strictly convex, $`g(x) - p_* \cdot x`$ has a strict minimum at $`x_*`$. Applying the barrier argument of Lemma [1](PAPER.pdf#page=5) on a small closed ball $`\overline{B}_T(x_*, \delta)`$ yields small neighborhoods $`U_s \ni 0`$ and $`U_p \ni p_*`$ on which $`w(s, p) = \min_{x \in \overline{B}_T(x_*, \delta)} (f(s, x) - p \cdot x)`$ is attained at a unique interior minimizer $`m(s, p) \in B_T(x_*, \delta)`$, continuous in $`(s, p)`$. Write $`x(p) = m(0, p)`$ and $`\phi(p) = -w(0, p) = \max_{x \in \overline{B}_T(x_*, \delta)} (p \cdot x - g(x))`$; by Lemma [1](PAPER.pdf#page=5)(1), $`x(p)`$ minimizes $`g(x) - p \cdot x`$ over all of $`B_T(0, \rho_0)`$, so $`\phi(p) = \max_{x \in B_T(0, \rho_0)} (p \cdot x - g(x)) = p \cdot x(p) - g(x(p))`$ (the local Legendre–Fenchel conjugate of $`g`$), with $`x(p_*) = x_*`$. By Lemma [1](PAPER.pdf#page=5) (eliminating $`T`$), for all small $`s \in S`$ and $`p \in U_p`$,
``` math
m(s, p) = x(p) + A(x(p))s, \qquad w(s, p) = w(0, p) + q(p) \cdot s,
```
where $`q(p) \in S^*`$ is the unique $`S`$-component of any support of $`f`$ at $`(0, x(p))`$ with $`T`$-component $`p`$. Comparing minimizers at $`p`$ and $`p + h`$ gives the subgradient bounds
``` math
-h \cdot m(s, p + h) \le w(s, p + h) - w(s, p) \le -h \cdot m(s, p).
```
Since $`m(s, \cdot)`$ is continuous, $`p \mapsto -w(s, p)`$ is $`C^1`$ with gradient $`m(s, p)`$. At $`s = 0`$ this gives $`\nabla \phi(p) = x(p)`$ (with $`p \in \partial g(x(p))`$ by first-order optimality). Scaling any $`s \in S`$ by $`\lambda > 0`$ so $`\lambda s \in U_s`$ and taking $`Q_s(p) = \lambda^{-1}(w(0, p) - w(\lambda s, p))`$ gives a $`C^1`$ function with $`\nabla Q_s(p) = \lambda^{-1}(m(\lambda s, p) - m(0, p)) = A(x(p))s`$. ◻

</div>

## Straight characteristics for nonconvex $`C^1`$ Hamiltonians

<div id="lem:char" class="lemma">

**Lemma 3** ($`C^1`$ straight-characteristic lemma). *Let $`U \subseteq T`$ be open in a finite-dimensional Euclidean space $`T`$. Suppose $`Q : U \to \mathbb{R}`$ is $`C^1`$ with $`a = \nabla Q`$, $`H : T \to \mathbb{R}`$ is $`C^1`$ on all of $`T`$, and $`H(a(y)) = 0`$ for all $`y \in U`$. Then for every $`y_0 \in U`$,
``` math
a\bigl(y_0 - t \nabla H(a(y_0))\bigr) = a(y_0)
```
for all sufficiently small $`t \in \mathbb{R}`$ (both positive and negative).*

</div>

For smooth $`H`$, an alternative symplectic proof follows from $`C^0`$-rigidity of coisotropic submanifolds \[14, Prop. 17 and §6\]. The elementary finite-dimensional proof below works directly in $`C^1`$ via Euler transport, gradient descent, and Brouwer’s fixed point theorem, and is formalized completely in Lean.

<div class="proof">

*Proof.* Fix concentric closed balls $`Y = \overline{B}(y_0, \rho) \Subset X = \overline{B}(y_0, 4\rho) \subseteq U`$ and a closed ball $`V = \overline{B}(0, R)`$ ($`R > 1`$) such that $`a(X) \subseteq \overline{B}(0, R - 1)`$. Define the continuous averaged gradient
``` math
b(x, v) = \int_0^1 \nabla H\bigl(a(x) + \tau(v - a(x))\bigr)\, d\tau,
```
so that $`b(x, v) \cdot (v - a(x)) = H(v) - H(a(x)) = H(v)`$. Let $`B = \max_{X \times \overline{B}(0, R+1)} \|b\| + 1`$, and fix any $`t \in \mathbb{R}`$ with $`|t| B < \rho`$. On $`X \times X \times \overline{B}(0, R+1)`$, consider
``` math
F_s(x, y, v) = Q(x) + (y - x) \cdot v - s H(v) - Q(y) - \|y - y_0\|^2.
```
Direct differentiation gives $`\nabla_x F_s = a(x) - v`$ and $`\partial_s F_s = -H(v) = b(x, v) \cdot \nabla_x F_s`$. Consequently, along an Euler step $`(s, x) \mapsto (s + h,\, x - h b(x, v))`$ with $`(y, v)`$ fixed, the first-order terms cancel and $`F`$ changes by $`o(|h|)`$ uniformly on compact sets. Iterating $`N`$ equal steps from $`s = 0`$ to $`s = t`$ starting from $`(y, y, v)`$ for $`(y, v) \in Y \times V`$ displaces $`x`$ by at most $`|t|B < \rho`$ (keeping $`x \in \overline{B}(y_0, 2\rho)`$) and produces a continuous map $`(y, v) \mapsto (x_1, y, v)`$ with
``` math
F_t(x_1, y, v) \le F_0(y, y, v) + \epsilon = -\|y - y_0\|^2 + \epsilon,
```
where $`\epsilon > 0`$ can be made arbitrarily small by choosing $`N`$ large.

Suppose for contradiction that $`a(y_0 - t \nabla H(a(y_0))) \ne a(y_0)`$. Compute the three partial gradients of $`F_t`$:
``` math
\nabla_x F_t = a(x) - v, \qquad \nabla_v F_t = y - x - t \nabla H(v), \qquad \nabla_y F_t = v - a(y) - 2(y - y_0).
```
If $`\|y - y_0\|^2 + \|\nabla F_t(x, y, v)\|^2 = 0`$, then $`y = y_0`$, $`v = a(y_0)`$, $`a(x) = v = a(y_0)`$, and $`x = y_0 - t\nabla H(a(y_0))`$, contradicting our assumption. By compactness of $`X \times Y \times V`$, there is $`\eta > 0`$ such that $`\|y - y_0\|^2 + \|\nabla F_t(x, y, v)\|^2 \ge \eta`$ throughout $`X \times Y \times V`$.

Apply one continuous gradient-descent step $`z' = z - \lambda \nabla F_t(z)`$ to $`z = (x_1, y, v) \in \overline{B}(y_0, 2\rho) \times Y \times V`$. Because $`\nabla F_t`$ is bounded (say $`\|\nabla F_t\| \le M`$) and uniformly continuous on the compact neighborhood $`X \times \overline{B}(y_0, 2\rho) \times \overline{B}(0, R+1)`$, there exists $`\lambda \in (0, 1)`$ (independent of $`N`$) such that: (i) the displacements $`\|x' - x_1\|`$, $`\|y' - y\|`$, $`\|v' - v\|`$ are strictly smaller than $`\rho`$, $`\rho`$, and $`1`$ respectively (so $`x' \in \overline{B}(y_0, 3\rho)`$, $`y' \in \overline{B}(y_0, 2\rho) \subseteq X`$, and $`v' \in \overline{B}(0, R+1)`$), and (ii) along the segment $`[z, z']`$, $`\|\nabla F_t(z - \tau\lambda \nabla F_t(z)) - \nabla F_t(z)\| \cdot M \le \frac{1}{4}\eta`$ for all $`\tau \in [0, 1]`$, whence
``` math
F_t(z') - F_t(z) = -\lambda \int_0^1 \nabla F_t\bigl(z - \tau\lambda \nabla F_t(z)\bigr) \cdot \nabla F_t(z)\, d\tau \le -\lambda \|\nabla F_t(z)\|^2 + \tfrac{1}{4}\lambda\eta.
```
Combining this with $`F_t(z) \le -\|y - y_0\|^2 + \epsilon \le -\lambda \|y - y_0\|^2 + \epsilon`$ gives
``` math
F_t(x', y', v') \le \epsilon - \lambda\bigl(\|y - y_0\|^2 + \|\nabla F_t(z)\|^2\bigr) + \tfrac{1}{4}\lambda\eta \le \epsilon - \tfrac{3}{4}\lambda \eta.
```
Transporting backward from $`s = t`$ to $`s = 0`$ in $`N`$ equal Euler steps with $`(y', v')`$ fixed sends $`x' \mapsto x'' \in X`$. Taking $`N`$ large enough that both forward and backward transport errors are below $`\frac{1}{4}\lambda \eta`$ produces a continuous map $`(y, v) \mapsto (x'', y', v')`$ on $`Y \times V`$ with
``` math
F_0(x'', y', v') < 0 \qquad \text{for all } (y, v) \in Y \times V.
```

Finally, define the continuous chord-average $`A_0(x) = \int_0^1 a(y_0 + \tau(x - y_0))\, d\tau`$, so $`Q(x) - Q(y_0) = A_0(x) \cdot (x - y_0)`$ and $`A_0(X) \subseteq \overline{B}(0, R - 1)`$. The continuous map $`\Phi : Y \times V \to Y \times V`$,
``` math
\Phi(y, v) = \bigl(y_0 + (y - y'),\, A_0(x'') + (v - v')\bigr),
```
maps $`Y \times V`$ into itself by the descent displacement bounds $`\|y - y'\| < \rho`$ and $`\|v - v'\| < 1`$. By Brouwer’s fixed point theorem, $`\Phi`$ has a fixed point $`(y, v)`$, where $`y' = y_0`$ and $`v' = A_0(x'')`$. Evaluating $`F_0`$ at $`(x'', y', v')`$ gives $`F_0(x'', y_0, A_0(x'')) = Q(x'') + (y_0 - x'') \cdot A_0(x'') - Q(y_0) = 0`$, a contradiction. ◻

</div>

## Main polynomial theorem, rigidity, and corollaries

For any family of differentiable functions $`P = (P_i)_{i \in I}`$ on $`E`$ and any subset $`S_0 \subseteq E`$, denote
``` math
\mathop{\mathrm{Rows}}(S_0, P) = \mathop{\mathrm{span}}\bigl\{DP_i(z) \in E^* : z \in S_0,\ i \in I\bigr\},
\qquad
N(P) = \mathop{\mathrm{Rows}}(E, P)^\perp.
```
For polynomials, $`DP_i(z)v`$ is a polynomial in $`z`$, so vanishing on a nonempty open set $`U`$ is equivalent to vanishing on all of $`E`$; hence $`\mathop{\mathrm{Rows}}(U, P) = \mathop{\mathrm{Rows}}(E, P)`$ and $`N(P) = \{v \in E : P_i(z + v) = P_i(z)\ \forall z \in E,\ i \in I\}`$.

<div id="thm:poly" class="theorem">

**Theorem 2** (Polynomial elicitation dimension and optimal-report rigidity). *Let $`P = (P_i)_{i \in I}`$ be any family of polynomials on $`E`$, let $`U \subseteq E`$ be a nonempty open convex chart, and let $`r = \dim \mathop{\mathrm{Rows}}(U, P) = \mathop{\mathrm{codim}}_E N(P)`$.*

1.  **(Exact cost and germs)* For every $`x \in U`$, $`e_U(P) = g_x(P) = r`$.*

2.  **(Additivity)* For any target $`H : V \to B`$ on any nonempty open convex chart $`V`$, $`e_{U \times V}(P \oplus H) = r + e_V(H)`$.*

3.  **(Rigidity of optimal reports)* Every $`r`$-dimensional scheme $`(R, S, V)`$ for $`P`$ on $`U`$ factors through the linear quotient $`E / N(P)`$: if $`x, y \in U`$ and $`y - x \in N(P)`$, then $`R(x) = R(y)`$. Moreover, there is an open dense subset $`U_0 \subseteq U`$ on which the fibers of $`R`$ coincide exactly with the coset sections $`(x + N(P)) \cap U`$.*

</div>

<div class="proof">

*Proof.* The upper bound $`e_U(P) \le r`$ is immediate: since $`P`$ is constant on cosets of $`N(P)`$, choosing a linear map $`M : E \to \mathbb{R}^r`$ with $`\ker M = N(P)`$ yields a linear scheme of dimension $`r`$.

For the lower bound, let $`(f, K)`$ be any $`k`$-dimensional atlas on $`U`$ such that $`P`$ is constant on every equality flat $`F_f(x)`$. Pick $`c \in U`$ attaining the minimum flat dimension $`\ell = \min_{x \in U} \dim K_x`$. We prove $`K_c \subseteq N(P)`$. Translate $`c`$ to $`0`$, write $`S = K_c`$, choose a Euclidean complement $`T`$ so $`E = S \oplus T`$, and apply Lemma [2](PAPER.pdf#page=7) to obtain the continuous lift $`A(x) : S \to T`$ on $`B_T(0, \rho_0)`$ with $`A(0) = 0`$.

Fix one index $`i \in I`$ (writing $`P`$ for $`P_i`$) and one $`s \in S`$, and put $`a(x) = A(x)s`$. Expand $`P(rs, x + ru) = \sum_{j=0}^D r^j C_j(x, u)`$ as a polynomial in $`r`$ with polynomial coefficients $`C_j(x, u)`$ (setting $`C_{D+1} \equiv 0`$). Since $`(s, a(x)) \in K_{(0, x)}`$ and $`P`$ is constant along equality flats, $`P(rs, x + ra(x)) = P(0, x)`$ for all small $`r`$, so $`C_j(x, a(x)) = 0`$ for every $`j \ge 1`$ and $`x \in B_T(0, \rho_0)`$. Differentiating $`P(rs, x + ru) = \sum_{j=0}^D r^j C_j(x, u)`$ with respect to $`x`$ and with respect to $`u`$ gives
``` math
\sum_{j=0}^D r^j \nabla_x C_j(x, u) = \nabla_x P(rs, x + ru),
\qquad
\sum_{j=0}^{D-1} r^{j+1} \nabla_u C_{j+1}(x, u) = r \nabla_x P(rs, x + ru),
```
because $`C_0(x, u) = P(0, x)`$ is independent of $`u`$. Multiplying the first identity by $`r`$ and comparing coefficients of $`r^{j+1}`$ (with $`C_{D+1} \equiv 0`$) yields the exact recursion
``` math
\nabla_x C_j(x, u) = \nabla_u C_{j+1}(x, u) \qquad (0 \le j \le D).
```

We prove by downward induction on $`j = D + 1, D, \dots, 1`$ that
``` math
\label{eq:star}
C_j(z, a(x)) = 0 \qquad \text{for all } z \in T \text{ and all } x \in B_T(0, \rho_0).
```
The base case $`j = D + 1`$ holds since $`C_{D+1} \equiv 0`$. Assume [1](PAPER.pdf#page=10) for $`j + 1`$. Fix a uniquely supported point $`x_* \in B_T(0, \rho_0)`$ with unique support $`p_* \in \partial g(x_*)`$ and set $`u_* = a(x_*)`$. By Lemma [2](PAPER.pdf#page=7), on a ball $`U_p \ni p_*`$ we have $`C^1`$ potentials $`\phi, Q_s`$ with $`\nabla \phi(p) = x(p)`$ and $`\nabla Q_s(p) = a(x(p))`$. Define
``` math
W = \mathop{\mathrm{span}}\bigl\{\nabla_x C_j(z, u_*) : z \in T\bigr\} \subseteq T.
```
For every $`z \in T`$, the polynomial Hamiltonian $`H_z(u) = C_{j+1}(z, u)`$ vanishes on $`\nabla Q_s(U_p)`$ by [1](PAPER.pdf#page=10) for $`j + 1`$, and its gradient at $`u_*`$ is $`\nabla H_z(u_*) = \nabla_x C_j(z, u_*)`$ by the recursion. Every finite linear combination $`H = \sum_m \alpha_m H_{z_m}`$ likewise satisfies $`H(\nabla Q_s(p)) = 0`$ on $`U_p`$. Applying Lemma [3](PAPER.pdf#page=8) to each linear combination shows that for every direction $`w \in W`$, the set $`\{t \in [0, 1] : \nabla Q_s(p_* + tw) = u_*\}`$ contains $`0`$ (since $`x(p_*) = x_*`$) and is both closed and open in $`[0, 1]`$ whenever $`p_* + [0, 1]w \subseteq U_p`$ (applying Lemma [3](PAPER.pdf#page=8) with $`H`$ chosen so $`\nabla H(u_*) = w`$ propagates along both signs of $`t`$). Hence there is $`\delta > 0`$ such that
``` math
a(x(p_* + w)) = \nabla Q_s(p_* + w) = u_* \qquad \text{for all } w \in \overline{B}_W(0, \delta).
```

Now consider the convex function $`h_{x_*}(w) = \phi(p_* + w) - w \cdot x_*`$ on $`\overline{B}_W(0, \delta)`$. Its minimum on $`\overline{B}_W(0, \delta)`$ is strictly attained at $`w = 0`$: if $`h_{x_*}(w) \le h_{x_*}(0)`$, then $`\phi(p_* + w) \le \phi(p_*) + w \cdot x_* = (p_* + w) \cdot x_* - g(x_*)`$, whereas $`\phi(p_* + w) = \max_{x \in B_T(0, \rho_0)} ((p_* + w) \cdot x - g(x))`$ by Lemma [2](PAPER.pdf#page=7)(3); hence $`x_*`$ minimizes $`g(x) - (p_* + w) \cdot x`$ over $`B_T(0, \rho_0)`$, so $`p_* + w \in \partial g(x_*) = \{p_*\}`$ and $`w = 0`$. By compactness of $`\partial B_W(0, \delta)`$, for every $`z`$ in a small neighborhood of $`x_*`$ in $`T`$, $`h_z(w) = \phi(p_* + w) - w \cdot z`$ attains its minimum at an interior point $`w_z \in B_W(0, \delta)`$. First-order optimality in $`W`$ gives $`x(p_* + w_z) - z \in W^\perp`$ (for $`W = \{0\}`$, take $`w_z = 0`$). Since every gradient $`\nabla_x C_j(\cdot, u_*)`$ lies in $`W`$, the polynomial $`z \mapsto C_j(z, u_*)`$ is constant along $`W^\perp`$, so
``` math
C_j(z, u_*) = C_j\bigl(x(p_* + w_z),\, u_*\bigr) = C_j\bigl(x(p_* + w_z),\, a(x(p_* + w_z))\bigr) = 0.
```
Thus $`z \mapsto C_j(z, u_*)`$ vanishes on an open neighborhood of $`x_*`$, hence identically on $`T`$. Because uniquely supported points $`x_*`$ are dense in $`B_T(0, \rho_0)`$ (Lemma [2](PAPER.pdf#page=7)) and $`a`$ is continuous, [1](PAPER.pdf#page=10) holds for all $`x \in B_T(0, \rho_0)`$, completing the induction.

Evaluating [1](PAPER.pdf#page=10) at $`x = 0`$ (where $`a(0) = 0`$) gives $`C_j(z, 0) = 0`$ for all $`j \ge 1`$ and $`z \in T`$, so $`P(rs, z) = P(0, z)`$ for all $`r \in \mathbb{R}`$, $`z \in T`$, and $`s \in S`$. Because $`S`$ is a linear subspace, $`P(s_0 + s, z) = P(0, z) = P(s_0, z)`$ for all $`(s_0, z) \in S \times T`$ and $`s \in S`$, whence $`K_c = S \subseteq N(P)`$. This gives $`r = \mathop{\mathrm{codim}}_E N(P) \le \mathop{\mathrm{codim}}_E K_c \le k`$ and $`e_U(P) = r`$. Applying this on every open convex subchart yields $`g_x(P) = r`$, and Theorem [3](PAPER.pdf#page=12) (proved in Section [4](PAPER.pdf#page=12) directly from Theorem [1](PAPER.pdf#page=4) and Lemma [1](PAPER.pdf#page=5)) gives part (2).

For part (3), let $`(f, K)`$ be the atlas of an $`r`$-dimensional scheme $`R`$. Inside any nonempty open ball $`B \subseteq U`$, let $`c \in B`$ minimize $`\dim K_x`$ on $`B`$. By openness of minimum-dimension transversality, $`\dim K_x = \dim K_c`$ on an open neighborhood $`B' \subseteq B`$ of $`c`$, and the proof above gives $`K_x \subseteq N(P)`$ on $`B'`$. Because $`r = \mathop{\mathrm{codim}}_E N(P)`$ and $`\dim E \le r + \dim K_x`$, we get $`K_x = N(P)`$ on $`B'`$. The union $`U_0`$ of all such neighborhoods $`B'`$ is open and dense in $`U`$, and for every $`x \in U_0`$ the equality $`K_x = N(P)`$ identifies the fiber of $`R`$ through $`x`$ with $`(x + N(P)) \cap U`$. For any $`v \in N(P)`$, the set $`\{x \in U : v \notin K_x\}`$ is open (by the closed graph of $`K`$) and disjoint from dense $`U_0`$, hence empty. Thus $`N(P) \subseteq K_x`$ for all $`x \in U`$, so $`y - x \in N(P) \implies R(x) = R(y)`$. ◻

</div>

The open-dense caveat in part (3) is sharp: for $`P(x, y) = (x, xy)`$ ($`r = 2`$, $`N(P) = \{0\}`$) on $`|x| < 1`$, $`|y| < \frac{1}{2}`$, the convex potential $`f(x, y) = x^2(1 + y^2)`$ has positive-definite Hessian away from $`x = 0`$ (determinant $`4x^2(1 - 3y^2) > 0`$) and vanishes along $`x = 0`$ (where $`P = (0, 0)`$), yielding an optimal $`2`$-dimensional scheme with an exceptional line fiber.

#### Computing the rank and examples.

Expand each partial derivative $`\partial_{x_j} P_i(x)`$ in the monomial basis of $`x`$ and stack the coefficient covectors across all monomials and components $`i`$; its ordinary matrix rank is $`r`$. For $`P(X) = \det(X)`$ on $`m \times m`$ matrices ($`n = m^2`$), at a permutation matrix with a $`1`$ in entry $`(i, j)`$ and that entry replaced by $`0`$, every cofactor except the $`(i, j)`$ cofactor has a zero row or column, so $`D\det(X) = \pm e_{ij}^*`$; hence $`e_U(\det) = m^2`$ on every open convex chart. For a quadratic $`P(x) = x^\top A x + b^\top x + c`$, $`DP(x) = x^\top(A + A^\top) + b^\top`$, so $`e_U(P) = \mathop{\mathrm{rank}}\bigl[\begin{smallmatrix} A + A^\top \\ b^\top \end{smallmatrix}\bigr]`$.

<div id="cor:moments" class="corollary">

**Corollary 1** (Transfer to convex classes of probability laws). *Let $`\mathcal{P}`$ be any convex set of probability laws (possibly infinite-dimensional and including its boundary) on which $`T(\mu) = \mathbb{E}_\mu[Z] \in \mathbb{R}^n`$ exists and has full affine hull $`\mathop{\mathrm{aff}}(T(\mathcal{P})) = \mathbb{R}^n`$. For any polynomial map $`P`$ on $`\mathbb{R}^n`$, the identifiable elicitation dimension of $`\mu \mapsto P(T(\mu))`$ on $`\mathcal{P}`$ (over all one-observation schemes, or more generally affine schemes on $`\mathcal{P}`$) equals $`r = \dim \mathop{\mathrm{Rows}}(\mathbb{R}^n, P)`$.*

</div>

<div class="proof">

*Proof.* Pick $`x \in \mathop{\mathrm{int}}(T(\mathcal{P}))`$ and an $`n`$-simplex $`\Delta`$ containing $`x`$ in its interior whose vertices $`v_0, \dots, v_n`$ lie in $`T(\mathcal{P})`$. Choose preimage laws $`\mu_m \in \mathcal{P}`$ with $`T(\mu_m) = v_m`$ and define the affine section $`j : \mathop{\mathrm{int}}(\Delta) \to \mathcal{P}`$ by barycentric interpolation, so $`T \circ j = \mathrm{id}`$. Pulling back any $`k`$-dimensional scheme for $`P \circ T`$ on $`\mathcal{P}`$ along $`j`$ yields a $`k`$-dimensional scheme for $`P`$ on $`\mathop{\mathrm{int}}(\Delta)`$ (even if the original scheme distinguishes laws with identical moments), giving $`k \ge g_x(P) = r`$ by Theorem [2](PAPER.pdf#page=9). Conversely, taking linear $`M : \mathbb{R}^n \to \mathbb{R}^r`$ with $`\ker M = N(P)`$, the one-observation score $`2q \cdot MZ - \|q\|^2`$ and equations $`MZ - q = 0`$ (for report $`q \in \mathbb{R}^r`$) achieve dimension $`r`$ on $`\mathcal{P}`$ (requiring only finiteness of $`\mathbb{E}_\mu[Z]`$). For a smaller affine hull, first pass to its intrinsic affine coordinates. ◻

</div>

<div id="cor:locked" class="corollary">

**Corollary 2** (Nonpolynomial targets locked to a polynomial). *If $`G : U \to A`$ and a polynomial map $`P`$ on $`E`$ satisfy (i) $`P(x) = P(y) \implies G(x) = G(y)`$ on $`U`$, and (ii) whenever $`G`$ is constant on $`L \cap U`$ for an affine line $`L \subseteq E`$, $`P`$ is constant on $`L \cap U`$, then $`e_U(G) = \dim \mathop{\mathrm{Rows}}(U, P)`$ with the same optimal-report rigidity as Theorem [2](PAPER.pdf#page=9).*

</div>

<div class="proof">

*Proof.* Condition (i) supplies the linear upper bound via $`E/N(P)`$; condition (ii) forces $`P`$ to be constant on every equality flat of any atlas for $`G`$, which is the exact hypothesis used in the proof of Theorem [2](PAPER.pdf#page=9). (For example, $`G(x) = \cos(P(x))`$ for scalar polynomial $`P`$ satisfies both conditions because the image of an interval under $`P`$ is connected while each cosine fiber is discrete.) ◻

</div>

<div id="cor:perspective" class="corollary">

**Corollary 3** (Perspective invariance and ratios with a shared denominator). *On $`\{(s, x) \in \mathbb{R}\times E : s > 0\}`$, write $`\pi(s, x) = x/s`$. For every target $`G`$ and every $`(s, x)`$ with $`s > 0`$, $`g_{(s, x)}(G \circ \pi) = g_{x/s}(G)`$. In particular, for any polynomial map $`P`$ and any nonempty open convex $`V \subseteq (0, \infty) \times E`$, $`e_V(P \circ \pi) = \dim \mathop{\mathrm{Rows}}(E, P)`$.*

</div>

<div class="proof">

*Proof.* Multiplying every affine score $`S_r(z)`$ and every identification equation $`V_r z + c_r = 0`$ of a local scheme at $`x/s`$ by $`s > 0`$ yields homogeneous linear functions of $`(s, x)`$ preserving both strict inequalities and zero sets, giving $`g_{(s, x)}(G \circ \pi) \le g_{x/s}(G)`$. Restricting along $`z \mapsto (s, sz)`$ gives the reverse inequality. For a polynomial map $`P`$, multiplying the global $`r`$-dimensional linear scheme for $`P`$ on $`E`$ by $`s > 0`$ yields $`e_V(P \circ \pi) \le r = \dim \mathop{\mathrm{Rows}}(E, P)`$ on $`V`$, while every germ at $`(s, x) \in V`$ gives $`e_V(P \circ \pi) \ge g_{(s, x)}(P \circ \pi) = g_{x/s}(P) = r`$ by Theorem [2](PAPER.pdf#page=9). ◻

</div>

# Direct Sums and Moving Linear Observations

The same partial-minimization engine (Lemma [1](PAPER.pdf#page=5)) yields universal germ additivity on affine products and a regularity-free transport theorem for moving linear maps.

## Direct Sums and Mixed Lower Bounds

<div id="thm:direct-sum" class="theorem">

**Theorem 3** (Direct sums and mixed lower bound). *Let $`G : U \to A`$ and $`H : V \to B`$ be arbitrary targets on nonempty open convex charts $`U \subseteq E`$, $`V \subseteq F`$, and define $`(G \oplus H)(x, y) = (G(x), H(y))`$ on $`U \times V`$. Then for every $`a \in U`$ and $`b \in V`$,
``` math
g_a(G) + e_V(H) \le e_{U \times V}(G \oplus H) \le e_U(G) + e_V(H),
\qquad
g_{(a, b)}(G \oplus H) = g_a(G) + g_b(H).
```
In particular, if $`g_a(G) = e_U(G)`$ for some $`a \in U`$, or (exchanging factors) $`g_b(H) = e_V(H)`$ for some $`b \in V`$, then $`e_{U \times V}(G \oplus H) = e_U(G) + e_V(H)`$.*

</div>

<div class="proof">

*Proof.* For the upper bound, concatenate optimal schemes for $`G`$ on $`U`$ and $`H`$ on $`V`$, adding their expected scores and stacking their identification equations; the combined scheme has dimension $`e_U(G) + e_V(H)`$.

For the mixed lower bound, let $`(f, K)`$ be an optimal $`k`$-dimensional atlas for $`G \oplus H`$ on $`U \times V`$, where $`k = e_{U \times V}(G \oplus H)`$. Restricting $`(f, K)`$ to the vertical slice $`\{a\} \times V`$ produces an atlas for $`H`$ on $`V`$ whose direction space at $`y \in V`$ is $`L_y = \{v \in F : (0, v) \in K_{(a, y)}\}`$. By Theorem [1](PAPER.pdf#page=4), there exists $`y_0 \in V`$ with $`\mathop{\mathrm{codim}}_F L_{y_0} \ge e_V(H)`$ (otherwise the restricted atlas would yield a scheme for $`H`$ of dimension $`< e_V(H)`$). Choose a linear complement $`T \subseteq F`$ to $`L_{y_0}`$, so $`\dim T = \mathop{\mathrm{codim}}_F L_{y_0} \ge e_V(H)`$ and $`T \cap L_{y_0} = \{0\}`$.

Restrict $`(f, K)`$ to $`U \times V_T`$, where $`V_T = \{v \in T : y_0 + v \in V\}`$ is an open convex neighborhood of $`0 \in T`$, via the affine embedding $`(x, v) \mapsto (x, y_0 + v)`$. The pulled-back atlas has budget $`k`$ and satisfies $`(0, v) \in \tilde{K}_{(a, 0)} \implies v \in T \cap L_{y_0} = \{0\}`$. Applying Lemma [1](PAPER.pdf#page=5) at $`p = 0`$ yields a convex potential $`w_0`$ on an open convex neighborhood $`W \subseteq U`$ of $`a`$ with equality spaces $`\pi_E \tilde{K}_{(x, m_0(x))}`$. Since $`F_{w_0}(x)`$ lifts to $`F_{\tilde{f}}(x, m_0(x))`$, constancy of $`G \oplus H`$ on the lifted flat forces constancy of $`G`$ on $`F_{w_0}(x)`$. Because $`\pi_E`$ is injective on $`K_x' := \tilde{K}_{(x, m_0(x))}`$,
``` math
\mathop{\mathrm{codim}}_E(\pi_E K_x') = \dim E - \dim K_x' = (\dim E + \dim T - \dim K_x') - \dim T \le k - \dim T.
```
By Theorem [1](PAPER.pdf#page=4), $`g_a(G) \le e_W(G) \le k - \dim T \le k - e_V(H)`$.

For germs, any open convex neighborhood of $`(a, b)`$ contains a product $`U' \times V'`$ of open convex neighborhoods of $`a`$ and $`b`$; applying the mixed lower bound on $`U' \times V'`$ gives $`e_{U' \times V'}(G \oplus H) \ge g_a(G) + e_{V'}(H) \ge g_a(G) + g_b(H)`$. Concatenating optimal local schemes on neighborhoods attaining $`g_a(G)`$ and $`g_b(H)`$ gives the matching upper bound. ◻

</div>

<div class="remark">

*Remark 1* (Open global-gap problem). Exchanging factors gives $`e_{U \times V}(G \oplus H) \ge \max\bigl(g_a(G) + e_V(H),\, e_U(G) + g_b(H)\bigr)`$. Any potential global saving $`e_U(G) + e_V(H) - e_{U \times V}(G \oplus H)`$ is therefore bounded above by $`\min\bigl(e_U(G) - \sup_a g_a(G),\, e_V(H) - \sup_b g_b(H)\bigr)`$. Whether strict savings can occur when both factors have strict local-to-global gaps remains open.

</div>

## Moving Linear Observations Without Regularity

We now study targets of the form $`G(z, y) = (M(z)y, z)`$ where the linear measurement $`M(z)`$ depends on a simultaneously recovered selector $`z`$—without assuming continuity or smoothness of $`M`$. Let $`U \subseteq E \times F`$ be nonempty open convex with coordinates $`(z, y)`$, and suppose that for each $`z \in E`$ we are given a linear subspace $`L(z) \subseteq F`$. Define the *local common kernel* at $`z`$ by
``` math
N_z = \{d \in F : d \in L(z') \text{ for all } z' \text{ in some neighborhood of } z\}.
```
We say $`G`$ satisfies the *line-bound hypothesis* with $`L`$ on $`U`$ if whenever $`G`$ is constant along a short segment $`(z, y) + t(v_E, v_F)`$ ($`|t| < \epsilon`$) in $`U`$, we have $`v_E = 0`$ and $`v_F \in L(z)`$; this implies that every atlas $`(f, K)`$ for $`G`$ satisfies the weaker direction bound below.

<div id="thm:transport" class="theorem">

**Theorem 4** (Transport theorem). *Let $`(f, K)`$ be a $`k`$-dimensional atlas for $`G`$ on $`U`$ satisfying the direction bound: for every $`(z, y) \in U`$ and $`(v_E, v_F) \in K_{(z, y)}`$, we have $`v_E = 0`$ and $`v_F \in L(z)`$. Then there exists $`c = (c_E, c_F) \in U`$ such that
``` math
\dim E + \dim F \le k + \dim N_{c_E}.
```
Consequently, if $`G`$ satisfies the line-bound hypothesis, $`N_z \subseteq N`$ for all $`(z, y) \in U`$, and $`G(z, y)`$ depends only on $`(z, y \bmod N)`$, then $`e_U(G) = \dim E + \mathop{\mathrm{codim}}_F N`$. In particular, for $`G(z, y) = (M(z)y, z)`$ with linear maps $`M(z) : F \to B`$, if $`N_z = N`$ on $`U`$ (with $`L(z) = \ker M(z)`$), then $`e_U(G) = \dim E + \mathop{\mathrm{codim}}_F N`$.*

</div>

<div class="proof">

*Proof.* Pick $`c = (c_E, c_F) \in U`$ minimizing $`\dim K_x`$ over $`x \in U`$. By hypothesis, every $`v \in K_c`$ satisfies $`v_E = 0`$, so $`K_c = \{0\} \times D`$ for a subspace $`D \subseteq F`$ with $`\dim D = \dim K_c`$. Choose a complement $`T \subseteq F`$ with $`F = D \oplus T`$. Translate $`c`$ to the origin and identify $`E \times F`$ with $`(E \times D) \times T`$, writing base coordinates $`x = (z, u) \in E \times D`$ and vertical coordinate $`t \in T`$. On a small open product neighborhood of $`(0, 0)`$, the atlas has no nonzero vertical direction at $`(0, 0)`$ (since $`D \cap T = \{0\}`$).

Apply Lemma [1](PAPER.pdf#page=5) to eliminate $`T`$: we obtain a convex neighborhood $`W \subseteq E \times D`$ of $`0`$, a neighborhood $`\Omega \subseteq T^*`$ of $`0`$, unique interior minimizers $`m_p : W \to B_T(0, r)`$, and convex potentials $`w_p(x) = \min_{\|t\| \le r} (f(x, t) - p(t))`$. At every $`x \in W`$ and $`p \in \Omega`$, every direction in $`K_{(x, m_p(x))}`$ has zero $`E`$-component by the direction bound, so $`\pi_{E \times D} K_{(x, m_p(x))} \subseteq \{0\} \times D`$. On the other hand, Lemma [1](PAPER.pdf#page=5) ensures $`\pi_{E \times D}`$ is injective on $`K_{(x, m_p(x))}`$, and minimality of $`\dim K_c`$ gives
``` math
\dim \bigl(\pi_{E \times D} K_{(x, m_p(x))}\bigr) = \dim K_{(x, m_p(x))} \ge \dim K_c = \dim D.
```
Hence $`\pi_{E \times D} K_{(x, m_p(x))} = \{0\} \times D`$ at every $`x \in W`$ and every $`p \in \Omega`$.

Now fix any $`h = (0, d) \in \{0\} \times D`$ small enough that the convex overlap $`W_h = W \cap (W - h)`$ contains $`0`$. For each $`x \in W_h`$ and $`p \in \Omega`$, we have $`x + h \in F_{w_p}(x)`$, so by support transfer (Theorem [1](PAPER.pdf#page=4)), any support slope $`P_x \in (E \times D)^*`$ of $`w_p`$ at $`x`$ also supports $`w_p(\cdot + h)`$ at $`x`$. We claim that two convex functions $`g_1, g_2`$ on a convex set sharing a support slope $`P_x`$ at every point differ by a constant. Indeed, for any $`u, v \in W_h`$,
``` math
P_u(v - u) \le g_i(v) - g_i(u) \le P_v(v - u) \qquad (i = 1, 2),
```
so $`|(g_1(v) - g_1(u)) - (g_2(v) - g_2(u))| \le (P_v - P_u)(v - u)`$. Subdividing the segment $`[u, v]`$ into $`2^j`$ equal subsegments $`[u_m, u_{m+1}]`$ and summing telescopes the slopes:
``` math
\bigl|(g_1(v) - g_1(u)) - (g_2(v) - g_2(u))\bigr| \le \sum_{m=0}^{2^j - 1} (P_{u_{m+1}} - P_{u_m})\bigl(2^{-j}(v - u)\bigr) = 2^{-j}(P_v - P_u)(v - u) \xrightarrow{j \to \infty} 0.
```
Thus $`w_p(x + h) - w_p(x)`$ is independent of $`x \in W_h`$ for every $`p \in \Omega`$.

Fix any linear functional $`\ell \in T^*`$ and differentiate $`t \mapsto w_{t\ell}(x)`$ at $`t = 0`$. Comparing the minimizers $`m_0(x)`$ and $`m_{t\ell}(x)`$ for $`f`$ and $`f_{t\ell}`$ gives, for every small $`t \in \mathbb{R}`$ (with $`t\ell \in \Omega`$),
``` math
-t\,\ell(m_{t\ell}(x)) \le w_{t\ell}(x) - w_0(x) \le -t\,\ell(m_0(x)).
```
Dividing by $`t`$ gives $`-\ell(m_{t\ell}(x)) \le \frac{w_{t\ell}(x) - w_0(x)}{t} \le -\ell(m_0(x))`$ for $`t > 0`$, and the reversed difference-quotient inequalities for $`t < 0`$. By compactness of $`\overline{B}_T(0, r)`$ and uniqueness of $`m_0(x)`$, every subsequential limit of $`m_{t\ell}(x)`$ as $`t \to 0`$ minimizes $`f_0(x, \cdot)`$ and therefore equals $`m_0(x)`$, so $`\left.\frac{d}{dt}\right|_{t=0} w_{t\ell}(x) = -\ell(m_0(x))`$. Differentiating the constancy identity $`w_{t\ell}(x + h) - w_{t\ell}(x) = w_{t\ell}(h) - w_{t\ell}(0)`$ at $`t = 0`$ yields
``` math
\ell\bigl(m_0(x + h) - m_0(x)\bigr) = \ell\bigl(m_0(h) - m_0(0)\bigr)
```
for all $`\ell \in T^*`$, hence $`m_0(x + h) - m_0(x) = m_0(h) - m_0(0)`$. At the anchor $`x = 0`$, we chose $`K_c = \{0\} \times D \times \{0\}`$, so $`(h, 0) \in K_{(0, 0)}`$ and Lemma [1](PAPER.pdf#page=5) gives $`m_0(h) = m_0(0) + 0 = 0`$. Therefore $`m_0(x + h) = m_0(x)`$ for all $`x \in W_h`$. By Lemma [1](PAPER.pdf#page=5), the lift of $`h = (0, d)`$ at $`(x, m_0(x))`$ is $`(0, d, 0) \in K_{(x, m_0(x))}`$. Taking $`x = (z, 0)`$ for all $`z`$ in a neighborhood of $`0`$ and applying the direction bound gives $`d \in L(c_E + z)`$ for all nearby $`z`$. For an arbitrary $`d \in D`$, rescaling by $`\lambda > 0`$ so that $`h = (0, \lambda d) \in W`$ (hence $`0 \in W_h`$) yields $`\lambda d \in L(c_E + z)`$ and therefore $`d \in L(c_E + z)`$ for all nearby $`z`$, proving $`D \subseteq N_{c_E}`$. Hence $`\dim E + \dim F \le k + \dim D \le k + \dim N_{c_E}`$.

The matching upper bound observes $`(z, y \bmod N)`$ linearly, costing $`\dim E + \mathop{\mathrm{codim}}_F N`$. ◻

</div>

<div id="cor:twist" class="corollary">

**Corollary 4** (Coupled multi-block twists). *Let $`W \subseteq \mathbb{R}^{3m}`$ be any nonempty open convex chart with coordinates $`(z, x, y) \in (\mathbb{R}^m)^3`$, and let $`T(z, x, y) = \bigl((x_i + z_i y_i)_{i=1}^m,\, z\bigr)`$. Then $`e_W(T) = g_a(T) = 3m`$ for every $`a \in W`$, and for any target $`G : U \to A`$ on any nonempty open convex chart $`U`$, $`e_{W \times U}(T \oplus G) = 3m + e_U(G)`$.*

</div>

<div class="proof">

*Proof.* More generally, for $`M(z)(x, y) = (x_i + w_i(z) y_i)_{i=1}^m`$ where each $`w_i`$ fails to be locally constant at every selector point, $`x_i + w_i(z')y_i = 0`$ on a neighborhood of $`z`$ forces $`(w_i(z') - w_i(z))y_i = 0`$ for some $`z'`$ with $`w_i(z') \ne w_i(z)`$, hence $`y_i = 0`$ and then $`x_i = 0`$. Thus $`N_z = \{0\}`$ everywhere and Theorem [4](PAPER.pdf#page=13) gives $`e_W(T) = m + 2m = 3m`$. Applying this on every open convex subchart gives $`g_a(T) = 3m`$, and Theorem [3](PAPER.pdf#page=12) gives additivity against any $`G`$. ◻

</div>

Notice that every level set of $`T`$ is an $`m`$-dimensional affine flat (codimension $`2m`$), so single-fiber identification bounds cannot exceed $`2m`$. Frongillo and Kash \[9, §5.3, Example 1\] proved the obstruction for one block under $`C^2`$ scores; Corollary [4](PAPER.pdf#page=14) removes all regularity assumptions and proves that all $`m`$ extra dimensions add across coupled blocks.

<div id="rem:quad" class="remark">

*Remark 2* (Countable-branch quadratics). On an open chart, the direction spaces $`K_x`$ have relatively closed graph: if $`v \notin K_x`$, a short step along $`v`$ has a strict midpoint gap $`f(x) + f(x+tv) - 2f(x + \frac{t}{2}v) > 0`$, which persists near $`(x, v)`$ by continuity of $`f`$. By compactness of the unit sphere in a complement, transversality and minimum flat dimension persist on an open patch. If every constant line lies in a countable union of fixed subspaces, the Baire category theorem traps $`K_x`$ inside a single subspace uniformly on an open subpatch. For a quadratic map $`P(x) = B(x, x) + Ax + b`$ whose null cone $`\{v : B(v, v) = 0\}`$ is a countable union of linear subspaces (such as variance $`y - x^2`$ or covariance $`z - xy`$), splitting the ambient space as $`T \oplus D`$ for the Baire-selected subspace $`D`$ forces every flat direction into $`\{0\} \times D`$; polarization kills the cross term inside $`D`$, and the direction-bound form of Theorem [4](PAPER.pdf#page=13) recovers the exact kernel $`\{v : Av = 0,\ B(z, v) + B(v, z) = 0\ \forall z\}`$ (giving dimensions $`2`$ and $`3`$ for variance and covariance). Section [3](PAPER.pdf#page=6) removed all restrictions on the null cone and on degree.

</div>

# Bayes Risks and Refutation of the Frongillo–Kash Conjecture

Let $`R`$ be an identifiable elicitable report on $`U \subseteq E`$ with expected scores $`S_r(x) = a_r(x) + b_r`$, identification equations $`V_r x + c_r = 0`$, and optimal expected score $`f(x) = S_{R(x)}(x)`$ (so the Bayes risk of the eliciting loss $`-S`$ is $`-f`$).

<div id="prop:bayes" class="proposition">

**Proposition 1** (Complete-line rank and Bayes-risk cost). *If a target $`G`$ admits an atlas $`(h, K)`$ whose spaces $`K_x`$ contain every direction $`v`$ along which $`G(x + tv) = G(x)`$ for small $`|t|`$, then $`e_U(G) = \max_{x \in U} \mathop{\mathrm{codim}}_E K_x`$, this maximum is attained on a germ, and $`e_{U \times V}(G \oplus H) = e_U(G) + e_V(H)`$ for every target $`H : V \to B`$ on any nonempty open convex chart $`V`$. Applying this to the convex potential $`h = \exp \circ f`$ yields
``` math
e_U(-f) = e_U(f) = e_U(R, f) = \max_{x \in U} \mathop{\mathrm{rank}}\begin{bmatrix} V_{R(x)} \\ a_{R(x)} \end{bmatrix}.
```*

</div>

<div class="proof">

*Proof.* Under the complete-line hypothesis, any local atlas $`(h', K')`$ at $`x`$ has $`K'_x \subseteq K_x`$, so $`g_x(G) \ge \mathop{\mathrm{codim}}_E K_x`$; conversely $`(h, K)`$ gives $`e_U(G) \le \max_x \mathop{\mathrm{codim}}_E K_x`$ by Theorem [1](PAPER.pdf#page=4). Additivity follows from Theorem [3](PAPER.pdf#page=12).

For $`h = \exp \circ f`$, strict convexity and strict monotonicity of $`\exp`$ imply that $`2\exp(f(\frac{x+y}{2})) = \exp(f(x)) + \exp(f(y))`$ holds if and only if $`y \in F_f(x)`$ and $`f(x) = f(y)`$, i.e., $`R(x) = R(y)`$ and $`a_{R(x)}(y - x) = 0`$, which is $`y - x \in \ker V_{R(x)} \cap \ker a_{R(x)}`$. Conversely, if $`f(x + tv) = f(x)`$ for small $`|t|`$, then $`h`$ has midpoint equality along $`[x, x + tv]`$, so $`v`$ belongs to this joint kernel. Thus $`h`$ satisfies the complete-line hypothesis for both $`f`$ and $`(R, f)`$, and negating $`f`$ preserves its level sets. ◻

</div>

When every $`V_r`$ has full rank $`k`$, Proposition [1](PAPER.pdf#page=15) yields $`k + 1`$ precisely when $`a_{R(x)}`$ is not a linear combination of the rows of $`V_{R(x)}`$ at some $`x`$, recovering \[11, Cor. 7\] while also handling variable-rank or redundant equations.

#### Refuting the Frongillo–Kash Bayes-risk conjecture.

In Section 6 (“Tighter characterization for Bayes risks”, p. 18 of preprint v3 \[11\]), Frongillo and Kash conjectured that if a loss $`L`$ eliciting a property $`\Gamma`$ has Bayes risk $`\underline{L} = h \circ \Gamma`$ for some link $`h`$, then $`\Gamma`$ must be an invertible link of a linear expectation: $`\Gamma(p) = \phi(\mathbb{E}_p[g(Y)])`$ for invertible $`\phi`$ and some $`g`$. Figure [1](PAPER.pdf#page=16) illustrates why Theorem [5](PAPER.pdf#page=16) refutes this conjecture on the four-outcome simplex: every linear expectation has *parallel* affine level sets, whereas the report $`\Gamma(x, y, z) = (y/x,\, z + y^2/x)`$ has *turning* line fibers along $`d(u) = (1, u, -u^2)`$ whose direction rotates with $`u = y/x`$, even though its smooth eliciting loss (whose pointwise loss $`L((a, b), Y)`$ is nonconvex in $`(a, b)`$) has Bayes risk $`-e^{\Gamma_2(p)}`$.

<figure id="fig:turning">

<figcaption>Geometric contrast behind Theorem [5](PAPER.pdf#page=16). Every linear expectation (a) partitions <span class="math inline"><em>U</em></span> into parallel affine slices with a fixed kernel direction <span class="math inline"><em>d</em></span>. By contrast, the four-outcome report <span class="math inline"><em>Γ</em>(<em>x</em>, <em>y</em>, <em>z</em>) = (<em>y</em>/<em>x</em>, <em>z</em> + <em>y</em><sup>2</sup>/<em>x</em>)</span> (b) has turning 1D line fibers along <span class="math inline"><em>d</em>(<em>u</em>) = (1, <em>u</em>, −<em>u</em><sup>2</sup>)</span> whose slope rotates with <span class="math inline"><em>u</em> = <em>y</em>/<em>x</em></span>, so no invertible transformation of any linear expectation can match its level sets even though its smooth (pointwise nonconvex) loss reveals its own Bayes risk <span class="math inline">−<em>e</em><sup><em>Γ</em><sub>2</sub>(<em>p</em>)</sup></span>.</figcaption>
</figure>

<div id="thm:counterexample" class="theorem">

**Theorem 5** (Counterexample to the Bayes-risk conjecture). *On any nonempty open convex patch $`U \subseteq \{(x, y, z) \in \mathbb{R}^3 : x > 0\}`$ (in particular, the interior of the four-outcome simplex with probabilities $`(x, y, z, 1 - x - y - z)`$), consider the report
``` math
\Gamma(x, y, z) = (u, t) = \bigl(y/x,\; z + y^2/x\bigr)
```
and the smooth loss $`L((a, b), Y) = -S_{a,b}(Y)`$ for $`(a, b) \in \mathbb{R}^2`$, where
``` math
S_{a,b}(Y) = e^b\bigl(1 + \mathbf{1}_{Y=3} + 2a\mathbf{1}_{Y=2} - a^2\mathbf{1}_{Y=1} - b\bigr).
```
Then:*

1.  *$`L`$ uniquely elicits $`\Gamma`$ over all reports $`(a, b) \in \mathbb{R}^2`$, with expected loss Hessian $`\mathop{\mathrm{diag}}(2xe^t, e^t) \succ 0`$ at $`(u, t)`$.*

2.  *The Bayes risk of $`L`$ is $`\underline{L}(p) = -e^t = -e^{\Gamma_2(p)}`$, a smooth function of $`\Gamma(p)`$.*

3.  *$`\Gamma`$ is $`2`$-identifiable via $`V((a, b), Y) = (\mathbf{1}_{Y=2} - a\mathbf{1}_{Y=1},\; \mathbf{1}_{Y=3} + a\mathbf{1}_{Y=2} - b)`$, and $`e_U(\Gamma) = e_U(\underline{L}) = 2`$.*

4.  *For every real vector space $`F`$ (of any dimension) and every linear map $`M : \mathbb{R}^3 \to F`$, it is impossible that $`\Gamma(p) = \Gamma(q) \iff M(p) = M(q)`$ on $`U`$. In particular, $`\Gamma`$ is not an invertible link of $`\mathbb{E}_p[g(Y)]`$ for any $`g`$.*

</div>

<div class="proof">

*Proof.* The affine expected score at $`p = (x, y, z) \in U`$ (equal to $`\mathbb{E}_p[S_{a,b}(Y)]`$ on the four-outcome simplex with weights $`(x, y, z, 1 - x - y - z)`$) is
``` math
S_{a,b}(p) = e^b\bigl(1 + z + 2ay - a^2 x - b\bigr) = e^b\bigl(1 + t - b - x(a - u)^2\bigr).
```
Since $`x > 0`$ and $`1 + (t - b) \le e^{t-b}`$ (with equality only at $`b = t`$), $`S_{a,b}(p) \le e^b(1 + t - b) \le e^t`$, with strict inequality whenever $`a \ne u`$ or $`b \ne t`$. Differentiating $`J(a, b) = -S_{a,b}(p)`$ at $`(u, t)`$ yields $`\partial_{aa} J = 2xe^t`$, $`\partial_{ab} J = 0`$, $`\partial_{bb} J = e^t`$, confirming a positive-definite expected Hessian. The optimal loss is $`\underline{L}(p) = -e^t`$.

The expected identification equations are $`y - ax = 0`$ and $`z + ay - b = 0`$, whose unique solution for $`x > 0`$ is $`(a, b) = (u, t)`$, giving $`e_U(\Gamma) \le 2`$ and $`e_U(\underline{L}) \le 2`$. At any $`p \in U`$, the linear equations have rank $`2`$ (a vector $`(v_x, v_y, v_z)`$ in the kernel with $`v_x = 0`$ satisfies $`v_y = 0`$ and $`v_z = 0`$) and every constant direction of $`\Gamma`$ lies in their kernel, so any equality flat $`K_p`$ of any atlas for $`\Gamma`$ has $`\dim K_p \le 1`$, giving $`e_U(\Gamma) = 2`$; Proposition [1](PAPER.pdf#page=15) likewise gives $`e_U(\underline{L}) = 2`$ since the score gradient $`e^t(-u^2, 2u, 1) = e^t\bigl(u(-u, 1, 0) + (0, u, 1)\bigr)`$ lies in the span of the two identification rows.

Finally, for any $`p \in U`$ and small $`s \in \mathbb{R}`$, along the ray $`d(u) = (1, u, -u^2)`$ we have $`(y + su)/(x + s) = u`$ and $`(z - su^2) + u(y + su) = t`$, so $`\Gamma(p + s\, d(u(p))) = \Gamma(p)`$. Suppose a linear map $`M : \mathbb{R}^3 \to F`$ had the same fibers as $`\Gamma`$ on $`U`$. Fixing $`p \in U`$ and $`d = d(u(p))`$, we get $`M(d) = 0`$. Then for every $`q \in U`$ and small $`s > 0`$, $`M(q + sd) = M(q)`$, forcing $`u(q + sd) = u(q)`$, i.e., $`(y_q + s u(p))/(x_q + s) = y_q / x_q`$, so $`u(q) = u(p)`$ for all $`q \in U`$. Perturbing $`q`$ in the $`y`$-direction gives a contradiction. ◻

</div>

<div class="remark">

*Remark 3* (Mechanism and quantile/expected shortfall). Theorem [5](PAPER.pdf#page=16) applies the joint-elicitation transformation of \[11, Theorem 1\] to the raw score $`z + 2ay - a^2 x`$ (which elicits $`u = y/x`$ with optimal value $`t = z + y^2/x`$), placing the new Bayes risk onto the second report coordinate while keeping the turning fibers $`(1, u, -u^2)`$ of $`u`$. The pointwise loss $`L((a, b), Y)`$ is nonconvex in $`(a, b)`$ (matching the Frongillo–Kash §6 conjecture, which imposes no pointwise convexity condition). Separately, for $`0 < \alpha < 1`$, on the two-parameter mixture chart $`P_{r, u} = (\alpha - u)\delta_0 + r\,\mathrm{Unif}[0, 1] + (1 - \alpha + u - r)\delta_1`$ ($`0 < u < r`$, $`u < \alpha`$, $`r - u < 1 - \alpha`$), the $`\alpha`$-quantile is $`q = u/r`$ and lower-tail expected shortfall is $`\mathrm{ES}_\alpha = \max_z (z - \alpha^{-1}\mathbb{E}_{P_{r,u}}[(z - Y)_+]) = u^2/(2\alpha r)`$; Corollary [3](PAPER.pdf#page=12) gives $`e_U(q) = 1`$, while Proposition [1](PAPER.pdf#page=15) (or observing directly that $`\mathrm{ES}_\alpha`$ has no constant line through any point) gives $`e_U(\mathrm{ES}_\alpha) = e_U(q, \mathrm{ES}_\alpha) = 2`$, recovering the classic dimensions of \[7, 11\] on a minimal chart.

</div>

# Machine-Checked Verification in Lean 4

Every numbered theorem, lemma, proposition, and corollary in Sections [2](PAPER.pdf#page=3)–[5](PAPER.pdf#page=15) is formalized in Lean **4.33.0** across 27 local modules (separately from informal remarks, literature comparisons, and the illustrative Figure [1](PAPER.pdf#page=16); using Mathlib and four source modules from Lyu and Li’s Lean 4.33 Brouwer formalization \[18\], `math-xmum/Brouwer` commit `f9dc162170e8711f78059a87edcd38ffc44a1bfb`). From the project directory, one command compiles all 31 modules from source with `--trust=0` and audits all axiom dependencies in an isolated temporary directory:

    ./verify.sh /path/to/built/lean-4.33-mathlib-workspace

On Lean 4.33.0, this succeeds in about 2.5 minutes with exit code 0; `Audit.lean` confirms that all 68 audited declarations depend solely on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms).

<div id="tab:lean">

| Paper result | Lean file(s) | Key Lean declaration(s) |
|:---|:---|:---|
| Theorem [1](PAPER.pdf#page=4) (Equality-flat) | `AffineModel` | `feasible_iff`, `Scheme.atlas`, `Atlas.realize` |
| Lemma [1](PAPER.pdf#page=5) (Projection) | `Projection` | `Minimum.exists_of_gap`, `Minimum.lift`, `Minimum.project` |
| Theorem [3](PAPER.pdf#page=12) (Direct sums) | `Products` | `mixed_lower`, `germ_pair`, `cost_pair` |
| Theorem [4](PAPER.pdf#page=13) (Transport) | `Parallel`, `Moving` | `transport`, `transport_directions`, `exact_rank`, `moving_cost` |
| Corollary [4](PAPER.pdf#page=14) ($`3m`$ twists) | `Applications` | `probes_cost`, `twist_cost`, `twist_germ`, `twist_pair` |
| Remark [2](PAPER.pdf#page=15) (Quadratics) | `Branches`, `Quadratic`, `Classical` | `Atlas.branch`, `quad_cost`, `variance_cost`, `covariance_cost` |
| Lemma [2](PAPER.pdf#page=7) (Partial dual) | `Prices`, `LocalDual`, `Lifts` | `Dual.gradient`, `Atlas.testable_lift` |
| Lemma [3](PAPER.pdf#page=8) ($`C^1`$ char.) | `Secants`, `Propagation`, `Linking`, `BrouwerBall` | `characteristic`, `fixed_product` |
| Theorem [2](PAPER.pdf#page=9) (Polynomials) | `Family`, `PolynomialAlgebra`, `Coefficients`, `Geometry`, `Polynomial` | `strip_at`, `eval_algebraic`, `Testable.freeze`, `Atlas.rigidity`, `polynomial_cost`, `polynomial_germ`, `polynomial_pair`, `Atlas.optimal_kernel`, `Scheme.optimal_factors` |
| Corollary [1](PAPER.pdf#page=11) (Moments) | `Moments` | `moment_section`, `moment_lower`, `moments_cost` |
| Corollary [2](PAPER.pdf#page=12) (Locked) | `Polynomial` | `locked_cost` |
| Corollary [3](PAPER.pdf#page=12) (Ratios) | `Perspective` | `Feasible.perspective`, `normalize_germ`, `projective_cost`, `ratio_cost` |
| Proposition [1](PAPER.pdf#page=15) (Bayes rank) | `Rewards` | `Atlas.complete_iff`, `Scheme.reward_iff`, `Scheme.reward_pair` |
| Theorem [5](PAPER.pdf#page=16) (Counterex.) | `Cone` | `Cone.eqs`, `Cone.truth`, `Cone.link`, `Cone.turns`, `Cone.cost_eq`, `Cone.risk_cost_eq` |
| Quantile / ES chart | `Risk` | `Risk.quantile`, `Risk.expected_shortfall`, `Risk.dimensions` |

Alignment between paper statements and Lean 4 declarations (all in namespace `EDim`; files carry the `.lean` extension; every listed declaration is audited directly in `Audit.lean` except `Scheme.atlas` and `Atlas.realize`, which are transitively audited as the two directions of `feasible_iff`).

</div>

*Formalization scope.* Lean verifies all main statements directly in the affine-chart model (`Scheme`, `Atlas`, `cost`, `germ` in namespace `EDim`), with polynomials inductively generated by `Algebraic` and bridged to Mathlib’s `MvPolynomial` via `eval_algebraic`. In Corollary [1](PAPER.pdf#page=11), `moments_cost` holds for any convex subset $`C`$ of any real normed space $`E`$ and any affine $`T : E \to X`$ with full affine hull; the translation to probability measures equips $`\mathop{\mathrm{span}}(\mathcal{P})`$ with the total-variation norm and realizes the upper bound by $`2q \cdot MZ - \|q\|^2`$. The elementary analytic checks in the text—the expected-loss Hessian $`\mathop{\mathrm{diag}}(2xe^t, e^t) \succ 0`$ in Theorem [5](PAPER.pdf#page=16)(1), the determinant rank $`e_U(\det) = m^2`$, and the exceptional-line potential $`x^2(1 + y^2)`$—are verified directly rather than formalized as separate Lean lemmas.

## References

99 **[1]** S. Casalaina-Martin, R. Frongillo, T. Morgan, and B. Waggoner. Multi-Observation Elicitation. *Proc. 2017 Conference on Learning Theory (COLT)*, PMLR 65:449–464, 2017. **[2]** K. Dearborn and R. Frongillo. On the indirect elicitability of the mode and modal interval. *Annals of the Institute of Statistical Mathematics*, 72:1095–1108, 2020. (arXiv:1804.07742v3.) **[3]** J. Finocchiaro, R. Frongillo, and B. Waggoner. Unifying Lower Bounds on Prediction Dimension of Consistent Convex Surrogates. *Advances in Neural Information Processing Systems (NeurIPS)*, Vol. 34, 2021. (arXiv:2102.08218.) **[4]** J. Finocchiaro, V. Ganson, and D. Khurana. Smoothed Elicitation Complexity for Approximate $`\Gamma`$-calibration of Discrete Classification Tasks. *Advances in Neural Information Processing Systems (NeurIPS)*, 2026. (arXiv:2605.23017.) **[5]** T. Fissler and Y. Hoga. Backtesting Systemic Risk Forecasts using Multi-Objective Elicitability. *Journal of Business & Economic Statistics*, 42(2):485–498, 2024. (Published online May 2023; arXiv:2104.10673v4.) **[6]** T. Fissler, F. Liu, R. Wang, and L. Wei. Elicitability and identifiability of tail risk measures. *Mathematical Finance*, 36(3):451–464, 2026. (Published online November 2025; arXiv:2404.14136v3.) **[7]** T. Fissler and J. F. Ziegel. Higher order elicitability and Osband’s principle. *The Annals of Statistics*, 44(4):1680–1707, 2016. (arXiv:1503.08123v3.) **[8]** R. M. Frongillo and I. A. Kash. General Truthfulness Characterizations via Convex Analysis. *Web and Internet Economics (WINE 2014)*, LNCS 8877, pp. 354–370; revised arXiv:1211.3043v4, 2019. **[9]** R. Frongillo and I. A. Kash. Vector-Valued Property Elicitation. *Proc. 28th Conference on Learning Theory (COLT)*, PMLR 40:710–727, 2015. **[10]** R. Frongillo and I. A. Kash. On Elicitation Complexity. *Advances in Neural Information Processing Systems (NIPS)*, Vol. 28, pp. 3258–3266, 2015. **[11]** R. M. Frongillo and I. A. Kash. Elicitation complexity of statistical properties. *Biometrika*, 108(4):857–879, 2021. (Author preprint arXiv:1506.07212v3, August 2020.) **[12]** R. Frongillo, I. A. Kash, and S. Becker. Open Problem: Property Elicitation and Elicitation Complexity. *Proc. 29th Conference on Learning Theory (COLT)*, PMLR 49:1655–1658, 2016. **[13]** R. Frongillo and B. Waggoner. Recent Trends in Information Elicitation. *ACM SIGecom Exchanges*, 22(1):122–134, 2024. **[14]** V. Humilière, R. Leclercq, and S. Seyfaddini. Coisotropic rigidity and $`C^0`$-symplectic geometry. *Duke Mathematical Journal*, 164(4):767–799, 2015. (arXiv:1305.1287v2.) **[15]** J. Jia. An Unbounded Gap Between Identification and Identifiable Elicitation: Central Moments. arXiv:2610.24009v1, October 2026. **[16]** N. S. Lambert. Elicitation and Evaluation of Statistical Forecasts. Working paper, Stanford University, June 2019. **[17]** N. Lambert, D. M. Pennock, and Y. Shoham. Eliciting Properties of Probability Distributions. *Proc. 9th ACM Conference on Electronic Commerce (EC 2008)*, pp. 129–138, 2008. **[18]** Y. Lyu and K. Li. Formalizing Scarf, Brouwer, and Nash in Lean. arXiv:2607.05987, July 2026. **[19]** A. Mühlemann and J. F. Ziegel. Isotonic regression for functionals of elicitation complexity greater than one. arXiv:2106.15369, 2021. **[20]** K. Osband. *Providing Incentives for Better Cost Forecasting*. PhD thesis, University of California, Berkeley, 1985. **[21]** I. Steinwart, C. Pasin, R. Williamson, and S. Zhang. Elicitation and Identification of Properties. *Proc. 27th Conference on Learning Theory (COLT)*, PMLR 35:482–526, 2014.
