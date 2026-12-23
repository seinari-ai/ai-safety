# What does additive Bayes regret buy a convex surrogate?

For mean reciprocal rank (MRR), **fixed positive error gives polynomial dimension. Inverse-polynomial error gives superpolynomial, subexponential dimension.** The first loss of even one coordinate occurs much earlier, at error of order $3^{-n}n^{-5/2}$. There are three different questions here: keeping the exact dimension, keeping exponential growth, and escaping polynomial growth.

Mean average precision (MAP) behaves differently: fixed $0<\epsilon<1/8$ costs $\Theta_\epsilon(n)$, compared with $n+\binom n2-2$ at zero. The first MAP dimension drop is at error of order $(1+\log n)/n^{3/2}$. Raw discounted cumulative gain (DCG) keeps all $n-1$ coordinates below the larger of half the discount range and the biggest jump. For multiclass prediction we give the entire staircase including equality at the breakpoints; for top-$k$ we give the exact first breakpoint for **every** list size $1\le k<n$.

## Experiment and quantifiers

The finite nonempty outcome alphabet is $Y$. Write $R_a p=\sum_y p_y R_{ay}$ for reward, $A$ for the finite nonempty action set, and

$$G_\epsilon(p)=\{a:\forall b,\ R_b p-R_a p\le\epsilon\}.$$

A surrogate consists of a nonempty convex $S\subseteq\mathbb R^d$, real convex sections $L_y$ on $S$ and a fixed decoder $\psi:S\to A$. For **each** law $p$ in the full simplex, the infimum of $\ell_p=\sum_y p_y L_y$ must be finite and there must exist $u\in S$ and $\eta>0$ such that

$$\psi(v)\notin G_\epsilon(p)\quad\Longrightarrow\quad \ell_p(v)\ge \ell_p(u)+\eta.$$

Thus every minimizing sequence eventually makes decisions with regret at most $\epsilon$. The allowed regret is closed; the gap is strict, can depend on $p$, and does not require an optimizer. We minimize **report coordinates**, allowing arbitrary links, convex domains and unrestricted decoding time. We write $D_\epsilon$ for this integer, `dim` in [Law](Approx/Law.lean). A loss matrix uses $R=-L_{\rm target}$. Subtracting an outcome-dependent constant from all actions changes none of the gaps.

Here $D_\epsilon$ measures **calibration**. Attained indirect elicitation instead requires an optimizer at every law and a legal decision at each optimizer. The lower-bound obstructions work under either criterion (`Via`); the dimension formulas below use the strict-gap convention. In particular, an attained construction by itself does not give a calibration upper bound.

For ranking, the actions are full permutations of $n$ items. Every subset $y$ of relevant items, including the empty set, is an outcome, and all joint relevance laws are allowed. Positions start at 1. Reciprocal rank pays $1/j$ on the first hit at $j$, zero on a miss. AP pays at each hit the fraction relevant so far divided by $|y|$, summed over positions; the empty outcome pays zero. Binary DCG pays $d_j u(|y|)$ at a hit. The Lean chain scores use summation by parts: `mrr_gap`, `map_gap`, `dcg_gap` prove equality of **differences** for all signed measures, so the tolerance has these exact units. Product laws below are witnesses inside the experiment.

## 1. Exact geometric law, and a finite first-drop test

**Regret transversals** (`law`, `threshold`, `zero_iff`, `antitone`). For a nonempty indexed family of nonnegative masses $P_i$ and arbitrary score rows $B_i(a)$, give each index a site $u_i\in\mathbb R^d$ and heights $h_{iy}\in\mathbb R$. Form the ordinary convex hull $H$ of the sites. For each $x\in H$ let

$$f_y(x)=\inf\{t:(x,t)\in\operatorname{conv}\{(u_i,h_{iy}):i\in I\}\},\qquad b_i(x)=\sum_y P_{iy} f_y(x).$$

Require the vertical fibers to be bounded below, each $b_i$ bounded below on $H$, and levels $t_i>\sum_y P_{iy}h_{iy}$. A forbidden transversal assigns to **every** candidate action $a$ a row $i(a)$ and competitor $c(a)$ with $B_{i(a)}(c(a))-B_{i(a)}(a)>\epsilon$. Its rows can repeat. Require

$$\bigcap_{a\in A}\{x\in H:b_{i(a)}(x)\le t_{i(a)}\}=\varnothing$$

for every forbidden transversal. Then the minimum feasible dimension equals the minimum calibration dimension. For the full simplex take $i=p$, $B_i(a)=R_a p$. This is an exact characterization with an infinite family of sites in general. It follows by applying the companion [marked-site theorem](../06-convex-surrogate-complexity/ConvexReports/Marking.lean) and negating the existence of a common legal decision at one point. Each outcome uses its own vertical fiber. Taking the closure of the hull or forcing one common mixing vector across outcomes would change the test. At dimension zero it reduces to a single action with regret at most $\epsilon$ on every point mass. Enlarging the budget cannot increase dimension.

**Inradius** (`Inball.sandwich`, [Inball](Approx/Inball.lean), [Projection](Approx/Projection.lean)). Fix $o\in A$, let $Tp=(R_a p-R_o p)_a$, $V=\operatorname{im}T$, $r=\dim V$ and $K=T\Delta_Y$. Use spread $\omega(v)=\max_a v_a-\min_a v_a$, a norm on $V$. Write $B_t=\{v\in V:\omega(v)\le t\}$. Then

$$B_{2\epsilon}\subseteq\operatorname{int}_V K\quad\Longrightarrow\quad D_\epsilon=r\quad\Longrightarrow\quad B_\epsilon\subseteq\operatorname{int}_V K.$$

Here $r$ is always an upper bound by least squares on linear contrasts. For positive inradius the two polyhedral tests locate the first drop from $r$ within a factor of two.

* For the lower bound take a unit direction $x\in V$. Choose a law making every score difference with $x_b-x_a\ge\omega(x)/2$ strictly greater than $\epsilon$ in favor of $b$. A slightly longer ray than the point of spread $2\epsilon$ supplies such a law. Finiteness and strictness give local witnesses, and the constraints are convex in the law. A partition of unity gives a continuous choice. Any action fails on one of $x,-x$, by comparison with a highest or lowest coordinate. The antipodal obstruction gives $d\ge r$.
* If the smaller inclusion fails, separation gives $v\in B_\epsilon$ and $f\ne0$ on $V$ such that $f(Tp)\le f(v)$ for every law. Shift each outcome column to $Te_y-v$. Project distributions on **actions** to their expectations on $\ker f$; this takes $r-1$ reals. Among mixtures with the same projection maximize a common height: for $f(z)=1$ use minus the expectation of $z$. Every shifted column is nondecreasing with that height. The lifted rewards are therefore concave by mixing. Decode a largest component of the selected mixture. It has weight at least $1/|A|$; if it is suboptimal for the shifted reward, the smallest positive shifted gap divided by $|A|$ lower-bounds excess risk. Shifted winners have original regret at most $\epsilon$. This construction works with a weak supporting inequality at the endpoint (`Roof.certify`).

A practical certificate (`cut_ratio`) is a signed direction $v$ and linear price $g$ vanishing on $\ker T$, with $g(e_y)\le1$, $g(v)>0$ and $\omega(Tv)\le\epsilon g(v)$. Apply the projection to $Tv/g(v)$. **Negative prices can have arbitrarily large magnitude.** For a proxy reward matrix $W$, the easier construction `proxy` costs its contrast rank if $R_{ay}-W_{ay}$ lies in an interval of length $\epsilon$ per column. `sketch` uses a bilinear approximation with absolute errors $\epsilon/2$.

**Two lower-bound tools.** At a positive tie $p$ the companion [support argument](../06-convex-surrogate-complexity/PROOF_NOTE.md) gives a linear map $H$ into the report dual with $Hp=0$. Any two laws in the kernel have a common legal action, even if the surrogate infimum is approached at infinity. Testing $p+x/s,p-x/t$ against that action gives

$$Hx=0,\quad \sum_y x_y=0,\quad -sp\le x\le tp,\quad s,t>0\quad\Longrightarrow\quad \omega(Tx)\le(s+t)\epsilon.$$

`width_at` and `section_width` also let us work on an embedded face with positive weights $b$. In the latter, $|x_i|\le u b_i$ gives spread at most $2u\|b\|_1\epsilon$ after subtracting a multiple of the center; requiring zero total would waste a coordinate.

For continuous laws indexed by the unit sphere in an $r$-dimensional space, disjoint sets of legal actions at antipodes imply $d\ge r$ (`Targets.Sphere.simplex`, [companion proof](../04-convex-surrogate-targets/PROOF_NOTE.md)). This argument selects continuous *pairs* of reports whose total risk beats every common report. It never selects continuous minimizers. We extend the disjoint-face version by one continuous real constraint: it suffices for disjoint-support laws to conflict whenever $b(p)=b(q)$, at a cost of one dimension (`constrained`). Off that equality locus every pair is allowed. On it the strict paired test gives local witnesses. Include $b$ in the Borsuk–Ulam map together with the report difference. The resulting coincidence forces equality of $b$ and makes the average of a pair and the reversed opposite pair a common report, a contradiction.

## 2. Reciprocal rank: two growth transitions

Write $N(n,k)=\sum_{j=0}^k\binom nj$, $F(k)=k^2(k+1)$. The following finite bounds hold simultaneously; the asymptotic statements below spell out the parameter choices.

* `truncated`: $D_\epsilon\le N(n,k)\le(n+1)^k$ if $1/(k+1)\le\epsilon$.
* `discrete`, `upper_rate`: for $m\ge1$, $n\le4^r m$, $4^{-m}\le\epsilon$, put $q=(2+16\cdot 2^r)m$. Then $D_\epsilon\le N(n,q)\le 2^{(r+2)q}$.
* [`prefix_sketch`](Approx/PrefixSketch.lean): for $0<\epsilon\le1$, choose integers $1\le L\le n$, $m\ge1$, $b,w\ge0$ with
  $$n\le2^bL,\qquad Lm\le w^2,\qquad 512\cdot4^{-m}\le\epsilon L,\qquad \frac1{L+1}-\frac1{n+1}\le\frac\epsilon8.$$
  Then
  $$D_\epsilon\le\left\lceil\frac{32768(n^2+2)}{\epsilon^2}\,2^{144(b+8)w}\right\rceil.$$
* `lower`: if $32\cdot3^k F(k)\epsilon\le1$, then for $M=\binom nk$,
  $$M^4\le8M\left[128\cdot7^k(D_\epsilon+k+1)\right]^4.$$
* `lower_rate`: if $(2^s+1)k\le n$ and $\epsilon\le 2^{-5(k+1)}$, then
  $$2^{3sk}\le 2^{31+12k}(D_\epsilon+k+1)^4.$$

**Consequences.** Fixed $\epsilon>0$ gives polynomial growth by truncating. For $\epsilon_n\to0$, choose any fixed $k$ and then the largest feasible $s$; the lower bound is $\Omega_k(n^{3k/4})-k-1$ eventually, hence growth exceeds every polynomial. For $\epsilon=n^{-c}$, $c>0$ fixed, choose $k=\lfloor(c/5)\log_2 n\rfloor-1$ and $s=\lfloor\log_2(n/k-1)\rfloor$ for large $n$. This gives

$$2^{\Omega_c(\log^2 n)}\le D_{n^{-c}}\le
\begin{cases}
2^{O_c(n^{c/2}\log n)}&0<c<1,\\
2^{O(\sqrt n)}&c=1,\\
2^{O_c(\sqrt{n\log n})}&c>1.
\end{cases}$$

More generally, choose $L=\min(n,\lceil 8/\epsilon\rceil)$, $b=\lceil\log_2(n/L)\rceil$, $m=\max(1,\lceil\log_4(512/(\epsilon L))\rceil)$ and $w=\lceil\sqrt{Lm}\rceil$. These choices give

$$\log_2(1+D_\epsilon)\le
\begin{cases}
O\big(\sqrt{n(1+\log(1/(n\epsilon)))}\big)&0<\epsilon\le1/n,\\
O\big((1+\log(n\epsilon))/\sqrt\epsilon\big)&1/n\le\epsilon\le1.
\end{cases}$$

In the first range $L=n$, $b=0$; the logarithm of the prefactor is $O(\log(2n)+m)$, absorbed for $m\le n$. For $m>n$ use the exact dimension bound $2^n$ instead. In the second range $1/\epsilon\le L\le9/\epsilon$, $m\le5$ and $\log n=\log(n\epsilon)+\log(1/\epsilon)$. In particular, subexponential precision cost $\log(1/\epsilon)=o(n)$ gives subexponential dimension. Conversely $\epsilon\le2^{-cn}$ allows $s=5$ and $k=\lfloor\min(c/10,1/33)n\rfloor$ for large $n$, giving $2^{\Omega_c(n)}$ coordinates. The exponents in the inverse-polynomial window differ.

### Why the upper bound works

Let $S_j$ be the length-$j$ prefix set. Up to an outcome constant the reward is

$$-\sum_{j=1}^n \frac{\mathbf1\{S_j\cap y=\varnothing\}}{j(j+1)}.$$

The tail after $k$ costs at most $1/(k+1)$ in one direction. A polynomial of degree $q$ in the relevance bits lies in the span of the $N(n,q)$ containment indicators of order at most $q$ ([Features](Approx/Features.lean)); multiply indicators by taking unions. Use one shared set of moments across all rankings.

For smaller errors let $t=|S_j\cap y|$. Multiply $P_m(t)=\prod_{i=1}^m(1-t/i)$ by the $m$th power of a window $W$. At zero both are one. At positive integers $|P_m(t)|=\binom{t-1}m$. The window multiplies normalized Chebyshev filters of degrees $2^r,2^{r-1},\ldots,2$, each to the fourth power, on scales $m,4m,\ldots,4^{r-1}m$. The scale-$a$, degree-$b$ filter is $T_b(1+2(a-t)/n)/T_b(1+2a/n)$. `window_bound` gives $t|W(t)|\le m/6$ for $m<t\le n$, so $|P_m(t) W(t)^m|\le2^{-m}$ there; the first $m$ positive values vanish. Negating the square gives a one-sided approximation with error $4^{-m}$. The prefix coefficients telescope, charging that error once (`estimate`). The approximation of OR is classical; [Discrete](Approx/Discrete.lean) proves the explicit finite inequality used here.

### A sharper upper bound by adapting to the prefix length

The degree proof counts every possible monomial. Instead we factor the **whole reward matrix**, then project its two sets of vectors together. Say a matrix has cost $B$ if its entries are inner products with squared norm at most $B$ on each side. Direct sums add costs, tensor products multiply them, and restriction of rows preserves cost. This is the usual $\gamma_2$ certificate ([Factor](Approx/Factor.lean)).

1. **Local filter.** For a prefix length $j\le L$, choose $p$ with $8^p j\le L<8^{p+1}j$. Set $q=\min(j,m+3p)$ and let $r$ be least with $j\le4^r q$. In the preceding polynomial replace the range $n$ by $j$ and the zero count $m$ by $q$. If $q=j$ the miss is exact. Otherwise the error is at most $4^{-m}64^{-p}$. After weighting by $1/[j(j+1)]$, this is at most $64\cdot 4^{-m}/L^2\le\epsilon/(8L)$. Summing the first $L$ errors and discarding the tail costs at most $\epsilon/4$ ([LocalFilter](Approx/LocalFilter.lean), `Local.fit` in [PrefixSketch](Approx/PrefixSketch.lean)).
2. **Local cost.** Put $C=2^b8^{p+1}$, so $n\le Cj$. The count matrix $|S\cap y|$ has cost $n$ via incidence vectors. Hence the root product costs at most $\prod_{i=1}^q(1+n/i)=\binom{n+q}q\le(24C)^{2^r q}$. The last inequality uses $n+q\le(C4^r+1)q$ and $3(C4^r+1)\le (24C)^{2^r}$. At any scale $a\le j$ the shifted argument has cost at most $1+2a/j+2n/j\le 24C/3$. The wave recursion $T_{2d}=2T_d^2-1$ keeps this below $(24C)^d/3$ at degree $d$; the normalizer is at least one. Four copies at each scale cost at most $(24C)^{8\cdot 2^r}$. Taking the $q$th power, multiplying by the root product and squaring gives $(24C)^{18\cdot2^r q}$ ([MissFactor](Approx/MissFactor.lean)).
3. **One common budget.** Minimality gives $4^r q\le4j$ and $q\le3m2^p$, so $(2^p 2^r q)^2\le12\cdot8^p jm\le12Lm$. Meanwhile $\log_2(24C)\le b+8+3p\le(b+8)2^p$. The cost of every local matrix is therefore at most $B=2^{72(b+8)w}$ ([ScaleBound](Approx/ScaleBound.lean)). Select each order's prefix row and take the weighted sum. The weights add to less than one, preserving that same bound.
4. **Project once.** The two vector families together have size $n!+2^n\le2^{n^2+1}$. `Factor.project` scales the vectors, applies `JL.gram` to their union and rescales, spending another $\epsilon/4$ in uniform error at the displayed dimension. The expected proxy score of each order is within $\epsilon/2$ of the target at every law. [Sketch](Approx/Sketch.lean) turns the resulting bilinear scores into a calibrated report.

### Why arbitrary convex reports still pay for a Walsh layer

At the uniform relevance law add $k+1$ coordinates to $H$: one reference miss moment for each size $0,\ldots,k$. The size-zero moment is total mass. On the joint kernel the spread is at most $2\cdot2^n\epsilon\|x\|_\infty$. An adjacent transposition isolates one prefix; at most $j$ exchanges connect size-$j$ sets. Undoing the drop $1/[j(j+1)]$ bounds every miss moment through order $k$ by $F(k)$ times the spread (`emptyMass_span`, `taps_bound`). Each sign bit is twice its miss indicator minus one. Products therefore bound each order-$k$ parity by $3^k F(k)$ times the spread (`blend`).

At the stated tolerance all these tests have dual norm at most $2^n/16$ on one kernel. Extend the restriction of each test without increasing its norm and subtract the extension. The remainders vanish on the kernel, hence give a single matrix of rank at most $D_\epsilon+k+1$ approximating each parity in **mean absolute error** at most $1/16$ (`approx_space`). The approximants may have unbounded entries, so an orthogonality argument in mean square alone would fail.

`rigidity` in [Rigidity](Approx/Rigidity.lean) handles any sign vector $X$ on a finite uniform space such that $\mathbb E\langle c,X\rangle^{2r}\le (L\|c\|_2^2)^r$. For $M$ coordinates and approximants in a subspace $W$ of dimension at most $d>0$, mean absolute error $\le1/16$ per coordinate implies $M^r\le8M(128Ld)^r$. Here are the proof details that protect against large outliers:

1. Take $t=32d/M$. Halve overweight diagonal entries of $D$ starting at one, until $D_i^2 (Dw)_i^2\le t\|Dw\|_2^2$ for all $w\in W$. A halving preserves leverage at least $t/4$ at the changed coordinate until its next halving. Trace bounds the lost mass. For the orthogonal projector $P$ onto $DW$, $C=DP$ has row energies at most $t$, $\sum_iD_i\ge7M/8$ and $(D-C)X$ annihilates $W$ (`rescale`, `correct`).
2. Where $\|CX\|_\infty\le1/2$, pair $(D-C)X$ with the error, rather than with the approximant. This gives $\sum_iD_i\le M/2+2\|X-w\|_1$. Else charge $M4^r\sum_i(CX)_i^{2r}$. Average and use the moment bound on each row of $C$.
3. For the whole order-$k$ layer, an eighth-moment cube induction gives $r=4,L=7^k$ (`Cube.moment`). This proves `lower`; elementary binomial estimates give `lower_rate`.

## 3. The first MRR coordinate disappears at $\Theta(3^{-n}n^{-5/2})$

For $n\ge3$ put $r_n=2^n-n-1$ and $e_n=\inf\{\epsilon\ge0:D_\epsilon<r_n\}$. The finite assertions in [ChainPeak](Approx/ChainPeak.lean) and [ChainCut](Approx/ChainCut.lean) are

$$\begin{aligned}
12n^2(n+1)3^n\epsilon<\sqrt{n+1}&\implies D_\epsilon=r_n &&\text{(`Path.persists`)};\\
4500\sqrt{n+1}\le\epsilon n^3 3^n&\implies D_\epsilon<r_n &&\text{(`Path.drops`)}.
\end{aligned}$$

Taking the infimum gives the asserted order. The proofs give better finite tests `Path.rigid` and `Path.cut` without the estimates on binomial coefficients. The following two constructions explain both the base 3 and the half power.

### Persistence: telescope first, then invert

Let $Z_v(t)=\sum_{y\subseteq t}v_y$ and $f(s)=-Z_v(s^c)/[|s|(|s|+1)]$ at nonempty $s$. Suppose the spread of complete chain sums of $f$ is $D$. Add the reference miss tests at all $n+1$ levels, including total mass, to $H$. In their kernel $f$ vanishes along the reference chain and we set $f(\varnothing)=0$.

1. For each $s$ let $W(s)$ be the spread of sums on chains ending at $s$. A common completion gives $W(s)\le D$. Appending $i,j$ in opposite orders to chains realizing both ends gives
   $$|f(s+i)-f(s+j)|\le W(s+i+j)-W(s).$$
   To match another permutation, successively pull its next element to the front of the unmatched tail. The cost is the sum of absolute changes at the affected levels. By the displayed inequality one pull costs at most $2D$ plus the change in the sum of $W$ over the unmatched chain, removing the next matched site. These potential terms telescope (`Path.move`, `Path.total`). Comparing to the reference yields $\sum_{s\text{ on chain}}|f(s)|\le 2nD$ on **each** chain. Bounding levels independently loses the square-root improvement below.
2. Inside $y$, average complete chains of subsets and take complements. Each $t\subseteq y$ occurs with frequency $1/\binom{|y|}{|t|}$. The proof uses induction by deleting one element (`Path.chain`, `Path.cube`). Thus $\sum_{t\subseteq y}|f(t^c)|\le 2nD p_{|y|}$ with $p_j=\binom j{\lfloor j/2\rfloor}$. Inverting $Z_v$, using $Z_v([n])=0$, gives $|v_y|\le 2F(n)D p_{|y|}$ (`Path.row_bound`).
3. Choose the positive tie $p(y)=p_{|y|}/Z$ where $Z=\sum_j\binom njp_j$. For $M=\max_y|v_y|/p_{|y|}$ the kernel bound gives $D\le 2MZ\epsilon$. Hence $4F(n)Z\epsilon<1$ forces injectivity after adding $n+1$ tests. The exact rank upper bound gives equality. `Path.scale` proves $\sqrt{n+1}Z\le3\cdot3^n$ by the central binomial recurrence and the binomial theorem.

### Deletion: consecutive layers, one-sided prices

Fix $m\ge1$ with $3m\le n$. Choose $A\subseteq U$ of sizes $m,3m$. Prescribe the transform of a signed direction by

$$Z_v(t)=-(n-j)(n-j+1)|t\cap A|\left(\mathbf1_{j=m}-\mathbf1_{j=m+1}\right),\qquad j=|t|.$$

Along any permutation the two counts cancel except for the membership of one item. Every score is in $[-1,0]$ (`Path.pulse_at`). In the inverse transform the two terms **add**. Up to a sign depending on $|y|=j$,

$$v_y=|y\cap A|\left[(n-m)(n-m+1)\binom{j-1}{m-1}+(n-m-1)(n-m)\binom{j-1}m\right]$$

for $j\ge m$; smaller entries vanish. For $m\le j\le 3m$ the bracket is at least $2m^2\binom jm$. At size $j$ two sets can differ in intersection size by at least $(3m-j)/2$. Thus there are $s_j,t_j$ of size $j$ with $v_{s_j}-v_{t_j}\ge m^2\binom jm(3m-j)$, also valid at $j<m$ (`Path.separated`).

For $z=s$ or $t$ use $g_z(x)=\sum_{y\subseteq U}(x_y-x_{z_{|y|}})$. Each coefficient is at most one and every complete tie is constant by size, hence costs zero. One of $g_t(v),g_s(-v)$ is at least

$$\tfrac12 m^2\sum_{j=0}^{3m}\binom{3m}j\binom jm(3m-j)=\tfrac12 m^3\binom{3m}m 2^{2m}.$$

Apply `cut_ratio` with the matching sign. This choice charges the **range** in each layer, even when its extrema are rare. The estimate `Path.level_scale` uses the exact recurrence for $\binom{3m}m2^{2m}$ at $m=\lfloor n/3\rfloor$.

## 4. Mean average precision

### Fixed error: linear instead of quadratic

[APUpper](Approx/APUpper.lean) (`map_growth`, `map_sketch`) and [APLow](Approx/APLow.lean) (`map_linear`) give, for $0<\epsilon<1/8$, $L\ge1$ integral with $4\le\epsilon 2^L$,

$$n(1-8\epsilon)-1\le D_\epsilon\le 22528(3L2^L)^2 n.$$

In particular choosing the least such $L$ gives $O(n\epsilon^{-2}\log^2(1/\epsilon))$. The upper theorem works at all positive budgets, and can be intersected with the exact rank bound. Its large numerical constant comes from explicit finite concentration and the band sum.

**Upper construction.** Put $\phi(s)=(1_s,1_s\otimes1_s)/|s|$ for nonempty sets and $\phi(\varnothing)=0$. Its squared norm is at most 2. For $r=|y|>0$ the $j$th summand of the chain score is

$$\frac{h_j(h_j+1)}{2j(j+1)r}=\frac{\langle\phi(S_j),\phi(y)\rangle}{2(j+1)},\qquad h_j=|S_j\cap y|.$$

It is at most both $1/(2r)$ and $r/[j(j+1)]$. A global inner-product approximation at each prefix would incur a harmonic cost in $n$. Instead, put $Q=2^L$, choose a band with $M=\lfloor n/Q^i\rfloor$, $\lfloor M/Q\rfloor<r\le M$, and keep $u<j\le v$ with $u=\lfloor M/Q^2\rfloor$, $v=MQ$. We have $uQ\le r$, $rQ\le v$ and $v<(u+1)Q^3$. Truncation costs at most $1/(2Q)$ at the beginning and $1/Q$ at the end. In between use inner-product tolerance $1/(3LQ)$; the harmonic sum of retained weights costs another $1/(2Q)$ in error. `AP.charge_error` proves the three estimates by a common telescoping potential.

Sketch **sets** of size at most $v$, rather than permutations. For $t=\max(0,i-1)$ there are at most $2^{b_t}$ such sets, $b_t=(t+2)\lfloor n/2^t\rfloor+2$ by weighted binomial counting. `JL.gram` proves existence of sign projections with dimension $1024(2b_t+2)(3LQ)^2$ by finite exponential moments, a potential argument and polarization. Stack the band-specific sums on the order side. On the outcome side activate just its assigned band. The error is at most $2/Q\le\epsilon/2$, including zero error on the empty set, and $\sum_{i=0}^{n-1}(2b_{\max(0,i-1)}+2)\le22n$. The bilinear certificate finishes. This proves existence, with unrestricted maximization over orders.

**Lower construction shared with top-$k$.** Assign distinct real codes $c_i$ to the items. On $m$ items take the subspace annihilating evaluations of polynomials of degree $\le2k-2$; its dimension is at least $m-2k+1$. Every nonzero vector has at least $k$ strictly positive and $k$ strictly negative coordinates: otherwise the product of $(t-c_i)^2$ over one sign class annihilates it and pairs strictly with the other (`Signs.many`). On its sphere clip the positive coordinates at the $k$th largest value, a positive continuous function. Divide by that cap and use the results as inclusion probabilities under a product law. Every supported set contains a fixed core of $k$ items and is disjoint from every supported set at the antipode.

For a proposed common ranking promote each side's core to the front. On each side some supported set realizes a promotion gain at most $\epsilon$. For those two sets every prefix improves weakly. At $j\le k$ the two original hit counts total at most $j$, whereas both promoted counts equal $j$. Since $h(h+1)\le h(j+1)$ for $h\le j$, the two improvements total at least $1/(2n)$ per prefix. Thus $k\le4n\epsilon$ (`AP.price`). Choosing $m=n$, $k=\lfloor4n\epsilon\rfloor+1$ gives the lower bound.

### First drop from the exact rank

For $n\ge2$, [`map_persists`](Approx/MAP.lean) gives the exact $n+\binom n2-2$ whenever $64(n^2+\binom n2)\epsilon<1$. Restrict to outcomes of sizes one and two with budgets $n$ and 1 per outcome, respectively. Adjoin one singleton and one pair moment to the kernel map. Their vanishing and the first two prefix swap tests bound every pair moment by $16D$ where $D$ is score spread. Undoing the incidence map recovers each coordinate to within $32D$ times its budget. The section bound forces injectivity.

For $2m+1\le n$, $m\ge1$, [`map_drops`](Approx/MAPDrop.lean) gives a strict drop if

$$2(1+\log n)\le \epsilon n\sqrt{2m}.$$

Write $M_{ij}(v)=\sum_{y\supseteq\{i,j\}}v_y/|y|$, including singleton moments on the diagonal. At each point mass this matrix is positive semidefinite, with trace at most one. On a complete tie the diagonal entries are equal and the off-diagonal entries are equal. Take a center $a$ and a vector $z$ with $m$ positive and $m$ negative unit leaves and other entries zero. Realize a signed measure with moments $M=-e_a z^T-z e_a^T$ by inversion. Each prefix contributes in magnitude at most $1/(j+1)$, so each chain score has absolute value at most $1+\log n$. Put $w=\sqrt{2m}e_a+z$, and fix any pair $i,j$ away from $a$. The functional

$$g=\operatorname{tr}M-\frac{n}{4m}(w^TMw+2m M_{ij})$$

vanishes on ties, prices every outcome at most one and takes value $n\sqrt{2m}$ on the star. Apply `cut_ratio`. For $n\ge3$, taking $m=\lfloor(n-1)/2\rfloor$ gives a strict drop at $O((1+\log n)/n^{3/2})$. The converse matches this order. For $n\ge3$, [APRadius](Approx/APRadius.lean), `map_radius`, gives the full $n+\binom n2-2$ whenever

$$3\cdot10^{12} n\sqrt n\,\epsilon < 1+\log n.$$

The constants here and in the next estimate come from keeping one uniform bound through every inequality. For moderate $n$ the elementary $n^{-2}$ test above is stronger.

**Ordering spread controls the operator norm.** Put $H_k=1+\log k$. Set $U=M+\operatorname{diag} M$. By `Arrange.twice` the order-dependent part of twice the reward is $\sum_{ij}U_{ij}/\max(\pi_i,\pi_j)$, with $\pi_i$ the one-based seat of $i$. Suppose this last sum has spread at most $D$ and $|U_{ii}-U_{jj}|\le2D$. Center the off-diagonal entries at their mean and zero the diagonal, obtaining $V$. We prove (`Arrange.spectral`)

$$\|V\|_{\rm op}\le 1{,}440{,}000{,}000\,D\sqrt n/H_n.$$

1. Put three disjoint blocks $A,B,C$ of sizes $k,l,k$ first, $1\le k\le l$, and swap the two ends. Average over the middle ordering and a shared shuffle of the ends. Write $R(A,B)=\sum_{i\in A,j\in B}V_{ij}$. The cross contribution is $2(R(A,B)-R(C,B))\mu$, where $\mu$ is the average reciprocal of seats $k+1,\ldots,k+l$ minus that of seats $k+l+1,\ldots,2k+l$. Pairs between the ends cancel after the shuffle. For the internal terms, compare to the same experiment with empty middle. Each off-diagonal coefficient on an end has the same average. Its ratio to the empty-middle coefficient lies in $[0,2]$ by the pointwise bound on $1/j-1/(j+k+l)$ relative to $1/j-1/(j+k)$ for $j\le k$. The diagonal differences contribute at most $2D(H_k+2H_k)$. Thus $|R(A,B)-R(C,B)|\mu\le5DH_k$ (`bridge`). Summing reciprocals and pairing middle seats in reverse order gives $H_l\le37H_k l\mu$ (`harmonic_gain`).
2. The contrast is therefore at most $185D H_k^2 l/H_l$. Since $H_k^2\le64k^{1/4}$ and $l^{1/4} H_n\le4n^{1/4}H_l$, it is at most $P k^{1/4}l^{3/4}$ with $P=50000D n^{1/4}/H_n$. Cancel common rows to compare overlapping replacements. Two disjoint-sided $l$-by-$l$ rectangles, $3l\le n$, can be compared in three steps using a spare block disjoint from the two column sets. Averaging the second over relabelings centers the first, at cost $3Pl$. Compare a shorter side to a random $k$-subset of that square. Thin each large side to $\min(k,\lfloor n/3\rfloor)$ or $\min(l,\lfloor n/3\rfloor)$, losing a factor at most five on each. Finally keep both crossing directions of a random bipartition and double: every off-diagonal entry is recovered in expectation. Thus for **all** rectangles of sizes $k,l$,

   $$|R(A,B)|\le400P(k^{1/4}l^{3/4}+l^{1/4}k^{3/4}).$$

3. For nonnegative weights peel off the minimum, assigning the last increment of each power to its index. This is summation by parts. The squared increments of $k^{1/4}$ sum to at most $2$ (telescope $2-k^{-1/2}$, starting at zero), those of $k^{3/4}$ to at most $4\sqrt n$. Cauchy–Schwarz, splitting each weight vector into positive and negative parts, and applying the estimate on both axes gives $72\cdot400 P n^{1/4}$ for the operator norm (`cut_to_bound`). The unequal powers avoid a logarithmic loss from summing scales.

**From orderings to supporting prices.** Failure of the inner-ball test in §1 gives a signed $v$ of reward spread at most $2\epsilon$ and a linear price $g$ vanishing on ties with $g(e_y)\le1$ and $g(v)=1$ (`Inball.polar`). The uniform tie makes the normalization positive. Since $\ker M$ consists of ties, factor $g=F\circ M$ and extend $F$ linearly to all matrices. We have $F(I)=F(\mathbf1\mathbf1^T)=0$ and $F(1_s1_s^T)\le|s|$ by testing singletons and scaled point masses (`Tariff.charges`). Let $G$ discard the diagonal before applying $F$. For $x\in\{-2,2\}^n$, the two level sets give $G(xx^T)\le8n$. This extends to $[-2,2]^n$ by affinity in each coordinate (`Valid.cube`).

`Ball.dual` gives $|G(V)|\le64 K r$ for every $V=V^T$ of operator norm at most $r>0$ whenever $G(I)=0$ and $G(xx^T)\le K$ throughout that cube. For $r=1$, perturb a uniform sign vector $s$ by adding $\sin(Vs/64)$ coordinatewise. A finite cube variance bound on the Taylor remainder shows the second moment differs from $I+V/32$ in operator norm by at most $1/64$; maximize over the compact operator ball and absorb the remainder.

Here $D=4\epsilon$ works by the first-seat swap and the doubled ordering formula. Subtract the minimum diagonal from $M$; all diagonal offsets lie in $[0,D]$ and each singleton price is at most one. With $K=8n$ this gives $g(v)\le512n\|V\|_{\rm op}+nD$. The claimed condition forces $g(v)<1$ using $H_n\le2\sqrt n$, contradicting normalization.

## 5. Classification and top-$k$

Here the outcome is **one** label among $n$. A slate of $k$ labels pays its covered mass, with no division by $k$. Mode is the one-label decision.

### Exact mode staircase

`mode_full`, `mode_curve` in [Reject](Approx/Reject.lean) and [Small](Approx/Small.lean) give the following. At $\epsilon=0$ the answer is $n-1$. At $\epsilon>0$ put $m=\lceil1/\epsilon\rceil-1$, so $m\epsilon<1\le(m+1)\epsilon$. For $n\ge3$,

$$D_\epsilon=\begin{cases}n-1 &(n-1)\epsilon<1,\\
\min(n-2,\max(0,2m-1)) &(n-1)\epsilon\ge1.\end{cases}$$

For one label the answer is zero. For two it is one for $\epsilon<1$ and zero otherwise (`zero_iff`, `mode_full`). In particular at $\epsilon=1/2$ one coordinate works for arbitrarily many labels. Equality matters here.

**Lower.** Disjoint supports have size at most $n-1$ each; below the first breakpoint both maxima exceed $\epsilon$ and a legal label must have positive mass. Farther down, restrict to $\min(n,2m+1)$ labels. At least one of two disjoint supports has size at most $m$, forcing maximum mass greater than $\epsilon$. Use `constrained` with the maximum mass to force **both** maxima above $\epsilon$, losing one dimension. Thus $D_\epsilon+1\ge\min(n-1,2m)$.

**Upper at the first breakpoint.** Single out one label $z$. On the zero-sum subspace of the other $n-1$ coordinates use $t=-\min_i u_i$, $h=1-(n-1)t$. Put $w_z=h$, $w_i=u_i+t$ and decode a largest $w$. Charge $2\max(0,-h)$ minus $h$ for outcome $z$, or the same penalty minus $u_i+1/(n-1)$ for ordinary outcome $i$. This convex tent implements the scores $p_z+(1-p_z)/(n-1)$ and $p_i$. The weights sum to one; even when $h<0$ the penalty pays for the negative contribution. The excess dominates the decoded score gap divided by $n$ (`Tent.transfer`).

**Upper farther down.** For $m\ge1$ encode labels with real numbers $e_i$ spaced 32 apart. Use $m$ probes $(x_j,h_j)$ with $\sum h_j=2m$, $q_j=j/(m+1)$ for $1\le j\le m$. The loss at $i$ is the sum of

$$\max(|x_j-e_i|,h_j)+(1-2q_j)(x_j-e_i)+(h_j-1)^2/2.$$

Rank labels by $s_i=\max_j[-\max(h_j,|x_j-e_i|)]$. This uses $2m-1$ coordinates. At an optimum, moving height between two probes bounds the range of heights by one, hence all belong to $[1,3]$. Let $a_i$ be the mass strictly to the left of $i$ in code order. If $p_i>1/(m+1)$, some grid fraction cuts the atom with depth $g=2\min(q_j-a_i,a_i+p_i-q_j)\ge p_i-1/(m+1)$. At positive depth the optimal horizontal coordinate lies within height of the code and the optimal horizontal risk as a function of height has the line-plus-quadratic formula in [Edge](Approx/Edge.lean). Comparing two probes by transferring an infinitesimal amount of height forces $p_b\ge g$ for any label $b$ whose reading beats that cut (`Relative.compare`). Consequently

$$s_b\ge s_i\implies p_b\ge p_i-1/(m+1).$$

The risk has bounded sublevel sets and readings are continuous; a wrong label cannot approach the minimum. The grid and height methods build on the companion rejection constructions. The sum constraint removes one coordinate while preserving all relative comparisons.

### Top-$k$: exact first breakpoint and bounds beyond it

For $1\le k<n$, [Tilt](Approx/Tilt.lean) (`Tilt.first`) gives

$$D_\epsilon=n-1\quad\Longleftrightarrow\quad (n-1)\epsilon<1.$$

For the upper at equality, tilt the incidence reward of any slate containing $z$ upward by $1/(n-1)$ on each ordinary label. Its ordinary entries now sum to $k$ for every slate. Report their expectations under a mixture of slates, dropping the last ordinary entry. Among mixtures giving that report maximize inclusion of $z$. This is the same common-height construction as in §1, in $n-2$ coordinates. Its shifted winners are legal.

For the lower use the sphere in the zero-total subspace. Write $p^+,p^-$ for the normalized positive and negative parts, $b=n^2(p^+-p^-)$. Give labels distinct integer prices $c_i=0,\ldots,n-1$. Let $t$ be the maximum of zero and the $(k+1)$st smallest $c_i+1-|b_i|$. Form two laws by normalizing the vectors

$$f_i^\pm=\min(1,\max(0,t-c_i\pm b_i)).$$

These laws vary continuously and interchange at antipodes. Each side has a coordinate equal to one and zero on the other, since $\max b_i\ge n$, $\min b_i\le-n$, $0\le t\le n$. Both normalizers are at most $n-1$. At least $k+1$ indices saturate on some side. A common slate misses one of them. On that side every included index must then be positive, or swapping gains at least $1/(n-1)$. It thus misses the opposite extreme, and every included index must be positive on both sides. But then each has $c_i<t$. In particular $t>0$, and except for the most expensive included index all have $c_i+1-|b_i|<t$. Together with the two excluded extremes this puts $k+1$ entries strictly below their $(k+1)$st order statistic (`Sweep.no_double`). Apply the sphere obstruction.

Two further finite inequalities are `Slate.lower` and `Slate.upper`:

* For $m\le n$ and $m\epsilon<k$, $D_\epsilon\ge m-2k+1$. On an $m$-label face normalize the clipped positive coordinates from §4 by their **sum**, giving at least $k$ equal maxima. A slate of regret $\le\epsilon$ misses at most $|\operatorname{supp}p|\epsilon$ of its $k$ slots outside the support. The two disjoint supports cannot both meet that bound.
* For $m\ge1$ and $\min(k,n-k)\le(m+1)\epsilon$, $D_\epsilon\le2m-1$. Use the relative-height estimates and take the $k$ largest. Any competing slate exchanges at most $\min(k,n-k)$ elements.

These give $\Theta(\min(n,k/\epsilon))$ uniformly for $0<\epsilon\le1/4$ and $n\ge4k$, with $m=\min(n,\lceil k/\epsilon\rceil-1)$. When $k$ is close to $n$, use the bound in terms of $n-k$ above. The trivial slates $k=0,n$ cost zero (`Tilt.trivial_size`).

### Abstention

Let rejection pay $\tau$ (cost $1-\tau$), a class pay its probability. Put $\theta=\tau+\epsilon$ and let $C$ be $n-1$ when $\epsilon<\tau$, the exact mode dimension at $\epsilon$ otherwise. For $\tau\ge0$ on **every open shifted step**,

$$m\theta<1<(m+1)\theta\quad\Longrightarrow\quad D_\epsilon=\min(C,2m)\qquad\text{(`reject_open`).}$$

The upper bound combines the companion exact construction at rejection reward $\theta$ with the mode construction when $\tau\le\epsilon$. For $\epsilon<\tau$ any legal class has positive mass. Two disjoint supports on at most $2m+1$ labels cannot both reject, since one side has at most $m$ labels and must have an atom above $\theta$. The disjoint-faces test gives $\min(n-1,2m)$ (`rejection_lower`).

For $0\le\tau\le\epsilon$ that support argument can fail: at a law with peak at most $\epsilon$ all classes are legal. Here are the three cases of the lower bound (`Pin.joint`):

* Mapping rejection to a fixed label gives a mode surrogate at error $\theta$, hence $D_\epsilon\ge\min(n-1,2m)-1$ by `mode_lower`. This suffices on $n\ge2m+2$ when $(m+1)\epsilon\ge1$ by the $2m-1$ mode upper bound. The case $m=0$ costs zero.
* For $n\le2m+1$ the same argument gives $n-2$, which suffices if $(n-1)\epsilon\ge1$. Otherwise the peak exceeds $\epsilon$ on each proper face, restoring the support argument and giving $n-1$.
* For $n\ge2m+2$ and $(m+1)\epsilon<1$, use a face of size $2m+2$, mark a label $z$ there, and require that the disjoint laws agree on the continuous scalar

  $$[1-(m+1)\max_i p_i]_+ + \tfrac12(1-(m+1)\epsilon)p_z.$$

  If one peak is at most $\epsilon$, that support has more than $m+1$ labels. The opposite support has at most $m+1$, so its first term vanishes and its entire scalar is smaller than the first side's first term. Thus a common legal class is excluded. If both laws can reject, their supports are complementary $(m+1)$-sets. Both first terms vanish, and exactly one law has positive mass at $z$. Apply `constrained`: paying one dimension for this scalar leaves a $2m$ lower bound (`Pin.lower`).

For $\epsilon>0$ at $(m+1)\theta=1$ the lower bound $\min(C,2m)$ persists. Using a slightly smaller positive error for the shifted exact construction gives $\min(C,2m+2)$ as upper bound (`reject_endpoint`). Thus this endpoint is settled when $C\le2m$; the general uncapped reciprocal endpoint is open here. See the [companion](../04-convex-surrogate-targets/PROOF_NOTE.md) for the zero-error endpoint results. At $\theta\ge1$ constant rejection costs zero (`universal_reject`). At $\tau\le0$ the answer equals the mode dimension: rejection can be replaced by a fixed label, and every legal mode is legal with rejection (`free_reject`).

## 6. Discounted gain

For strictly decreasing discounts on one-based seats, $n\ge2$, set $\Delta=d_1-d_n$ and $G=\max_{k<n}(d_k-d_{k+1})$, $k\ge1$. In Lean we extend the discounts to a strictly decreasing function on $\mathbb N$; values outside seats $1,\ldots,n$ can be continued with unit drops. With raw binary gain, `Position.full`, `Position.step_lower`, `Position.smaller` and `Position.first` give

$$\epsilon<\max(\Delta/2,G)\implies D_\epsilon=n-1,\qquad
\epsilon\ge\min_j\max(d_1-d_j,d_j-d_n)\implies D_\epsilon\le n-2.$$

The bounds meet at $\Delta/2$ whenever a seat has the midpoint discount. They also meet for $n\in\{2,3\}$, and whenever the first or last jump is at least half the range. For the half-range lower use complementary product laws on relevance sets with inclusion probabilities $(1+\operatorname{clip}_{[-1,1]}b_i)/2$ and their complements, for the same odd vector $b$ as above. Scores of any order sum to a constant across the laws. Two orders exchanging the certain hit and certain miss between first and last differ by $\Delta$. A common legal order would imply spread at most $2\epsilon$.

For each jump use the **unnormalized** vectors $f^\pm$ of the top-$k$ sweep as inclusion probabilities in product laws. For each proposed order, at one antipode it has a certain miss among its first $k$ items with a certain hit outside (`Sweep.exclusive`). Swapping these gains at least $d_k-d_{k+1}$. This lower bound uses weak monotonicity and also applies to step discounts. Conversely, fix one item at seat $j$; moving it there by a swap costs at most $\max_i|d_j-d_i|$. The other items need $n-2$ marginal contrasts. For a size-dependent nonzero multiplier $u$, `dcg_persists` proves the $n-1$ plateau at $n\epsilon<(d_1-d_2)|u(1)|$ on the singleton face. The product-law arguments use raw gain.

## Replay and scope

From this directory with both sibling source trees from the repository root:

```sh
lake build
lake env lean --trust=0 Audit.lean
```

The library targets use Lean 4.33.0 and `--trust=0`. `Audit.lean` checks the import closure under all three local module roots with the shared axiom auditor. The `Approx` proof library contains 105 imported modules, 1,701 declarations and 1,387 theorems in this snapshot. The two other roots are source dependencies, built here. Finite inequalities and exact comparisons are the formal results; the asymptotic notation in the text abbreviates the indicated parameter substitutions. The proofs address dimension. They place no bound on the time to find the certificates, the conditioning of training, or the complexity of the decoder. For comparisons see [LITERATURE](LITERATURE.md).
