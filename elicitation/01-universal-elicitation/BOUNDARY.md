# Individual exposure and countable testing both fall short on a closed simplex

Use the real-loss convention and the weak pairing in the cancellation theorem (`prereqs/Countable.lean`), §4A. We maximize scores (negative losses) in the proof. A *weak* score allows ties. A move from the true cell to an occupied rival is **irreversible** exactly when some weak score is strict on that move. Separation gives one direction (`expose`); evaluating the weak pairing at the score gives the other. Empty reports can always be priced one unit worse than a fixed occupied report.

**Theorem.** On the entire closed simplex of nine outcomes there is a single-valued property with these three features:

1. Every wrong move is irreversible. In fact any two distinct occupied cells have a weak score strict in both directions at the two prescribed laws ([Lean: `Nine.two_sided`](Universal/Nine.lean)).
2. Every countable restriction is elicitable.
3. The property is inelicitable.

The implication 1 ⇒ 2 holds on arbitrary outcome spaces. Restrict a witness for each retained move, then apply [countable cancellation](prereqs/Countable.lean). We prove 1 and 3. The proof also explains why controlling the *values* of the Bayes risks on a compact simplex misses the issue: the one-sided prices of an extra outcome must be finite at **each** boundary point.

## Extension lemma

Here is a way to build examples on a compact set of test points and then fill the entire simplex. Let $S$ be a compact subset of a finite-dimensional convex domain $D$. For each index $m$, suppose a menu of affine scores has an attained finite maximum $F_m$ at every point of $D$ and a unique maximizing index $r_m(s)$ at each $s\in S$. Label $s$ by the entire vector $r(s)$. Replace each nonempty label class by its closed convex hull; give every point of $D$ outside these hulls its own fresh report.

**Claim.** This is well-defined, and every two laws with different labels have a weak score strict in both directions.

For two distinct labels, pick a menu on which they differ. The winning affine score dominates the other strictly on its class. The class is compact: it is the intersection of closed inequalities saying that the indicated rows are optimal. Strict domination of two fixed rows has a uniform positive margin there, and hence on its closed convex hull. Thus the hulls are disjoint. In each menu the assigned row still wins throughout the corresponding hull. Choose any maximizer elsewhere. This treats pairs of hulls.

Let $x$ be outside the hulls, and choose an optimal row $A_m$ at $x$ in each menu. The simultaneous contact set $C=\{s\in S:\forall m,\ F_m(s)=A_m(s)\}$ lies in one class if nonempty. Separate $x$ from its closed convex hull by an affine $L$ with $L(x)>0>L(s)$ for $s\in C$; take $L=1$ for empty $C$. The compact set $S\cap\{L\ge0\}$ is covered by the open sets $F_m>A_m$. For a finite subcover put $F=\sum F_m$, $A=\sum A_m$. Then $F-A$ is strictly positive on that compact set. As a lower semicontinuous function it has a positive minimum there if the set is nonempty. For sufficiently small $\eta>0$, $B=A+\eta L$ satisfies $B<F$ on $S$ and $B(x)>F(x)$. These inequalities persist for a small affine perturbation $B'$ of $B$. Given $y\ne x$, choose it with $B'(x)<B(x)$ and $B'(y)>B(y)$. Add $B,B'$ to the finite-sum menu. On every old hull the assigned row still wins, by affine comparison. Use any optimal row elsewhere. At $x$ the winner $B$ is strict against the row chosen at $y$, and conversely at $y$ that row beats $B$. This proves the claim. [Lean: `Menus.separate`](Universal/Extension.lean) scales the finitely many menus instead of shrinking $L$.

## Dyadic sites

Choose dense anchors $a_m\in(0,1)$, $m\in\mathbb N$, and enumerate pairs $(m,k)$ by $i\in\mathbb N$. Give site $i$ color $m$ and a dyadic amplitude $e_i=2^{-n_i}$ with $n_i>i$. Set

$$c_i=a_m+8e_i,\qquad h_i=e_i^3,\qquad J_i=(c_i-2e_i,c_i+2e_i).$$

Choose $n_i$ so large that $c_i<1$ and, for each $j<i$, $2e_i<e_j$, $c_j\notin J_i$, and if $c_i\in J_j$ then $|c_i-c_j|+2e_i\le 2e_j$. Indeed $J_i=(a_m+6e_i,a_m+10e_i)$ eventually lies strictly to the left of every earlier center or endpoint greater than $a_m$, and strictly to the right of every other one. Intervals of a fixed color are disjoint by $2e_i<e_j$. Thus if $i\ne j$ and $c_i\in J_j$, then $2e_i<e_j$, the colors differ, and $c_i$ is at distance at least $2e_i$ from the complement of $J_j$. Every open subinterval contains centers of a fixed color with arbitrarily small amplitude. [Lean: `site_in_patch`, `disjoint`, `dense_sites`](Universal/Sites.lean).

## The menus and compact test set

Use eight coordinates $(x,y,z,A,B,t)$ with $y\in\mathbb R^3$, the others scalar, and $t\ge0$. For example, divide the eight nonnegative coordinates below by 64 and use the residual probability for the ninth outcome. Scores affine in these coordinates are exactly expectations of outcome scores. Choose $v_m=(1,s_m,s_m^2)$ for $s_m=2^{-m}$ and $v_\infty=(1,0,0)$. There is a linear functional $\ell_m$ with $\ell_m(v_m)=1$ and $\ell_m(v_j)\le0$ for every $j\ne m$, including $\infty$: use the polynomial $1-(s-s_m)^2/(s_m-s_{m+1})^2$. Write

$$ P_m(y,z)=\ell_m(y)-y_0+z,\qquad Q_m(y,z)=\ell_m(y)-z. $$

On $y=(P+Q)v_j,z=P$ for $P,Q\ge0$ these read $(P,Q)$ if $j=m$ and are both nonpositive otherwise.

Menu $m$ has reports $(u,p,q)\in[0,1]^3$ and affine rows

$$2ux-u^2+2pP_m+2qQ_m-p^2-q^2-Ap^2-B(p+q)^2-t\,b_m(u,p).$$

Here $b_m(u,p)=2/e_i$ if a site $i$ of color $m$ has $u\in J_i$ and $p<e_i$, and zero otherwise. This is finite by disjointness and lower semicontinuous because the patches are open. Thus the maximum exists over the compact report cube when $t\ge0$. [Lean: `fee_lsc`](Universal/Patches.lean), [`attains`](Universal/Menu.lean).

Include in $S$ all the following base points, for $x,p,q,A,B\in[0,1]$ and $j$ finite or $\infty$:

$$ P=(1+A)p+B(p+q),\quad Q=q+B(p+q),\quad y=(P+Q)v_j,\quad z=P,\quad t=0. $$

The optimizer for $m=j$ is $(x,p,q)$: the gap at $(u,r,s)$ is

$$(u-x)^2+(1+A)(r-p)^2+(s-q)^2+B(r+s-p-q)^2.$$

For $m\ne j$ the optimizer is $(x,0,0)$. In particular the label is unchanged by varying $A,B$ at fixed $(x,j,p,q)$.

For every site $i$ of color $j$ add the lifted point $T_i=(c_i,0,0,0,0,h_i)$. The set $S$ is compact. The base is a continuous image of a compact product, and any limit along distinct sites is on its central line because finitely many sites have height above any positive threshold.

**The label of $T_i$ equals the base label at $(x,j,p,q,A,B)=(c_i,j,e_i,0,0,0)$.** At $T_i$ maximizing menu $m$ amounts to minimizing

$$(u-c_i)^2+p^2+q^2+h_i b_m(u,p).$$

For $m=j$ the minimum $e_i^2$ occurs uniquely at $(c_i,e_i,0)$. If $p<e_i$, staying within $J_i$ costs $2e_i^2$ and leaving it costs at least $4e_i^2$. For $m\ne j$ the optimizer is $(c_i,0,0)$. If the center lies outside the patches of color $m$ this costs zero. Otherwise $c_i\in J_k$ for a different site $k$ of that color. Staying in its patch costs at least $2e_i^3/e_k$, with equality uniquely at the center. Leaving in $u$ costs at least $4e_i^2$, and leaving in $p$ costs at least $e_k^2$, both larger since $e_k>2e_i$.

Apply the extension lemma. This supplies the required property on the entire simplex and proves individual irreversibility.

## Why every strict score would force quadratic curvature

Suppose a strictly truthful family of affine scores exists. Let $F$ be its maximum. Fix a color $j$ and write $f(x,p,q)$ for $F$ on its base chart at $A=B=0$, $k$ at $A=1,B=0$, and $l$ at $A=0,B=1$.

We use a short calculus-free observation. If two functions on an interval have the same chosen supporting slopes $s(v)$ at each point, their difference is constant. Indeed its increment in absolute value between $v<w$ is bounded by $(w-v)(s(w)-s(v))$. Subdivide into $2^n$ equal intervals and add: the bound shrinks by $2^{-n}$. This holds up to the endpoints.

The **same report** supports all three charts at a given $(x,p,q)$. Along lines varying $x$ or $q$, $k-f$ is constant by the observation, since the chart displacements agree. Along lines varying $p$, $k-2f$ is constant since displacement doubles. Hence

$$f(x,p,q)=f(x,0,q)+g(p),\qquad g(0)=0,$$

with $g$ independent of $x,q$. On lines varying $(p,q)$ by $(t,-t)$ the difference $l-f$ is constant; on lines varying by $(t,t)$ the difference $l-3f$ is constant. Therefore for fixed $x$, the increment of $f$ under $(t,t)$ depends on $p+q$ and $t$. Compare starting points $(p,q)$ and $(p+q,0)$ and subtract the same identity with $p=0$. It follows that

$$ D_t(p+q)=D_t(p)+D_t(q),\qquad D_t(p)=g(p+t)-g(p)-g(t),\qquad p+q+t\le1. $$

Interchanging the two arguments gives additivity in $t$ too. In particular $D_{2v}(2v)=4D_v(v)$ for $4v\le1$. The midpoint gap $C_j=D_{1/2}(1/2)$ is positive: the report at the midpoint loses strictly to the endpoint reports at both $p=0,1$. For any dyadic power $e=2^{-k}$,

$$f(x,0,0)-2f(x,e/2,0)+f(x,e,0)= C_j e^2.$$

## The Baire contradiction

Put $U(x,t)=F(x,0,0,0,0,t)$ for $0<x<1$ and $0\le t\le1$. Its horizontal slices are continuous by finite convexity on the open interval. For each $x$ a real supporting row at height zero gives some $N\in\mathbb N$ with

$$U(x,t)\ge U(x,0)-Nt\quad(0\le t\le1),\qquad U(x,1)-U(x,0)\le N.$$

The sets of $x$ satisfying these inequalities for each $N$ are relatively closed and cover $(0,1)$. By Baire there is a nonempty open subinterval on which a common $N$ works.

Pick an anchor in that interval and keep its color $j$ fixed as $e_i\downarrow0$. The winning row at $T_i$ is also the winning row at base $p=e_i$. Evaluated at the base center $p=0$, it is at most $U(c_i,0)-C_j e_i^2$ by the midpoint gap. At height one on the center line it is at most $U(c_i,1)$. Interpolating gives

$$ (1-h_i) C_j e_i^2 \le 2N h_i,\qquad C_j\le 4N e_i. $$

Since $h_i=e_i^3$ and $C_j>0$, this fails for small $e_i$. The contradiction uses a finite supporting row at every point of one boundary line, with arbitrary report dependence. [Lean: `Truth.gap`](Universal/Rigidity.lean), [`Truth.contradiction`](Universal/Counter.lean).

The argument uses the box $[0,8]^8$, embedded by the nine probabilities $(1-\sum_i z_i/64,z_1/64,\ldots,z_8/64)$. The same example transfers to any family containing these mixtures of nine component laws distinguishable by measurable blocks. Decode a law by 64 times its eight block probabilities. The eighth coordinate is nonnegative throughout the family, so all weak scores transport. Any strict loss would read as affine on the box by integration over the components. Because the label set has cardinality $\mathfrak c$, encoding labels into $\mathbb R$ also yields a scalar real-valued counterexample on the closed nine-outcome simplex. [Lean: `Components.failure`, `Components.two_sided`, `blocks`, `closed_simplex`, `two_sided`, `closed_simplex_real`, `full_family`](Universal/Nine.lean).
