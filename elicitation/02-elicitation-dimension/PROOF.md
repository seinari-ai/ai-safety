# Identifiable dimension on affine charts

We use the identifiable-intermediary class in [Frongillo–Kash](https://arxiv.org/pdf/1506.07212v3) and [Jia](https://arxiv.org/pdf/2610.24009v1). The most general result below is a characterization by convex functions. Its computational consequences come from three additional arguments: eliminating a transverse block, transporting a direction between fibers, and [freezing every positive polynomial coefficient](Polynomials.md). [Bayes values and their links](Bayes.md) use a different, direct rank calculation.

## 1. Model and rank invariant

Let $U$ be a nonempty open convex subset of a real affine space with translation space $E$ of dimension $n$. Choose affine coordinates. A target $G:U\to A$ has **cost** $e_U(G)\le k$ if there is a report $R:U\to\mathbb R^k$ such that:

1. $G$ is constant on each fiber of $R$.
2. For each attained label $r$, there is an affine expected score $S_r(x)$ such that $R(x)$ uniquely maximizes $S_r(x)$ over labels.
3. For each such label there are $k$ affine equations $V_r x+c_r=0$ with solution set in $U$ exactly $R^{-1}(r)$. Redundant equations are allowed.

We maximize scores, equivalently minimize losses of opposite sign. An unattained label can be removed. Labels, coefficient maps and links may be discontinuous. A constant has cost zero. The **germ** $g_x(G)$ is the minimum cost on an open convex neighborhood of $x$ inside $U$. Extending $G$ outside $U$ leaves the germ unchanged, by intersection. All minima here exist: reporting all $n$ coordinates always works. In general a $d$-row linear map $M$ costs at most $d$, with score $2r\cdot Mx-\|r\|^2$ and equations $Mx-r=0$.

On an open simplex with $n+1$ outcomes these are precisely expectations of one-observation scores and equations: take their affine extensions at the vertices. The same holds for an injective affine mixture chart of finitely many fixed laws, since integrals of bounded test functions span the dual of their finite-dimensional linear span. Indeed those integrals separate signed measures, so their common kernel is zero. Conversely any admissible expected score or equation restricts to an affine function. This also lets a finite chart certify a lower bound on a larger distribution class by restriction. A matching upper bound on the larger class needs actual observations there.

**Theorem 1 (equality-flat formula).** For a finite convex $f:U\to\mathbb R$, put

$$F_f(x)=\{y\in U: 2f((x+y)/2)=f(x)+f(y)\}.$$

Range over those $f$ for which $F_f(x)=(x+K_x)\cap U$ for a linear space $K_x$, and $G$ is constant on $F_f(x)$, for every $x$. Then

$$e_U(G)=\min_f\max_{x\in U}\operatorname{codim}_E K_x.$$

Call $f$ together with its spaces an *atlas*. The equality-flat condition is exact: merely finding a large flat contained in a target fiber does not produce an atlas.

*Proof.* A scheme gives $f(x)=\max_r S_r(x)$. Equality in the midpoint inequality forces the score active at the midpoint to be active at both endpoints, hence the reports coincide. Conversely a shared label gives equality. The equations make the equality directions $\ker V_{R(x)}$.

Conversely, a finite convex function has a supporting affine function through each interior point, by separating its open strict epigraph from the point on its graph. A support at $x$ ties at $y$ exactly when $y\in F_f(x)$. In one direction use the midpoint inequality. For the other, membership is mutual, so for small $\epsilon>0$ the point $z=x+\epsilon(x-y)$ lies in $F_f(y)$. The function is affine along $[z,y]$, since midpoint equality for a convex function implies affinity on the segment. The support meets this chord at its interior point $x$ and lies below it, forcing equality along the chord. It follows that all supports transfer within an equality set, and membership is transitive.

Choose one representative and one support per class. Its support gives a strictly truthful score across classes. For the equations embed $E/K_x$ linearly into $\mathbb R^k$ and apply the map to the difference from the representative. For $k>0$ there are enough labels, since $|U|\le|\mathbb R|$; for $k=0$ every class is full. This proves the formula. The possibility of arbitrary labels matters in this direction. The concrete polynomial and moving-observation upper bounds below use ordinary linear reports. ∎

[Lean: `Scheme.atlas`, `Atlas.price`, `Atlas.realize`, `feasible_iff`](AffineModel.lean). Restricting an atlas along an affine map preserves the dimension budget: pull back the function, and compose the equations with the linear part of the map. Adding or subtracting any affine function preserves every equality set.

## 2. Eliminating a block by partial minimization

Suppose a joint atlas on an open product in $E\times F$ has no nonzero vertical direction at $(a,0)$. Subtract a supporting affine function at that point. The resulting $f$ has $f(a,0)<f(a,v)$ for all $v\ne0$ in the vertical domain. Take a small closed vertical ball of radius $r>0$ about zero. By compactness of its sphere and continuity of $f$, after shrinking to an open convex base neighborhood $W$ of $a$ we have

$$ f(x,0)< f(x,v)-p(v)\qquad(x\in W,\ \|v\|=r) $$

simultaneously for all linear $p$ in a neighborhood of zero. Write $f_p(x,v)=f(x,v)-p(v)$. Minimize over the closed ball, obtaining $m_p(x)$ in its interior and value $w_p(x)$. This also minimizes over the original vertical domain: a better point outside the ball would violate the barrier by convexity along the segment from zero. The value is convex by comparing with the convex combination of any two minimizers.

**Projection lemma.** At every $x\in W$, the first projection is injective on $K_{(x,m_p(x))}$, the minimizer is unique, and

$$F_{w_p}(x)=(x+\pi_E K_{(x,m_p(x))})\cap W.$$

More precisely, if $(y-x,v)$ belongs to that direction space and $y\in W$, then $m_p(y)=m_p(x)+v$.

*Proof.* A support of $w_p$ at $x$, constant in the vertical variable, supports $f_p$ at the minimizing point. Along a direction in the stated space it prices every in-domain endpoint exactly, by Theorem 1. If the proposed vertical endpoint reached or passed the sphere, the segment to it would meet the sphere over a point $z\in W$. There the lifted support would price $f_p$ exactly, yet be at most $w_p(z)<f_p(z,v_{\rm sphere})$. This proves the endpoint stays inside. Scaling a nonzero purely vertical direction gives an immediate contradiction. Any other minimizer would give such a direction, since both tie the lifted support. The proposed endpoint now ties the support, so it must be the minimizer. Finally if $w_p$ has midpoint equality, the midpoint of the two minimizing lifts has value squeezed between $w_p$ at the midpoint and the average endpoint value. Hence the original lifts also have equality. ∎

Thus an atlas of budget $k$ that recovers a base target after the lift induces a local atlas of budget $k-\dim F$ for that target. The subtraction is exact because projection loses zero flat dimensions while removing $\dim F$ ambient coordinates. [Lean: `windows`, `Minimum.inside`, `lift`, `dim`, `cell`, `project`](Projection.lean).

## 3. Direct sums

Let $H:V\to B$ be another target on a nonempty open convex chart. The joint target on $U\times V$ is $(G\oplus H)(x,y)=(G(x),H(y))$. Expected scores and identification equations can couple the two blocks in any way consistent with being affine in $(x,y)$. Sampling a pair from the product law and using arbitrary interaction terms can give bilinear expectations; that experiment differs from this affine product.

**Theorem 2 (mixed bound and direct sum).** For every $a\in U$ and $b\in V$,

$$g_a(G)+e_V(H)\le e_{U\times V}(G\oplus H)\le e_U(G)+e_V(H),$$
$$g_{(a,b)}(G\oplus H)=g_a(G)+g_b(H).$$

The opposite mixed bound follows by exchanging blocks. Consequently global costs add whenever either factor attains its global cost on one germ. This includes a polynomial or a Bayes value from an identifiable elicitable report paired with an arbitrary target. Any global saving is bounded by the smaller of the two gaps between global cost and maximum germ cost.

*Proof.* Restrict a joint atlas of budget $k$ to the whole slice $\{a\}\times V$. Some direction space on this slice has codimension at least $e_V(H)$, since otherwise the slice itself would give a cheaper atlas by Theorem 1. Choose its complementary space $T$ of dimension at least $e_V(H)$ and restrict vertically to this affine complement through the chosen point. There is now no vertical direction there. The projection lemma gives $g_a(G)\le k-\dim T$. Concatenating reports and equations and adding scores gives the upper bound. For germs, any neighborhood of $(a,b)$ contains a product of neighborhoods; apply the mixed bound there. Conversely concatenate schemes on neighborhoods achieving the two germ costs. ∎

[Lean: `Atlas.witness`, `eliminate`, `mixed_lower`, `germ_pair`, `cost_pair`](Products.lean). The global question when both factors have strict local-to-global gaps is open here.

## 4. Moving observations without regularity

Let $U\subset E\times F$ be open convex, with coordinates $(z,y)$. For each $z$ fix a linear space $L(z)\subset F$. Assume every short line on which $G$ is constant has direction $(0,d)$ with $d\in L(z)$. Define the subspace

$$N_z=\{d:\ d\in L(z')\text{ for all }z'\text{ in some neighborhood of }z\}.$$

**Theorem 3 (transport).** For every joint atlas of budget $k$ there exists $(z,y)\in U$ with

$$\dim E+\dim F\le k+\dim N_z.$$

If $N_z\subseteq N$ for all such $z$ and the target is determined by $(z,y\bmod N)$, equality of cost with $\dim E+\operatorname{codim}_F N$ follows. In particular, for $G(z,y)=(M(z)y,z)$, take $L(z)=\ker M(z)$. If $N_z=N$ on the chart the exact cost is selector dimension plus the joint row rank on each open selector patch. There is no smoothness requirement on $M$.

*Proof.* At a point $c$ of minimum flat dimension, write $K_c=0\times D$. Split $F=D\oplus T$, translate $c$ to the local origin, and apply the projection lemma eliminating $T$, keeping $E\times D$. At every minimizing lift for every sufficiently small tilt $p$, projected directions are contained in $0\times D$ by hypothesis. Their dimension is at least $\dim D$ by minimality and injectivity. Thus each $w_p$ is affine along all $D$-slices.

Fix $h=(0,d)$ and consider the convex overlap of the base with its translate by $-h$. On it $w_p(\cdot+h)$ and $w_p$ have a common support slope at every point, by transfer on a flat. Two convex functions $g,h_0$ sharing support slopes $P_x$ have constant difference. Indeed for $u,v$ the absolute difference of the increments is bounded by $(P_v-P_u)(v-u)$. Bisecting the segment $j$ times and summing gives the same bound divided by $2^j$, because intermediate slopes cancel. Hence $w_p(x+h)-w_p(x)$ is independent of $x$.

Differentiate this last identity in the tilt at zero: the derivative of $w_{tL}(x)$ is $-L(m_0(x))$. To see this, compare the minima for zero and $tL$ in both directions. Compactness and uniqueness give $m_{tL}(x)\to m_0(x)$, squeezing the difference quotient. Thus $m_0(x+h)-m_0(x)$ is independent of $x$. At the anchor this displacement is zero by the chosen horizontal $D$ and the projection lemma. It is therefore zero for each nearby selector. Rescaling any $d\in D$ into the overlap gives $D\subseteq N_{c_z}$. Apply the rank bound at $c$. The matching upper bound uses a basis of the linear quotient. ∎

[Lean: `shared_increments`, `envelope`, `transport`](Parallel.lean), [`Fiber.carry`, `transport_directions`, `exact_rank`, `moving_cost`](Moving.lean).

**Twists.** Let $y=(u,v)\in\mathbb R^{2m}$ and $M(z)y=(u_i+w_i(z)v_i)_i$. If every $w_i$ changes somewhere in every neighborhood of every selector point, the equations $u_i+w_i(z')v_i=0$ throughout a neighborhood force first $v_i=0$, then $u_i=0$. This charges $2m$ beyond the selector even if the multipliers coincide. Taking $w_i(z)=z_i$ gives

$$e_U\big((x_i+z_i y_i,z_i)_{i=1}^m\big)=3m$$

on every nonempty open convex chart, with every germ of that cost. Each individual target fiber has codimension $2m$. It is the change of the fibers that forces the extra $m$, even when every report coordinate can couple all blocks. [Lean: `probes_cost`, `twist_cost`, `twist_pair`](Applications.lean).

**Countable choices.** On an open chart the direction spaces have relatively closed graph: if $v\notin K_x$, a short step in that direction has strict midpoint gap, persisting near $(x,v)$. Disjointness from a fixed space persists by compactness of its unit sphere. A complement at a point of minimum flat dimension therefore yields an open patch of constant minimum dimension. On that patch containment $K_x\subseteq D$ in a fixed subspace is closed, by continuity of fixed-dimension subspaces with closed graph. If directions lie in a countable union of fixed subspaces, Baire first puts each $K_x$ into a single one, then selects one subspace uniformly on an open patch. [Lean: `Atlas.branch`](Branches.lean).

For a quadratic map $P(x)=B(x,x)+Ax+b$, a constant line forces $B(v,v)=0$ and $(B(x,v)+B(v,x))+Av=0$. If the cone $B(v,v)=0$ is a countable union of linear spaces, select one such space $D$ on a patch as above. Polarization kills the bilinear cross term within $D$, so the second equation depends just on the complementary selector and the direction. Transport gives precisely the common kernel $\{v: Av=0,\ B(z,v)+B(v,z)=0\ \forall z\}$. This is a short independent proof for variance and covariance. [Lean: `quad_cost`](Quadratic.lean), [`variance_cost`, `covariance_cost`](Classical.lean). The [polynomial theorem](Polynomials.md) removes the restriction on the cone and all restrictions on degree.

## 5. A common denominator

Write $\pi(s,x)=x/s$ for $s>0$. Then for every target $G$,

$$g_{(s,x)}(G\circ\pi)=g_{x/s}(G).$$

For the upper bound multiply each score and identification equation of the scheme at $x/s$ by $s$. Each becomes linear in $(s,x)$ and both truth and zeros are preserved. A small neighborhood maps into the original germ neighborhood by continuity. For the lower bound restrict to $z\mapsto(s,sz)$. Thus a target attaining one common cost on all germs of its domain has that same cost on any nonempty open convex positive-denominator chart mapping into it. In particular a vector of $n$ independent numerators divided by one common denominator costs $n$, and $P(x/s)$ costs exactly the joint differential rank of $P$ for every polynomial map $P$. [Lean: `normalize_germ`, `normalize_cost`, `projective_cost`, `ratio_cost`](Perspective.lean).
