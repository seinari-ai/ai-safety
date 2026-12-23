# Polynomial rigidity from characteristic propagation

**Theorem.** Let $P:\mathbb R^n\to\mathbb R^m$ be any polynomial map. On every nonempty open convex affine chart $U$ its identifiable elicitation dimension equals

$$\dim\operatorname{span}\{DP_i(x):x\in U,\ 1\le i\le m\}.$$

In particular, allowing arbitrary nonlinear identifiable intermediates never improves on linear observations for polynomial targets. This includes *all* indefinite quadratic forms, all finite vectors of mixed moments expressed polynomially in affine coordinates, and targets whose top part has a large nonlinear cone of zeros. The upper bound follows by observing the quotient by the common translation subspace $N$. Indeed $d\in N$ iff every $DP_i(x)d$ vanishes on $U$: these polynomials then vanish identically, so $P(x+rd)=P(x)$ everywhere. We prove the stronger statement that every direction of every thinnest equality flat of an elicitation scheme belongs to $N$.

The affine model and the exact-flat correspondence are in [the main proof](PROOF.md). Sections 1–3 below give the lower bound. Section 4 proves the analytic lemma used in Section 3. The argument in Section 4 uses finite-dimensional Brouwer, with no convexity condition on the Hamiltonian. Section 5 determines what any optimal report observes, and extends the dimension formula to nonpolynomial targets.

## 1. The partial dual

Write $f$ for the convex negative Bayes risk of a refinement, $K_x$ for the direction space of the equality flat through $x$, and $k=\min_{x\in U}\dim K_x$. We have $k\ge n-d$ for a $d$-dimensional report. Translate a point attaining $k$ to the origin. Use coordinates $(s,x)\in S\times T$ with $S=K_0$ and $T$ a linear complement. Give these spaces Euclidean coordinates. Work in a small open product of balls around zero. Throughout, $K_{(s,x)}$ is transverse to $T$ by the closed graph of the directions and compactness of the unit sphere in $T$. Thus $\dim K_{(s,x)}=k$ and the flat through $(0,x)$ has directions $(s,A(x)s)$ with $A$ continuous. For continuity, an unbounded sequence of lifts of a fixed $s$ would, after normalization, have a unit vertical limit. Every bounded subsequential limit is the unique lift at the limiting point.

Set $g(x)=f(0,x)$. It is strictly convex by transversality. For every interior point $x_*$ and every $p_*\in\partial g(x_*)$, the minimum of $g(x)-p_*\cdot x$ is strict. Compactness of a transverse sphere, followed by shrinking the neighborhood of $p_*$ and the $s$-ball, yields a continuous family of unique interior minimizers

$$m(s,p)=\arg\min_x\{f(s,x)-p\cdot x\},\qquad x(p)=m(0,p).$$

One can use a single closed transverse sub-ball throughout; continuity follows from compactness and uniqueness. Write $w(s,p)$ for the minimum. A support of $w(\cdot,p)$ at zero lifts to a support of $f$ with transverse part $p$. Supports agree on the entire equality flat, so for small $s$, uniformly in $p$,

$$m(s,p)=x(p)+A(x(p))s,\qquad w(s,p)=w(0,p)+q(p)\cdot s.$$

Here the support in $s$ is unique, since the graph of directions projects onto $S$. Uniformity follows from boundedness of the lifts on a smaller closed ball; equivalently use the barrier proof in [Projection.lean](Projection.lean). The inequalities from comparing the two minimizers at $p,p+h$ give

$$-h\cdot m(s,p+h)\le w(s,p+h)-w(s,p)\le -h\cdot m(s,p).$$

Thus for every fixed $s\in S$, scaling into the ball if necessary, $Q_s(p)=-q(p)\cdot s$ is $C^1$ with $\nabla Q_s(p)=A(x(p))s$. The function $\phi(p)=-w(0,p)$ is $C^1$ with $\nabla\phi(p)=x(p)$. This is the dual graph of [Jia, Lemma 7](https://arxiv.org/pdf/2610.24009v1#page=4), obtained here by partial minimization.

Points $x_*$ with a unique support of $g$ are dense. For an elementary proof, maximize $g(x)-M\|x-c\|^2$ on a closed ball of center $c$ inside the transverse patch. For large $M$ the maximum lies in the interior. There $g$ has a quadratic upper touch, forcing each supporting functional to equal $2M(x_*-c)$ by testing both signs of each small displacement.

## 2. One coefficient at a time

Fix one scalar component of $P$, still denoted $P$, and one $s\in S$. Expand in one variable:

$$P(rs,x+ru)=\sum_{j=0}^D r^j C_j(x,u),\qquad C_{D+1}=0.$$

Write $a(x)=A(x)s$. Constancy along the equality flat gives $C_j(x,a(x))=0$ on the transverse patch for every $j\ge1$. Differentiating the polynomial identity in $u$ and in $x$ gives the key recursion

$$\nabla_x C_j(x,u)=\nabla_u C_{j+1}(x,u).$$

We strengthen each coefficient identity, descending from $D+1$ to $1$, to

$$C_j(z,a(x))=0\quad\text{for every }z\in T\text{ and every }x\text{ in the patch}.\tag{*}$$

The variable $z$ is now independent of the point that supplies the flat direction. Section 3 proves the induction step. At the origin, $A(0)=0$ in our coordinates. Hence $P(rs,z)=P(0,z)$ for every $r,z$. Taking $r=1$ for all $s$ shows that $S\subseteq N$. This works for every scalar component, proving $d\ge n-k\ge n-\dim N$.

## 3. Why each coefficient loses its base point

Assume (*) for $j+1$. Fix $x_*$ with a unique support $p_*$ and write $u_*=a(x_*)$. Let

$$W=\operatorname{span}\{\nabla_x C_j(z,u_*):z\in T\}.$$

For every $z$ the polynomial Hamiltonian $H_z(u)=C_{j+1}(z,u)$ satisfies $H_z(\nabla Q_s(p))=0$ throughout the dual neighborhood. By the recursion, its gradient at $u_*$ is $\nabla_x C_j(z,u_*)$. Apply the straight characteristic lemma below to every finite linear combination of these Hamiltonians. It gives

$$a(x(p_*+w))=u_*\qquad(w\in W\text{ sufficiently small}).$$

There is no issue of nonuniform radii over combinations. Choose a basis of $W$ from the displayed generators. For each generator, propagate along a short segment, uniformly for starting points in a smaller compact sub-ball of prices, then compose the finitely many segments. Equivalently, for each fixed $w$, the points of the segment where $\nabla Q_s=u_*$ form a relatively closed and open set by the lemma applied to the corresponding combination. This latter argument works on any convex price neighborhood.

Choose a small closed ball in $W$ around zero on which this holds. The function $w\mapsto\phi(p_*+w)-w\cdot x_*$ has a strict minimum at zero: equality would make $x_*$ a minimizer at $p_*+w$, contradicting uniqueness of the support of $g$. For any $z$ close to $x_*$, replacing $x_*$ by $z$ preserves a positive boundary gap. At an interior minimizer $w$, differentiation in $W$ gives $x(p_*+w)-z\in W^\perp$. This also holds for $W=0$ with $w=0$. Since all gradients of $C_j(\cdot,u_*)$ belong to $W$, this polynomial is constant along $W^\perp$. Consequently

$$C_j(z,u_*)=C_j(x(p_*+w),a(x(p_*+w)))=0.$$

It vanishes on an open set, hence everywhere in $z$. Density of uniquely supported $x_*$ and continuity of $a$ give (*) for the whole transverse patch. The induction is complete.

## 4. A straight characteristic lemma in $C^1$

**Lemma.** Suppose $Q$ is $C^1$ on an open subset of a Euclidean space, $a=\nabla Q$ and $H$ is $C^1$ on the whole space with $H(a)=0$. For each $y_0$ in the domain,

$$a(y_0-t\nabla H(a(y_0)))=a(y_0)$$

for all sufficiently small positive and negative $t$.

A geometric proof for smooth $H$ also follows from [Humilière, Leclercq & Seyfaddini, Proposition 17 and §6](https://arxiv.org/pdf/1305.1287#page=13): straighten the continuous graph of $dQ$ by the momentum translation $(x,v)\mapsto(x,v-dQ_x)$, approximate the translation by smooth exact ones, and use local preservation of the zero section. We give a direct finite-dimensional proof to handle the low regularity explicitly.

Choose concentric closed balls $Y\Subset X$ about $y_0$ of positive radii inside the domain and a large closed ball $V$ about zero containing $a(X)$ in its interior. Write

$$b(x,v)=\int_0^1\nabla H(a(x)+r(v-a(x)))\,dr,$$

so $b\cdot(v-a(x))=H(v)$. Let $B$ bound its norm on $X$ times the closed unit enlargement of $V$. Take $2|t|B$ smaller than half the clearance from $Y$ to $\partial X$. Consider

$$F_s(x,y,v)=Q(x)+(y-x)\cdot v-sH(v)-Q(y)-\|y-y_0\|^2.$$

A step $s\mapsto s+h$, $x\mapsto x-hb(x,v)$ with $y,v$ fixed changes $F$ by $o(|h|)$ uniformly on these compact sets, since $\partial_s F=b\cdot\nabla_x F$. Hence making $N$ equal steps from $0$ to $t$ transports the points $x=y$, parametrized by $(y,v)\in Y\times V$, continuously to points $(x,y,v)$ with

$$F_t(x,y,v)\le -\|y-y_0\|^2+\epsilon.$$

The accumulated error can be made arbitrarily small, as can the error on a reverse passage. Each passage displaces $x$ by at most $|t|B$.

Suppose the conclusion fails for this $t$. The function $\|y-y_0\|^2+\|\nabla F_t(x,y,v)\|^2$ on $X\times Y\times V$ has a strictly positive minimum $\eta$. Indeed a zero would give $y=y_0$, $v=a(x)=a(y_0)$ and $x=y_0-t\nabla H(v)$ by the three partial derivatives. Apply the continuous descent step $z\mapsto z-\lambda\nabla F_t(z)$ with $z=(x,y,v)$. For $0<\lambda<1$ sufficiently small, the uniform first order remainder is at most $\lambda\eta/4$. Thus after descent

$$F_t\le\epsilon-3\lambda\eta/4.$$

Fix $\lambda$ so the displacements of $x,y,v$ are smaller than their respective clearances: the reserved margin in $X$, the radius of $Y$, and both $1$ and the distance of $a(X)$ from $\partial V$. These choices are independent of $N$. Transport back from $t$ to zero with the new $y',v'$ fixed. Taking both transport errors below $\lambda\eta/4$ gives a continuous assignment $(y,v)\mapsto(x',y',v')$ with $F_0(x',y',v')<0$ everywhere.

Finally put $A(x)=\int_0^1a(y_0+r(x-y_0))\,dr$. Its values lie in a smaller concentric ball inside $V$, at least as far from $\partial V$ as $a(X)$, and $Q(x)-Q(y_0)=A(x)\cdot(x-y_0)$. The continuous map

$$(y,v)\longmapsto(y_0+y-y',\ A(x')+v-v')$$

sends $Y\times V$ into itself by the displacement bounds. Brouwer's fixed point theorem yields $y'=y_0$, $v'=A(x')$, so $F_0(x',y',v')=0$, a contradiction. This proves the lemma.

## 5. All optimal intermediaries and targets determined by polynomials

**Rigidity at the optimum.** Let $r=\dim\operatorname{span}\{DP_i(x)\}$, with common kernel $N$. Every cost-$r$ report is a function of $x\bmod N$. On an open dense subset its fibers are precisely the coset sections $(x+N)\cap U$.

Indeed, take any open ball inside $U$. On a smaller open set of minimum flat dimension in that ball, Sections 1–3 give $K_x\subseteq N$. The budget forces $\dim K_x\ge n-r=\dim N$, hence equality. The union of these patches is open dense. For fixed $v\in N$, membership $v\in K_x$ passes to every point by the closed graph. Thus every report identifies any two points differing by $v$. [Lean: `Atlas.optimal_kernel`, `Scheme.optimal_factors`](Polynomial.lean).

This dense-open distinction is necessary. For $P(x,y)=(x,xy)$ the answer is two. On $|x|<1$, $|y|<1/2$, the potential $x^2(1+y^2)$ has positive definite Hessian where $x\ne0$ (determinant $4x^2(1-3y^2)$) and is convex throughout. Its equality sets are singletons away from $x=0$ and the entire line section at $x=0$, on which $P$ is constant. The atlas gives an optimal scheme with one exceptional fiber even though $N=0$.

**Line test.** Let $G$ be arbitrary and $P$ polynomial, with these two conditions on $U$:

1. $P(x)=P(y)$ implies $G(x)=G(y)$.
2. On every line whose intersection with $U$ has constant $G$, the intersection has constant $P$ as well.

Then $e_U(G)=r$ with the same optimal-report conclusion. The first condition gives the linear upper bound. The second puts every equality flat of every refining report inside a level set of $P$, by taking the line through any two of its points. This is exactly what the polynomial lower bound and the optimal-kernel proof used. [Lean: `Locks`, `Atlas.row_bound`, `locked_cost`](Polynomial.lean). For example, $G(x)=\cos(P(x))$ for scalar $P$ satisfies both conditions since the image of an interval under $P$ is connected and each cosine fiber is discrete.

**Evaluation.** Expand the vector of partial derivatives of each scalar component as a polynomial in the chart variables. Stack the coefficient covectors, once for each monomial and component. Their ordinary matrix rank is $r$: a direction is annihilated by all rows iff the corresponding directional derivatives vanish identically. This is a finite computation even when individual Jacobians have very small rank. For the determinant of an $m\times m$ matrix of affine coordinates it gives $m^2$ despite a scalar answer: at a permutation matrix whose $(i,j)$ entry is $1$, with that entry replaced by $0$, the derivative is the $(i,j)$ coordinate covector up to sign. All these evaluation points are allowed for computing the span, even for a chart containing none of them. For a quadratic $x^T A x+b^T x+c$ the answer is the rank of $A+A^T$ with $b^T$ appended.

**From coordinates to expectations.** Let $C$ be any convex class of probability laws. Suppose $T(\mu)=\mathbb E_\mu[Z]\in\mathbb R^n$ exists throughout $C$ and $T(C)$ has full affine hull. Then $\mu\mapsto F(T(\mu))$ for polynomial $F$ costs exactly the joint differential rank of $F$. The class may include its boundary and have infinite-dimensional linear span.

In fact **every** scheme computing $G(T(\mu))$ with $k$ reports satisfies $g_x(G)\le k$ for every $x$ in the interior of $T(C)$. Pick a simplex with vertices in $T(C)$ and $x$ in its interior. Lift the vertices to laws in $C$ and interpolate affinely with barycentric coordinates. The resulting map $j$ sends the simplex into $C$ and satisfies $Tj=\mathrm{id}$. Composing the expected score and identification equations with $j$ gives a scheme on the simplex interior. This works even when the original report distinguishes laws with identical moments. Apply the polynomial germ formula for the lower bound. For the upper bound use $2r\cdot MZ-\|r\|^2$ and $MZ-r$, where the rows of $M$ form a basis of the derivative span. The score needs first moments of $Z$. For a smaller affine hull first change to its intrinsic coordinates. This uses the mixture restriction technique of [Jia, §5](https://arxiv.org/pdf/2610.24009v1#page=7).

[Lean: `moment_section`, `moment_lower`, `moments_cost`](Moments.lean) take the ambient space to be any real normed space, the law class to be a convex subset, and $T$ to be affine. To apply this to laws, use their real linear span with the total variation norm. Each integral involved is linear on that span by integrability under every law, with continuity unnecessary. The formal upper bound pulls back affine observations; the displayed one-sample score realizes them using $Z$.

## Lean proof map

- [Prices](Prices.lean), [LocalDual](LocalDual.lean) and [Lifts](Lifts.lean) construct the two dual potentials under compact barriers. [Geometry](Geometry.lean) changes coordinates and proves `Atlas.rigidity`.
- [PolynomialAlgebra](PolynomialAlgebra.lean) includes `eval_algebraic` for Mathlib multivariate polynomials and `Algebraic.lines` for the derivative recursion. [Coefficients](Coefficients.lean) proves the descending induction.
- [Family](Family.lean) proves propagation on linear spans, neighborhood filling and `strip_at`. [Secants](Secants.lean), [Propagation](Propagation.lean) and [Linking](Linking.lean) prove `characteristic`, using [BrouwerBall](BrouwerBall.lean) for the final fixed point.
- [Polynomial](Polynomial.lean) gives the lower bound, the linear upper bound, the form of optimal reports and `polynomial_pair` for an arbitrary second target. The output index set can even be infinite: every component is polynomial and the joint row span lives in a finite-dimensional dual.
