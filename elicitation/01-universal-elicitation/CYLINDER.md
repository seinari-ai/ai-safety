# Two distinct obstructions on four outcomes

Fix $I=[0,1]$ and an **arbitrary** subset $S\subset I$. Use the compact convex body

$$D=\{(x,y,z)\in I^3:x^2\le z\},\qquad r(x,y)=(x,y,x^2).$$

Collapse the whole segment $r(x,I)$ to one report when $x\notin S$. Every other point gets its own report. We can use the point itself as its report, with $r(x,0)$ representing a collapsed segment. Encode $(x,y,z)$ by the four positive probabilities

$$\frac1{20}(5+x,5+y,5+z,5-x-y-z).$$

The inverse is affine. An arbitrary real outcome score reads as an affine row, and each affine row can be realized. We maximize scores. [Lean: `shape`, `inside`, `chart`](Universal/Four.lean).

**Theorem.** Each wrong move has a weakly truthful score strict on it, for every $S$. A countable sequence of weak scores covers all the moves **iff** $S$ is $F_\sigma$. A single strictly truthful score exists **iff** $S$ and $I\setminus S$ are both $F_\sigma$.

In particular let $C$ be countable dense. Its complement cannot be $F_\sigma$: the interval would be a countable union of closed sets with empty interior. For $S=I\setminus C$ the first step, taking a countable cover, fails. For $S=C$ the second step, forming one strict loss, fails. Both examples have every countable restriction elicitable. Both use Borel split sets. See [`Four.no_cover`, `Four.no_sum`](Universal/Four.lean) and [`dust_compl`](Universal/Strata.lean).

## Necessity: a binary test along each segment

For a weak score, let $V_v(x)$ be its optimal value at $r(x,v)$ and put

$$G(x)=V_0(x)+V_1(x)-2V_{1/2}(x).$$

On a collapsed segment the same affine row wins everywhere, so $G=0$. Strictness of the comparison at the bottom against the middle report gives $G>0$ by adding the weak comparison at the top. A covering sequence therefore gives $S=\bigcup_n\{G_n>0\}$. For a strict score $S=\{G>0\}$ and $S^c=\{G=0\}$.

Here is why both level tests are $F_\sigma$ for every weak score. For integer $n\ge0$ take the set of $x$ such that for $v\in\{0,1/2,1\}$ and every $u\in I$,

$$V_v(x)\le V_v(u)+n\,\|r(x,v)-r(u,v)\|.$$

These sets are closed because each $V_v$ is a supremum of continuous functions. They cover $I$: take $n$ bounding the norms of the three winning linear parts at $x$, and evaluate those same rows at $u$. On each closed piece both directions of the estimate apply, giving continuity of all three values and hence of $G$. Intersect each piece with $G=0$, or with the closed thresholds $G\ge1/(k+1)$. This proves necessity without any regularity hypothesis on report choices. [Lean: `patch_closed` through `Sequence.pos_sigma`](Universal/Classify.lean).

## Sufficiency: price the bulk and the rim

**Bulk.** Put $d(p)=z-x^2$, $t(p)=d(p)/(2-y)$, so $0\le t(p)\le1$. For $q=(u,v,w)$ with $t=t(q)$ use the affine row

$$A_q(p)=(3-2t)(2ux-u^2)+2wz-w^2+2tz-t^2(2-y).$$

On a collapsed rim segment $t=0$, so the row is independent of the representative chosen. Direct subtraction gives

$$A_p(p)-A_q(p)=(3-2t)(x-u)^2+(z-w)^2+(2-y)(t(p)-t)^2.$$

Equality for distinct points forces them to lie on the same rim segment. This leaves exactly the within-segment distinctions to price.

**Rim.** Suppose both $S$ and $S^c$ are countable unions of closed sets. Enumerate these closed pieces together as $K_0,K_1,\ldots$, each lying entirely on one side. For $x\in I$ write $j(x)$ for the first index covering it. Prescribe the target values

$$H(x,y)=a_x+b_x y^2,\qquad a_x=1-2^{-j(x)},\qquad b_x=\mathbf1_S(x)\,2^{-j(x)}/4.$$

They lie in $[0,1]$ and are nondecreasing with rank at fixed $y$. Use all planes

$$B(p)=a+b(2vy-v^2)-R(z-2ux+u^2),\qquad a,b,u,v\in I,\quad R\ge0,$$

that satisfy $B(r(x,y))\le H(x,y)$ for all $x,y$. The zero plane qualifies. At $r(u,v)$ the plane with $a=a_u,b=b_u$ touches for some finite $R$. Indeed, the earlier ranks lie in a finite union of closed pieces missing $u$. Choose $R$ with $R(x-u)^2\ge1$ there. The plane then lies below the target there and on all later or equal ranks by the tangent inequality. Its value along its own segment is

$$B(r(u,y))=H(u,y)-b_u(y-v)^2.$$

At $d(p)>0$ a competitive plane has $R\le2/d(p)$ since $z-2ux+u^2=d(p)+(x-u)^2$. Thus the maximum is attained on a compact coefficient set cut out by closed inequalities. Choose such a maximizer in the bulk and the displayed tangent at each rim report, using $v=0$ on collapsed segments. This is weakly truthful and strict between different reports on the same segment. Adding $A$ makes it strict everywhere. [Lean: `Layers.suppress`, `ordered`](Universal/Strata.lean), [`smooth_gap`, `Layers.tangent`, `deep`, `strict`](Universal/Fusion.lean).

**Coarsenings.** For a closed $K\subset S$, split at $K$ instead of $S$. The construction applies since open subsets of $I$ are $F_\sigma$. Pull the score back along the coarser report map. It is weak for $S$, strict on every comparison distinguished by $K$. For a given move, $K=\varnothing$ or one singleton suffices. A countable closed cover of $S$ gives a countable sequence of such scores. [Lean: `local_price`, `sequence_iff`, `strict_iff`](Universal/Classify.lean).
