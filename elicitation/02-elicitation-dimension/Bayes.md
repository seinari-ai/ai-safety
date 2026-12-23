# Bayes risks: an exact rank and a counterexample

We use the [one-observation affine model](PROOF.md#1-model-and-rank-invariant). Let $U$ be a nonempty open convex chart. We give a short rank proof of the cost of an optimal expected score, then address a conjecture of Frongillo and Kash about when a property can reveal its own Bayes risk.

## 1. Intrinsic line rank

Suppose $G$ has an atlas whose spaces $K_x$ contain every $v$ for which $G(x+tv)=G(x)$ for all sufficiently small $|t|$. Each $v\in K_x$ in turn has that constancy. Thus the set of locally constant directions is linear, and the dimension formula reduces to

$$e_U(G)=\max_{x\in U}\operatorname{codim}K_x.$$

Indeed this atlas gives the upper bound by Theorem 1. Every other local atlas at $x$ has directions contained in $K_x$, giving a germ lower bound. At a point attaining the maximum the germ therefore attains the global cost, so Theorem 2 gives additivity against every factor. [Lean: `Atlas.complete_iff`, `complete_germ`, `complete_pair`](Rewards.lean).

Let $R$ be any elicitable identifiable report, with expected scores $S_r(x)=a_r x+b_r$, identification equations $V_r x+c_r=0$, and optimal expected score $f(x)=S_{R(x)}(x)$. The minimum expected loss for the negative score is $-f$. Then

$$e_U(-f)=e_U(f)=\max_{x\in U}\operatorname{rank}\begin{bmatrix} V_{R(x)}\\ a_{R(x)}\end{bmatrix}.$$

*Proof.* The convex potential $\exp f$ has midpoint equality exactly at pairs with midpoint equality for $f$ and equal endpoint values, by strict increase and strict convexity of the exponential. Equivalently the two points share the report and the active score value. The directions are exactly the kernels of the stacked matrices. Every short line of constant value has midpoint equality for $\exp f$ on a short segment and hence belongs to this kernel. Apply the preceding formula. Negating a target preserves its level sets. ∎

This accounts for ranks that vary with the report and for redundant equations. If all $V_r$ have rank $k$, the answer is $k+1$ precisely when the score changes along some report fiber, recovering the usual criterion of [Frongillo–Kash, Corollary 7](https://arxiv.org/pdf/1506.07212v3#page=18). A direct corollary is the exact cost of the joint target $(R,f)$: the same atlas recovers both from a flat, while recovering $f$ already costs the displayed rank. [Lean: `Scheme.cash_iff`, `Scheme.reward_iff`, `Scheme.reward_pair`](Rewards.lean).

## 2. A report revealing its own Bayes risk

[Frongillo & Kash, *Elicitation Complexity of Statistical Properties*, v3 §6 p. 18](https://arxiv.org/pdf/1506.07212v3#page=18) conjecture that if some loss eliciting $\Gamma$ has Bayes risk $h\circ\Gamma$, then $\Gamma$ is an invertible link of an expectation. The following example refutes that implication even in the interior of a four-outcome simplex.

Take probabilities $(x,y,z,1-x-y-z)$, all positive, and set

$$u=y/x,\qquad t=z+y^2/x,\qquad \Gamma=(u,t).$$

Use the negative of the following score as loss, for reports $(a,b)\in\mathbb R^2$:

$$S_{a,b}(Y)=e^b\big(1+\mathbf 1_{Y=3}+2a\mathbf 1_{Y=2}-a^2\mathbf 1_{Y=1}-b\big).$$

The proof works on every nonempty open convex affine patch with $x>0$. The expectation is

$$e^b\big(1+t-b-x(a-u)^2\big)\le e^b(1+t-b)\le e^t.$$

Equality first requires $a=u$, then $b=t$, by strict convexity of the exponential. Thus the loss is smooth on all of $\mathbb R^2$, the two-coordinate report is elicited uniquely, and the Bayes risk is the function $h(a,b)=-e^b$ of the report. Its expected loss has positive definite Hessian $\operatorname{diag}(2xe^t, e^t)$ at the minimizer, though the pointwise loss $L((a,b),Y)=-S_{a,b}(Y)$ is not convex in $(a,b)$ (matching Frongillo–Kash's §6 conjecture, which imposes no convexity condition on $L$). Two affine equations identify it:

$$y-ax=0,\qquad z+ay-b=0.$$

The equations have rank two. In particular the report has exact cost two by the full-flat lower bound, and so does its Bayes risk. The report range has interior: keep $x$ fixed and invert by $y=ux$, $z=t-u^2x$.

The fiber direction at $u$ is $(1,u,-u^2)$. A linear expectation followed by an injective change of coordinates has one fixed kernel. If the fibers agreed on any open patch, the direction at one point would be in this kernel and would therefore preserve $y/x$ locally at every point. This forces the same $u$ at every point, contradicting variation in $y$. The argument excludes an expectation of **any** dimension with an invertible link. [Lean: `Cone.eqs`, `truth`, `link`, `turns`, `cost_eq`, `risk_cost_eq`](Cone.lean).

The example uses a familiar construction. First elicit $u$ from the raw score $z+2ay-a^2x$, whose optimal value is $t$. Then jointly elicit $u$ and that value by the general score transformation of [Frongillo–Kash, Theorem 1](https://arxiv.org/pdf/1506.07212v3#page=5). The second step puts the new Bayes risk on an existing report coordinate and retains the varying fiber directions of the first step. The point of the example is the implication for their §6 conjecture.

## 3. Quantile and expected shortfall

For a fixed $0<\alpha<1$ use the lower-tail convention. On $0<u<r$, $u<\alpha$, $r-u<1-\alpha$, consider

$$P_{r,u}=(\alpha-u)\delta_0+r\,\mathrm{Unif}[0,1]+(1-\alpha+u-r)\delta_1.$$

The affine coordinates are observable: $r=P(0<Y<1)$, $u=\alpha-P(Y=0)$. The CDF on $[0,1)$ is $\alpha-u+rz$, so the $\alpha$-quantile is $q=u/r$. For $0\le z\le 1$,

$$z-\frac1\alpha\mathbb E[(z-Y)_+]=\frac{uz-rz^2/2}{\alpha}=\frac{u^2}{2\alpha r}-\frac{(u-rz)^2}{2\alpha r}.$$

The expression is increasing below zero and decreasing above one. Consequently $q$ is its unique maximizer and the optimal value, the mean of the lowest $\alpha$ fraction, is $u^2/(2\alpha r)$. Equivalently this follows by integrating $y$ against $P$ up to $q$. With a loss-tail convention one changes sign or reflects the outcome.

The ratio costs one. The active score slope and the equation $u-rq=0$ have independent rows since $q>0$, so by §1 the value and the pair both cost two. Equivalently the identity $(u+tb)^2r=u^2(r+ta)$ on an interval forces $b=0$ and then $a=0$. Thus these costs hold on every nonempty open convex subchart and every germ. [Lean: `Risk.quantile`, `expected_shortfall`, `dimensions`](Risk.lean) use the displayed CDF and the integrated objective, with the direct line argument.

This is a small witnessing family for the familiar lower bound. On a larger class containing it, assume finite first moment and a unique quantile $q$ satisfying $P(Y\le z)=\alpha$ exactly at $z=q$, with $P(Y\le z)<\alpha$ below and $>\alpha$ above. The same expected threshold score is uniquely maximized at $q$ by integration of the CDF, and $\mathbf 1_{Y\le q}-\alpha$ identifies it. To report the pair use the transformation in §2 with the raw threshold score and one further equation equating that score's expectation to the claimed tail mean. This gives the upper bound two on such classes. The hypotheses on the crossing matter, since an atom straddling the level need not satisfy the equality equation.
