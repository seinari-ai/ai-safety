# Polynomial elicitation dimension and direct sums

[Main proof](PROOF.md) · [Polynomial rigidity](Polynomials.md) · [Bayes risks](Bayes.md) · [Prior work](LITERATURE.md) · [Lean audit](Audit.lean)

How many real numbers must a forecaster report to minimize one expected loss and reveal a statistic? We answer [COLT 2016, Question 3](https://proceedings.mlr.press/v49/frongillo16.pdf#page=3) for every polynomial map on a finite-dimensional affine chart. The answer is the number of independent **linear** observations needed to evaluate it. Even a nonlinear intermediate report with arbitrary labels, score and link needs that many coordinates if it is identifiable.

**Model.** For a nonempty open convex chart $U\subseteq\mathbb R^n$ write $e_U(G)$ for the minimum dimension of an identifiable, uniquely elicited report determining $G$. One observation supplies the expected score and identification equations, affine in the law. A $k$-coordinate report has $k$ scalar equations. Constants cost zero. Write $g_x(G)$ for the minimum over neighborhoods of $x$. Products below are Cartesian products of affine coordinates, realizable by observing a tagged sample from one of two experiments with fixed positive mixing weights. Arbitrary scores on a draw from a product law would allow interaction terms.

## Main results

1. **Every polynomial map.** For $P=(P_i)_i$,

   $$e_U(P)=g_x(P)=\dim\operatorname{span}\{DP_i(z):z\in U,\ i\},\qquad x\in U.$$

   Stack the coefficient vectors of the polynomial gradients and take matrix rank. A scalar statistic can need all $n$ coordinates: $\det$ on $m\times m$ matrices costs $m^2$. Every optimal report factors through the quotient by the common null space, and its fibers coincide with the quotient fibers on an open dense subset. [Proof](Polynomials.md) · [`polynomial_cost`, `polynomial_germ`, `optimal_kernel`](Polynomial.lean). The [moment transfer theorem](Moments.lean) extends the result to polynomials of finitely many expectations on any convex class of laws, using intrinsic coordinates of its moment image.

2. **Direct sums.** For arbitrary targets $G,H$ and every $(x,y)\in U\times V$,

   $$g_{(x,y)}(G\oplus H)=g_x(G)+g_y(H),$$
   $$g_x(G)+e_V(H)\le e_{U\times V}(G\oplus H)\le e_U(G)+e_V(H).$$

   Hence global costs add if either target attains its cost at one germ. In particular every polynomial adds its full rank against **any** other target. The proof minimizes a joint convex potential over a transverse slice, charging the entire dimension of the eliminated block. [Proof](PROOF.md#3-direct-sums) · [`mixed_lower`, `germ_pair`, `cost_pair`](Products.lean).

3. **Moving observations.** For $(M(z)y,z)$ the cost is the selector dimension plus the joint rank of all measurement rows, provided every open selector patch gives the same row span. The matrix can vary discontinuously. In particular $(x_i+z_i y_i,z_i)_{i=1}^m$ costs $3m$ on every open chart, although each fiber has codimension $2m$. Nearby levels prevent sharing the missing $m$ coordinates. On bounded finite-outcome charts the linear upper bounds in results 1 and 3 also give equality in the regular classes between bounded linear observations and identifiable reports. [Proof](PROOF.md#4-moving-observations-without-regularity) · [`moving_cost`](Moving.lean) · [`twist_cost`, `twist_pair`](Applications.lean).

4. **A Bayes-risk conjecture fails on four outcomes.** Frongillo and Kash [v3, §6, p. 18](https://arxiv.org/pdf/1506.07212v3#page=18) conjectured that a report revealing the Bayes risk of an eliciting loss must be an invertible link of an expectation. For probabilities $(x,y,z,1-x-y-z)$ the report $(y/x,z+y^2/x)$ has cost two and a smooth eliciting loss with optimal value $-\exp(z+y^2/x)$. Its fiber direction changes on every open patch, excluding any such link. [Proof and loss](Bayes.md#2-a-report-revealing-its-own-bayes-risk) · [`truth`, `link`, `turns`, `cost_eq`, `risk_cost_eq`](Cone.lean).

The general [equality-flat invariant](PROOF.md#1-model-and-rank-invariant) minimizes the largest flat codimension over convex potentials compatible with the target. It gives an exact stacked-row rank for [Bayes risks](Rewards.lean). Other consequences include [variance and covariance](Classical.lean) at dimensions two and three, [polynomials of ratios](Perspective.lean) with one shared positive denominator, and [quantile, expected shortfall and the pair](Risk.lean) at dimensions one, two and two on the stated mixture chart. The [priority review](LITERATURE.md) distinguishes these examples from the general results and credits Jia for central and standardized moments and the dual-graph method.

**Scope.** For two targets both having strict gaps between global cost and maximum germ cost, the mixed bound limits possible savings but leaves the general global equality question open. The theorems start from affine expected scores and equations. The proofs explain their realization on finite outcomes and how to transfer a germ bound to larger distribution classes. The polynomial proof also applies to a nonpolynomial target determined by polynomials that are constant along every constant line of the target.

## Verification

From this directory run `./verify.sh /path/to/built/mathlib/workspace`. Use Lean **4.33.0**, Mathlib for that toolchain, `elan`, Git, Bash and GNU Make. The script builds in a temporary directory under `${TMPDIR:-/tmp}`, leaving the workspace untouched. It fetches four source modules from the [Lean 4.33 version of Lyu and Li’s Brouwer proof](https://github.com/math-xmum/Brouwer/tree/f9dc162170e8711f78059a87edcd38ffc44a1bfb) and compiles those and all 27 local modules with `--trust=0`.

[Audit.lean](Audit.lean) prints the axiom dependencies of 68 statements. The clean run gives `[propext, Classical.choice, Quot.sound]` for all 68. The Lean definitions are `EDim.Scheme`, `EDim.Atlas`, `EDim.cost` and `EDim.germ`. The proofs include the $C^1$ characteristic lemma for nonconvex Hamiltonians and the polynomial coefficient induction. The application notes translate the chart theorems to probability notation; `Risk.lean` starts with the explicit CDF and integrated threshold objective.
