# Smoothness, uniqueness and the dimension of regret transfer

## 1. Setup and conclusions

Let $Y$ be finite. An experiment is a nonempty indexed family of nonnegative weight vectors $p_i$ on $Y$, with allowed actions $\Gamma_i\subseteq A$. Indexing permits repeated laws with different constraints. A surrogate is a family of finite convex functions $L_y:E\to\mathbb R$ and an arbitrary link $\psi:E\to A$. Unless stated otherwise, $E$ is an entire finite-dimensional Euclidean space. Write

$$R_p(u)=\sum_y p_y L_y(u),\qquad H_p=\inf_u R_p(u),\qquad e_p(u)=R_p(u)-H_p.$$

Require $H_{p_i}>-\infty$. **Calibration** is a positive gap above $H_{p_i}$ on reports decoding outside $\Gamma_i$, separately at each $i$. Equivalently there is a report and an $\epsilon_i>0$ by which it beats every incorrect report. **Attained indirect elicitation** requires a minimizer at every law and a correct link on all minimizers. **Transfer** with penalty $D$ and coefficient $c>0$ means

$$e_{p_i}(u)\ge cD(i,\psi(u))\quad\text{for every }i,u.\tag{1}$$

Lean's `Transfer` quantifies over all lower bounds of the risk in place of $H_p$; the two formulations agree. For a finite loss matrix $T$, take $\Delta(p,a)=p\cdot T_a-\min_b p\cdot T_b$. Then $D=\Delta$ gives linear transfer and $D=\Delta^2$ gives square-root transfer. Either yields calibration for finite actions and $\Gamma=\{\Delta=0\}$. The gap from (1) is uniform in $i$ after scaling by $D$. For normalized laws and measurable rules the bounds integrate immediately, using Cauchy–Schwarz for the root bound. The Lean results are conditional; they impose no measurable-selection or hypothesis-class assumptions.

A **dimension** is the least $\dim E$ admitting the stated combination, with value $+\infty$ if infeasible. Smooth means differentiable with globally Lipschitz derivative; strict and strong convexity apply to every outcome section. Strong convexity of modulus $\mu$ means $L_y-\mu\|\cdot\|^2/2$ is convex. A finite polyhedral loss is a finite maximum of affine functions per section, defined on all of $E$. A common finite index for the pieces costs nothing by duplication. For qualitative results the smoothness bound, modulus and transfer coefficient may vary across constructions.

The main distinction is between the cost of smoothing **an existing loss**, of insisting that optima be **unique**, and of making small errors **uniformly cheap to decode**:

1. Every finite polyhedral loss can be smoothed in the same dimension with a single rounding map and arbitrarily small multiplicative loss in every transfer guarantee (§2).
2. For every nontrivial finite decision problem on the full simplex, strict convexity costs exactly one coordinate for linear transfer, with or without smoothness. Every such strict surrogate fails to attain at **every law**. Strong convexity imposes a square-root floor without differentiability (§3).
3. On the full simplex, every ordinal quantile on $K\ge2$ labels has smooth linear dimension $1$, strict calibration dimension $\min(2,K-1)$, strict linear dimension $2$, and strong calibration and strong root dimensions $K-1$. A single attained endpoint suffices for the last lower bound under uniqueness (§4).
4. On an explicit restricted family of laws, smooth root dimension $1$ coexists with convex linear dimension $K$ and polyhedral calibration dimension $K$. The rate lower bound works on arbitrary convex report domains (§§5–6).
5. Affine supports and a quadratic interpolation test characterize existence in fixed dimension, including prescribed rates. Finitely many laws force the qualitative hierarchies to collapse (§7).

The theorem names below are relative to `SmoothRates`. The affine duality, calibration cuts and portfolio primitives are imported from [ConvexReports](../../elicitation/06-convex-surrogate-complexity/PROOF_NOTE.md). [`Ordinal.dimensions` and `Shells.dimensions`](SmoothRates/Results.lean) package seven of the central comparisons as `IsLeast` statements on one common class of Euclidean candidates. The individual lower and upper theorems give the additional conclusions with weaker hypotheses.

## 2. Smoothing every finite panel loss without changing dimension

**Theorem 1** ([`Polyhedral.smooth`](SmoothRates/Polyhedral.lean)). Suppose $L_y=\max_j D_{jy}$ for finitely many affine panels $D_j$. Fix $0<\alpha<1$. There exist $M_0>0$ and **one** map $r:E\to E$ such that for every $M\ge M_0$, the sectionwise Moreau envelopes

$$K_y(x)=\inf_h\{L_y(x+h)+M\|h\|^2\}$$

are convex and $2M$-smooth. For every nonnegative $p$ with finite $H^L_p$, $H^K_p$ is finite and

$$e^K_p(x)\ge\alpha e^L_p(r(x))\quad\text{for all }x.\tag{2}$$

Thus $\psi\circ r$ preserves calibration and takes any coefficient $c$ in (1) to $\alpha c$ (`Dominates.calibration`, `Dominates.transfer`). The map is independent of the experiment, target, link, penalty and $M\ge M_0$. In particular, requiring a globally Lipschitz gradient, hence also $C^1$, cannot raise the dimension above that of a finite polyhedral solution. This comparison uses freely chosen smoothness constants. It neither fixes $M$ in advance nor requires the old link to work unchanged.

**Proof.** Additive uniform approximation is insufficient: conditional gaps may converge to zero. Instead round all affine slacks simultaneously. For any finite system $Au+c\le s$, fix $\alpha$ as above. There exists $\delta>0$ independent of the feasible right side $s$ such that some $r$ satisfies

$$\alpha(Ar+c)\le(s-\delta\mathbf 1)_+.$$

Indeed the cone $\{b:\exists u, Au\le b\}$ has a finite description $g(b)\ge0$ by scalar elimination, and each defining linear functional $g$ is nonnegative on the nonnegative orthant. For $g(c)>0$ choose $\delta$ at most $(1-\alpha)g(c)/(g(\mathbf1)+1)$ simultaneously; other rows impose nothing. If $s$ is feasible then $g(s)\ge g(c)$, so $g((s-\delta\mathbf1)_+)\ge\alpha g(c)$ in both cases. See [`Projection.round`](SmoothRates/Projection.lean).

Use rows $D_{ky}-D_{jy}$ and right sides $s_{yj}(x)=L_y(x)-D_{jy}(x)$ repeated over $k$. Choose $r=r(x)$ from the preceding conclusion. For a positive common slope bound $B$ and $\rho=\delta/(2B)$,

$$\alpha s_{yj}(r)\le(s_{yj}(x)-\delta)_+\le s_{yj}(x+h)\qquad (\|h\|\le\rho).$$

Expanding each affine piece gives the decisive comparison, for **every** competitor $v$ and outcome $y$:

$$L_y(x+\alpha(v-r)+h)\le L_y(x+h)+\alpha(L_y(v)-L_y(r)).\tag{3}$$

See [`Polyhedral.shrink`, `robust`](SmoothRates/Round.lean). For $M\ge B/\rho$, displacements bigger than $\rho$ cannot improve on $h=0$. Add $M\|h\|^2$ and infimize (3). The result bounds $K_y(x+\alpha(v-r))$ above by $K_y(x)+\alpha(L_y(v)-L_y(r))$. **All sections use the same competing report** although their proximal displacements can differ. Sum and infimize over $v$ to get (2). The inequality $L_y-B^2/(4M)\le K_y\le L_y$ supplies finiteness. [`Polyhedral.formula`, `window`, `comparison`](SmoothRates/Moreau.lean) derive the envelope from the quadratic construction in §7 by lowering each affine piece of slope $g$ by $\|g\|^2/(4M)$ first. This proves smoothness and the displayed infimum formula without a proximal selection assumption. ∎

## 3. What strict convexity buys and costs

Throughout this section $Y,A$ are finite and nonempty, the experiment is the **full probability simplex**, and no action is optimal at every law (`Switches`). Duplicate rows are allowed. Take $D=\Delta$, or more generally any penalty dominating all pairwise differences $p\cdot(T_a-T_b)$ (`Beats`).

**Theorem 2** ([`Model.plus_one`, `smooth_plus_one`](SmoothRates/Strict.lean); [`nowhere`, `drop`, `drop_smooth`](SmoothRates/Quotient.lean)). For each $n\ge0$ and fixed coefficient $c>0$ there is a strictly convex solution to (1) in dimension $n+1$ iff there is a convex solution in dimension $n$. The equivalence holds again with global smoothness required on both sides. A strict solution to (1) has no attained risk at any law. Thus for linear transfer strictness adds exactly one coordinate; requiring any attainment precludes it. In dimension zero a single report always attains, so there is no missing base case.

**Proof, lower direction.** There is a full-support law $p$ at which every action $a$ has a competitor $b$ with a distinct loss row and weakly smaller risk. Otherwise the sets on which each distinct row uniquely wins would partition the connected open simplex into disjoint open cells. A universal winner on the interior extends to the closed simplex by continuity. At this $p$, for each $a$ we may choose $b$ as above and a law $q$ with $d=q\cdot(T_a-T_b)>0$: if $a$ were weakly better everywhere, equality at full support would force identical rows.

Suppose $x$ were the unique minimizer at $p$. Put $a=\psi(x)$ and $p_t=(1-t)p+tq$. For small $t$ there is a minimizer $v_t$ as close as desired to $x$. To see this, minimize on a small closed ball about $x$; the sphere has a strict risk gap by compactness, which persists for nearby laws. An interior minimum is global by convexity. Then

$$ctd\le e_{p_t}(x)\le t(R_q(x)-R_q(v_t)),$$

contradicting continuity as the ball shrinks. This proof works for a single unique optimum and uses no differentiability or continuity of the link ([`Single.localize`](SmoothRates/Unique.lean), [`boundary`, `ties`, `no_unique`](SmoothRates/Tie.lean)).

Under strictness the minimum at $p$ must therefore be unattained. A closed convex sublevel through zero contains a ray $td$, $\|d\|=1$, for $t\ge0$: otherwise compactness of the sphere gives a radius on which the risk strictly exceeds its value at zero, forcing an interior minimizer. Vertex risks are bounded below. Since $p$ has full support, every section is bounded above along the ray. Every affine minorant thus has slope nonpositive along $d$; supporting at $x+td$ gives $L_y(x+td)\le L_y(x)$ everywhere. This reasoning gives the same conclusion for supported outcomes at any nonattained law ([`escape_support`](SmoothRates/Escape.lean)). All laws now share a nonincreasing direction. An attained risk would have two minimizers, contradicting strictness.

Choose a complementary hyperplane $V$ and put $K_y(u)=\lim_{t\to\infty}L_y(u+td)$ on $V$. The finite limit is convex. Its risk infimum agrees with the old one because every report lies on a parallel line and the limiting risk is the infimum along that line. At each $u$ choose an action occurring arbitrarily far out on the line, using finiteness of $A$. This one action works for every law by passage to the limit in (1). For a $2M$-smooth original model, the convex complements $M\|u\|^2-L_y(u+td)$ pass to the limit too; the same gradient bound follows from §7. See [`Recedes.transfer`, `transversal`](SmoothRates/Limit.lean). This proves the dimension drop, preserving $c$.

**Upper direction.** Lift any convex model by replacing each section by

$$\widetilde L_y(u,t)=L_y(u)+\sqrt{1+\|u\|^2+t^2}-t.$$

The added function is strictly convex with a 1-Lipschitz gradient. It is positive, with infimum zero over $t$ for each fixed $u$. The risk infimum is unchanged and the link ignores $t$. This preserves $c$ and increases a gradient bound by at most one ([`Bump`](SmoothRates/Bump.lean), `Bump.lift_transfer`, `Bump.lift_smooth`). ∎

**Theorem 3** ([`root_floor`](SmoothRates/Power.lean), [`no_strong`](SmoothRates/Quotient.lean)). If every section is $\mu$-strongly convex for a common $\mu>0$, then for every link there exist **one report** $x$ and $k,\epsilon_0>0$ such that for every $0<\epsilon\le\epsilon_0$ a law $r$ satisfies

$$e_r(x)\le\epsilon,\qquad D(r,\psi(x))\ge k\sqrt{\epsilon}.$$

In particular, even a nonsmooth strongly convex model cannot give $o(\sqrt\epsilon)$ uniform transfer, and strong convexity rules out linear transfer directly at every finite dimension (`Quotient.no_strong`). This statement uses no consistency premise.

**Proof.** Use the same $p,q,d$ as above with $x$ the minimizer at $p$, which exists by quadratic coercivity. The midpoint inequality gives $R_p(u)-R_p(x)\ge\mu\|u-x\|^2/4$. Choose an affine support at $x$ of $R_q$ with slope $g$. For $0\le t\le1/2$, the improvement over $x$ at $p_t$ is at most

$$\sup_{s\ge0}\{t\|g\|s-\mu s^2/8\}\le B t^2,\qquad B=(2\|g\|^2+1)/\mu.$$

The target gap is at least $td$. Take $t=\sqrt{\epsilon/B}$ for $\epsilon\le B/4$. See `growth`, `quadratic_path` and [`strong_min`](SmoothRates/Strong.lean). ∎

## 4. Ordinal quantiles: a support flag through the simplex

Let $Y=A=\{0,\ldots,n\}$, $n=K-1\ge1$, $0<\tau<1$. The target loss is pinball $T_y(a)=\max\{(1-\tau)(a-y),\tau(y-a)\}$. Its forward risk difference is $F_p(k)-\tau$, where $F_p$ is the CDF. Hence all integer quantiles satisfying $F_p(a-1)\le\tau\le F_p(a)$ are correct, with $F_p(-1)=0$. This includes the median/absolute-error problem after rescaling.

**Theorem 4** ([`Ordinal.lower`](SmoothRates/Ordinal.lean), [`one_endpoint`, `single_lower`, `strict_fast_lower`, `strict_fast_upper`](SmoothRates/OrdinalStrict.lean), [`strong_lower`, `sharp`](SmoothRates/Strong.lean)). On the full simplex:

- Polyhedral and smooth convex calibration and linear dimensions are 1.
- If every attained optimum is unique (`Single`), calibration costs at least $\min(2,n)$; strict smooth constructions attain it. With attainment at $\delta_0$ **or** $\delta_n$, or at $p_0=\tau\delta_0+(1-\tau)\delta_n$, the minimum becomes $n$.
- Strict linear dimension is 2, even imposing smoothness. Strong calibration and strong root dimension are $n$, even imposing smoothness. Theorem 3 makes the root rate sharp.

**Proof of the flag bound.** Write $C(u)=\{q:u\text{ minimizes }R_q\}$. Three observations explain how one can get a large lower bound even when every individual threshold looks one-dimensional.

1. If a face $\{q:q_y=0\}$ misses $C(u)$, it misses all nearby fibers. The graph of optimality is closed by continuity of risk, and the face is compact (`Single.persistent`). Near an attained unique minimum the ball argument of §3 gives nearby minimizers. At a minimum, calibration forces a neighborhood of the report to decode correctly for that law (`Single.near`, `stable`).
2. **Two laws in a common fiber have identical quantile sets.** For any quantile $a$ of the first law, mix an arbitrarily small positive amount of $\delta_a$ into it. Now $a$ is uniquely correct. A nearby minimizer must decode to $a$ and still be correct for the second law. Exchange the two laws to obtain equality (`Ordinal.refine_tie`, `same`).
3. If a nonempty fiber misses every proper face, $\dim E\ge |Y|-1$. At $p$ in that fiber take a balanced supporting panel as in §5. The full-support minimizer touches every component plane. Every law with the same zero price shares the minimizer. If price together with total mass had a nonzero kernel vector, moving along it until one coordinate vanishes would give a law on a proper face of the simplex in the same fiber (`Single.interior`).

For $0\le k\le n$, let $S_k$ consist of laws with $F_p(i)<\tau$ for $i<k$ and $F_p(i)=\tau$ for $k\le i<n$. Their quantile set is $[k,n]\cap\mathbb Z$, which forces positive mass at $k$ for any law with that same set. Mixing a small amount of $\tau\delta_{k+1}+(1-\tau)\delta_n$ into a law in $S_k$ places it in $S_{k+1}$. Start at $p_0\in S_0$. The first two observations let us choose successively closer reports in the next stratum, retaining every previously excluded zero-mass face and excluding the next one. At the end apply observation 3. In general this argument works for any strata $S_k\subseteq\overline{S_{k+1}}$ forcing sets of positive coordinates whose union covers $Y$, with one attained start ([`Single.flag`](SmoothRates/Flags.lean)).

If $p_0$ fails to attain, §3 supplies a common nonincreasing direction for the two endpoint sections. Attainment at either endpoint contradicts uniqueness. In dimension one the two endpoint sublevels witnessing calibration must overlap: along that direction take the later of their witness reports. Their correct action sets are disjoint. Dimension zero also fails. These are [`attained_on_support`, `nonattained_face`](SmoothRates/Endpoints.lean). Hence $\min(2,n)$ without an attainment requirement.

**Matching constructions.** Real pinball is affine between consecutive integers and improves by clipping outside $[0,n]$. Rounding to the nearer endpoint retains at least half the decoded gap in the real loss. Theorem 1 gives a smooth scalar model with $c=\alpha/2$; Theorem 2 lifts this to two strict coordinates with the same bound and rules out one for strict linear transfer. A constant report cannot be correct at both vertices ([`Ordinal.scalar`, `scalar_smooth`](SmoothRates/Pinball.lean)). For $n$ coordinates use squared loss on the feature vector $(T_y(i)-T_y(n))_{i<n}$. Its mean gives exact relative action costs. Append a zero and take the least estimated cost. A report error of norm $s$ costs at most $2s$ in target regret, and surrogate excess is exactly $s^2$. This is a 2-strongly convex, 2-smooth model with coefficient $1/4$ for $D=\Delta^2$. It attains everywhere and supplies the scalar strict calibration upper bound when $n=1$. ∎

## 5. A tangent test for dimension at a specified rate

Let $p$ be strictly positive, possibly **outside** the experiment, with finite surrogate risk infimum. A direction $x$ *excludes* a set of actions $B$ recurrently if for arbitrarily large $w>0$ there are laws with $wp_i=wp+x$ where every action in $B$ is incorrect. For *priced exclusion*, replace incorrectness by the requirement $wD(i,a)\ge m$ for every $a\in B$, for a common $m>0$ at arbitrarily large inverse scales. Exclusion of the empty set asks for recurrence alone. Inverse scales on different directions need not coincide.

**Theorem 5** ([`Tangent.rank`, `clash`](SmoothRates/Tangent.lean)). Let the report domain be any nonempty convex subset of a finite-dimensional normed space $E$, with real convex sections there. Suppose (1) holds. There is one linear map $G:\mathbb R^Y\to E^*$ such that $Gp=0$ and $Gx\ne Gz$ whenever

- $x$ has priced exclusion of $B$ and $z$ of $A\setminus B$;
- $-x$ recurs.

In particular, if $T:V\to\mathbb R^Y$ is linear and every $Tv$ for $v\ne0$ is $x-z$ of this form, then $\dim E\ge\dim V$. This includes nonclosed report domains and unattained infima.

**Proof.** Take an affine supporting panel $D_y(u)=b_y+g_y(u)\le L_y(u)$ with $Gp=0$ and $b\cdot p=H_p$, where $Gq=\sum_y q_y g_y$ (imported [`Domain.support`](../../elicitation/06-convex-surrogate-complexity/ConvexReports/Domain.lean)). It is important that the panel comes from the center, rather than from any of the recurrent samples. Write

$$C_x(w,u)=R_{wp+x}(u)-b\cdot(wp+x),\qquad S_x=\{s:\exists w\in\mathbb R,\ \forall u,\ C_x(w,u)\ge s\}.$$

If $Gx=Gz$, for each fixed $w$ and all sufficiently large $v$,

$$C_x(w,u)\le C_z(v,u)\quad\text{simultaneously for all }u.\tag{4}$$

Indeed $(v-w)p+z-x$ is nonnegative by strict positivity of $p$, and its price is zero, so the supporting inequalities sum to (4). Recurrence and finiteness give elements of $S_x,S_{-x}$. Their elementwise sums are nonpositive: add the two cost bounds and take an approximate minimizing sequence at $p$, since $C_x(w,u)+C_{-x}(r,u)=(w+r)e_p(u)$. Thus $\sup S_x$ is real.

For $s\in S_x$, (4) moves its bound to a recurrent sample on $z$. Transfer improves the lower bound there by $cm_z$ on reports decoding in $A\setminus B$, where $m_z$ is its priced exclusion constant. Apply (4) back to $x$ at all sufficiently large scales. On the other reports apply the same reasoning with $x$ in place of $z$. We conclude $s+c\min(m_x,m_z)\in S_x$ for every $s\in S_x$, a contradiction. Thus $G\circ T$ is injective. ∎

**Theorem 6** ([`Tangent.list_rank`](SmoothRates/PolyRank.lean)). Suppose instead that a convex full-space loss is calibrated, and some finite list of reports includes a minimizer at each promised law. Ordinary recurrent exclusions on $x,z$ suffice for the same dimension bound, without $-x$ or a transfer premise.

**Proof.** By finiteness one report $u$ wins arbitrarily far along the inverse scales on $x$. It minimizes at $p$ by comparison with each fixed competing report, and $\psi(u)\notin B$. Thus $C_x(w,u)$ is constant in $w$. For equal prices, (4) in both directions implies that $u$ minimizes on $z$ at every sufficiently large inverse scale: sandwich its cost there above by its constant cost on $x$ and every competitor's cost there below by that same value. Recurrence on $z$ contradicts calibration. See `repeat_winner` and `persists`.

For finite polyhedral sections and positive laws a finite list always exists when the risks are bounded below ([`Polyhedral.list`](SmoothRates/Fan.lean)). To obtain attainment, apply §2's slack rounding to the differences between every piece and the balanced support panel. Approximate optimality makes every difference small since every weight is positive. Rounding makes every difference nonpositive. To obtain a finite list, choose one report for each realized set of active pieces across the sections. Optimality propagates to another report with the same active pieces: the line segment toward that report extends a little behind the optimum in the same affine pieces, so a strict increase along the segment would contradict optimality at its start. ∎

## 6. The same task needs one smooth output or $K$, depending on the rate

Take $K\ge1$ binary questions indexed by $J$, with distinguished question $j$. An outcome reveals one question $i$ chosen uniformly and a sign $b\in\{-1,1\}$ of mean $x_i$ given $i$. Predict all $K$ signs, paying one for a wrong sign at the observed question. For calculations use unnormalized weights $P_x(i,b)=1+bx_i$ of total mass $2K$. Write $a(x)_i=1$ for $x_i>0$ and $-1$ otherwise. Let

$$D(x,a)=\sum_{i:a_i\ne a(x)_i}|x_i|.$$

The unnormalized target excess is $2D$; normalized target excess is $\Delta=D/K$. Both choices at a zero bias cost the same. There is no auxiliary outcome.

**The promise.** Assign each pair (sign vector $a$, natural number $n$) a distinct positive integer $N(a,n)$ tending to infinity with $n$ (Lean uses the natural pairing function plus one). Set $r_{a,n}=8^{-N(a,n)}$. Require

$$0<|x_j|=\|x\|_\infty,\qquad r_{a(x),n}\le |x_j|\le 2r_{a(x),n}\quad\text{for some }n.$$

These are bands of positive thickness in bias space; every bias is at most $1/4$ in magnitude, so every law has full support. The center $x=0$ is excluded. The decoder can read the entire answer from the scale of a single bias. It must resolve arbitrarily small bands; no bound on the complexity of the decoder is assumed. Restricting the laws this way is essential to this construction.

**Theorem 7.** For this experiment the minimum smooth strongly convex dimension for calibration or square-root transfer is **1**; the minimum convex and smooth convex dimensions for linear transfer are **$K$**; the minimum finite polyhedral dimension even for calibration is **$K$**. In particular the smooth-versus-polyhedral gap can be arbitrarily large in the reverse direction. The linear lower bound allows arbitrary nonempty convex report domains. The polyhedral calibration statement uses finite, full-space losses.

**Proof, upper bounds.** A scalar square loss with response $K b\,\mathbf1_{i=j}$ has optimal report $x_j$ and normalized excess $(u-x_j)^2$. Read the sign vector whose enlarged band $(r/2,3r)$ contains $|u|$, using any fixed output if none applies. The factor eight makes these enlarged bands disjoint. If $|u-x_j|<|x_j|/4$, the answer is correct. Otherwise $D\le K|x_j|\le4K|u-x_j|$. Thus $\Delta\le4\sqrt e$, or in the Lean normalization $e_{P_x}\ge D^2/(8K)$ ([`Shells.root_rate`, `regular`](SmoothRates/Scalar.lean)). Zero coordinates cannot handle both strict signs at $j$ (`Shells.calibration_positive`).

For $K$ reports use the section

$$L_{i,b}(u)=2+(u_i-1)_+^2+(-u_i-1)_+^2-bu_i.$$

It is nonnegative, convex and has Lipschitz derivative. Decode the coordinate signs. Replacing a wrong coordinate by the correct unit sign saves at least $2|x_i|$ in unnormalized risk. Hence $\Delta\le e$ ([`Shells.linear_smooth`, `linear_rate`](SmoothRates/Linear.lean)). The ordinary hinge $(1-bu_i)_+$ gives the same guarantee and is polyhedral ([`Shells.hinge_rate`, `poly_upper`](SmoothRates/ShellRank.lean)).

**Proof, lower bounds.** Let $T v(i,b)=b v_i$ and $p(i,b)=1$. Every direction $x$ in the cone $0<|x_j|=\|x\|_\infty$ recurs after rescaling to the prescribed radii. For a nonzero coordinate $i$, the inverse-scale penalty for getting its sign wrong is at least $|x_i|$. The opposite direction also recurs. Finite risk at the center follows by mixing one sample on each of two opposite rays. For each $v\ne0$, write $v=x-z$ with both directions in the cone and some strict coordinate signs opposite. If $v$ is supported on $j$, take $x=v/2,z=-v/2$. Otherwise take $x=t e_j+v/2,z=t e_j-v/2$ with $t=1+\sum_i|v_i|$; use a nonzero coordinate away from $j$. Apply Theorem 5 to $Tx,Tz$ for the linear bound and Theorem 6 for the polyhedral bound. See [`Shells.scaled`, `chord`, `center`, `lower`](SmoothRates/Shells.lean) and [`Shells.poly_lower`](SmoothRates/ShellRank.lean). ∎

The statement compares two specified exponents. It leaves intermediate powers open. For $K=2$ it gives an exact one-coordinate increase in the minimum dimension when moving from root to linear transfer. It makes no assertion about a full-simplex dimension gap between these two exponents.

## 7. Geometric characterization at prescribed curvature

Fix $0\le m<M$. Seek sections with strong convexity modulus $2m$ and gradient Lipschitz bound $2M$. The least $d$ passing the test below with $m=0$ and some finite $M>0$ is precisely smooth calibration dimension. Positive $m$ analogously tests simultaneous strong convexity and smoothness. The strict inequality $m<M$ is immaterial when bounds are free to vary. For fixed $m=M$ the jet inequality below forces each section to be $m\|x\|^2$ plus an affine function; the pairwise test stated here uses a positive denominator.

### 7.1. The interpolation ingredient

**Theorem 8** ([`window_iff`, `Interpolation.iff_loss`, `pairwise`](SmoothRates/Interpolation.lean)). Suppose one has a nonempty family of affine lower panels $D_{jy}(u)=b_{jy}+g_{jy}\cdot u$ and nonempty marked sites $s_i$ with upper heights $h_{iy}$. There exists a loss with the specified curvature, $D_{jy}\le L_y$ and $L_y(s_i)\le h_{iy}$, iff one can choose one vector $w_{jy}$ per panel and outcome and one vector $a_{iy}$ per mark and outcome satisfying the following conditions. Suppress $y$, put $C=M-m$ and

$$F_j(u)=D_j(u)+m\|u-w_j\|^2-m\|u\|^2,\qquad q_j=g_j-2mw_j.$$

For every $i,j$ require

$$F_j(a_i)+\frac{\|q_j\|^2}{4C}+C\|s_i-a_i\|^2\le h_i-m\|s_i\|^2.\tag{5}$$

The additional tests are quadratic in the new variables. The original certificate also has its own unknowns and combinatorial constraints.

**Proof.** The curvature condition is equivalent to the existence at every $x$ of a linear functional $g_x$ with

$$m\|z-x\|^2\le L(z)-L(x)-g_x(z-x)\le M\|z-x\|^2.$$

These inequalities identify the derivative. For the Lipschitz bound, combining one lower tangent and two upper estimates gives $(g_x-g_y)(v)\le M(\|x-y\|^2+\|v\|^2)$; rescale $v$ to length $\|x-y\|$ and use both signs. Conversely the Lipschitz bound gives an upper Taylor coefficient $2M$ by convexity. If $k$ is the infimal valid nonnegative coefficient, splitting at the midpoint gives coefficient $(k+M)/2$, hence $k\le M$. Subtracting $m\|\cdot\|^2$ gives the lower inequality. See [`Window.smooth`](SmoothRates/Geometry.lean), `Smooth.sharp` and [`Window.shift`, `sandwich`](SmoothRates/Quadratic.lean).

Each plane below $L$ can be raised to $D_j(u)+m\|u-w_j\|^2$: for positive $m$ minimize $L-D_j$ and use strong growth at its minimizer; for $m=0$ choose any center (`Window.lift_floor`). Subtract the common squared norm. The resulting function is convex, $2C$-smooth, and dominates every affine $F_j$. At any mark its upper Taylor paraboloid is a translated square $b+C\|u-a\|^2$. Such a square dominates $F_j$ iff $b\ge F_j(a)+\|q_j\|^2/(4C)$ by completing the square. These bounds together with the mark ceiling give (5).

Conversely, take the pointwise infimum of **all** translated squares of curvature $C$ dominating all $F_j$. It is finite, meets every mark by (5), and dominates the obstacles. Convexity follows because the set of admissible center-height pairs is convex: mix two centers and heights by evaluating each original square at the same displacement from its own center. Joint convexity of the square in report and center then passes to the infimum by approximation. Subtracting the infimum from $C\|u\|^2$ gives a supremum of affine functions, also convex. Affine supports of the function and its complement sum to the tangent of $C\|u\|^2$, giving the required jet bounds. Add $m\|u\|^2$ back. This argument is valid for infinite families, with no pairwise constraints between upper marks ([`Caps.interpolate`](SmoothRates/Envelope.lean)). ∎

### 7.2. Combining panels with decision constraints

**Theorem 9** ([`Programs.test_iff`, `calibration_iff`, `indirect_iff`, `rate_iff`](SmoothRates/Programs.lean)). For each law choose a lower risk bound $l_i$, a marked upper bound $h_i$ and a threshold $b_i$. Require

$$R_{p_i}(u)\ge l_i\ (\forall u),\qquad \exists s_i,\ R_{p_i}(s_i)\le h_i,\qquad R_{p_i}(u)\le b_i\Rightarrow\psi(u)\in\Gamma_i.$$

A model satisfying these conditions with the stated curvature exists exactly when the following geometric test passes in dimension $d$:

1. Choose marked sites $s_i$ and heights $h_{iy}$ with $\sum_y p_{iy}h_{iy}\le h_i$. Choose a book of affine panels, bounded above pointwise per outcome, below the marks. Include for each law a panel whose weighted slope vanishes and whose weighted intercept is at least $l_i$.
2. For every family $S$ of laws without a common allowed action and every closed ball of integer radius centered at zero, choose at most $d+1$ pairs $(i,D)$ of a law in $S$ and a book panel. Their halfspaces $\sum_y p_{iy}D_y(u)\le b_i$ must have empty intersection on that ball.
3. Impose (5) for the entire book and marks.

**Proof.** From a model, take all affine minorant panels. The weighted floor panels exist by convex duality, including at unattained infima. At each report a panel touches every section there. Consequently the offending halfspaces have empty intersection on the ball; compactness followed by Helly gives the stated witnesses. Theorem 8 supplies (5). In reverse, reconstruct a loss by Theorem 8. Floors and marks force the bounds. At each report the laws meeting their thresholds have a common action, since all their halfspaces contain this report and some integer ball contains it too. Choose such an action. This step reuses [`Portfolio.Separates` and `decode`](../../elicitation/06-convex-surrogate-complexity/ConvexReports/Atlas.lean).

- **Calibration:** existentially choose $l,h,b$ with $h_i<b_i$. For a calibrated model pick a threshold strictly between the witness risk and its gap to incorrect reports.
- **Attained indirect elicitation:** set $l=h=b$. Every mark then attains the optimum.
- **Transfer:** choose one $\beta_i$ per law. For every $\eta>0$ and $t\in\mathbb R$ make a copy with $(l,h,b)=(\beta_i,\beta_i+\eta,\beta_i+t)$ and allowed actions $\{a:cD(i,a)\le t\}$. The tests use a single decoder. The arbitrarily tight marks force $\beta_i=H_{p_i}$. Taking $t=e_{p_i}(u)$ gives (1); conversely (1) meets every threshold. No attainment, continuity of $D$, or finiteness of $A$ is needed. ∎

When every failure of a common action has a finite witness, in particular when $A$ or the law family is finite, there is a smaller calibration test ([`Interpolation.calibration_iff`](SmoothRates/Interpolation.lean)). Use the imported [`Design`](../../elicitation/06-convex-surrogate-complexity/ConvexReports/Calibration.lean): one marked point below threshold and one balanced floor panel per law, and cuts of at most $d+1$ laws such that every finite forbidden family contains a cut. For each cut, one probability mixture of those laws and one panel balanced at the mixture must have mixed intercept at least the mixture of thresholds. All panels must respect the marks. This excludes simultaneous **strict** subthreshold membership in the cut. Add (5) to precisely these panels. For finite laws the resulting test uses finitely many variables and inequalities. For infinite experiments the characterization can be infinite.

### 7.3. Finite laws

**Theorem 10** ([`finite_iff`, `finite_transfer`](SmoothRates/Finite.lean)). For finitely many nonnegative laws, existence of a calibrated convex loss on $E$ is equivalent to existence on the same space of a calibrated smooth strongly convex loss. If the actions are finite, every calibrated model transfers any finite penalty vanishing on correct actions with some positive uniform coefficient.

**Proof.** The finite design from the companion paper gives a finite polyhedral surrogate. Apply Theorem 1. Choose a calibrated witness $v_i$ with a gap $\epsilon_i>0$ at each law. Add $m\|u\|^2$ to each section, choosing positive $m$ at most $\epsilon_i/(1+\|p_i\|_1\|v_i\|^2)$ for all $i$. The increase at each mark leaves gap at least $m$, and other costs never decrease. For a finite action set, take a positive common lower bound of $\epsilon_i/(1+|D(i,a)|)$ over all pairs. This proves (1). ∎

## 8. Scope of the conclusions

The compact support flag uses the full simplex, the strict quotient uses its vertices and full-support ties, and the tangent theorem uses recurrence at an excluded center. Substituting a finite grid of laws would erase the distinctions by Theorem 10. The universal smooth comparison starts with finitely many affine pieces; extending it to arbitrary convex losses would require a different argument. In particular none of the results equates unrestricted convex calibration dimension with smooth or polyhedral dimension on every full-simplex problem. The proof of (2) constructs a rounding map by feasible inequalities and allows increasing the smoothness bound as $\alpha\uparrow1$. The coefficient, its conditioning cost, and the cost of implementing an arbitrary decoder are distinct quantities.
