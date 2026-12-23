# How many convex reports does a policy need?

A policy can be a single output of a statistical decision problem. Calling that output a trajectory does little to change one-shot calibration theory. Here the **information acquisition and minimizations** are sequential: each step chooses an observation channel, a feasible report set and a convex risk after seeing the preceding reports. We also study decisions that must be emitted before the last report.

The main result is an unbounded gap between attainable and nonattained risk minima on the same family of finite sensor networks. The mechanism has two parts. A central path through an arbitrary convex protocol gives a linear measurement schedule. The first measurement is fixed across all precisions, while later ones can vary. One scalar minimization with an open endpoint lets the future measurements use that freedom. [Section 5](#5-an-unbounded-gap) gives the sharp example.

All named results below are in the [Lean package](README.md#prerequisites-and-reproduction). `ConvexReports` denotes the imported static theory at [`../../elicitation/06-convex-surrogate-complexity`](../../elicitation/06-convex-surrogate-complexity/PROOF_NOTE.md). See [the literature audit](LITERATURE.md) for the scope of the contributions.

## 1. What counts as a report?

Let $i$ range over a nonempty set of environments. A query $q$ has a specified nonnegative feedback vector $P_q(i)$ on a finite alphabet $Y$. Typically this is a probability law, or a fixed positive multiple of one. A target $\Gamma(i)\subseteq A$ lists the acceptable actions. An action may encode an entire contingent policy.

A timetable $s=((d_t,M_t))_{t=1}^m$ specifies the widths and available query menus. A deterministic plan at slot $t$, depending arbitrarily on the earlier transcript, chooses

1. a query $q\in M_t$;
2. a nonempty convex set $S\subseteq\mathbb R^{d_t}$;
3. real losses $L_y$ convex on $S$, with $R_i(u)=\sum_y P_q(i)_y L_y(u)$ bounded below on $S$ for **each** environment, including ones inconsistent with this history.

The reply is any $u\in S$ such that $R_i(u)\le R_i(v)+\delta$ for every $v\in S$. At the end a decoder returns an action. Every $\delta>0$ admits a complete transcript. A zero-width slot has a unique reply and still requires a legal query. There is no regularity assumption on the dependence of a test or decoder on the transcript. Convexity is conditional at each node; joint convexity in the transcript is a different constraint.

Write $T_p(i,\delta)$ for the set of outputs on all such transcripts. The tolerance is common to the path; it is not given to the plan. For finite depth this tests every sequence of transcripts whose maximum conditional excess risk tends to zero. The same test results from requiring the sum to tend to zero.

- **Pointwise calibration:** $\forall i\ \exists\delta_i>0:\ T_p(i,\delta_i)\subseteq\Gamma(i)$.
- **On-path attainment at $i$ (`Plan.attainedOnPath`):** there exists a zero-tolerance path at environment $i$ (equivalently, some action is reached at $\delta=0$). **Tree-wide attainment (`Plan.attained`)** strengthens this to require a minimum at every node in the tree at $i$, including off-path histories. **Elicitation (`Plan.elicits`)** asks for on-path attainment at every $i$ and correctness of every zero-tolerance transcript. All lower bounds below assume only on-path attainment at the center, while all attained upper-bound constructions (`Resolves.protocol`, `Online.sufficient`, `Tree.protocol`) achieve tree-wide attainment at every environment.
- **Uniform value calibration**, for real scores $W_a(i)$: $\forall\epsilon>0\ \exists\delta>0\ \forall i, a\in T_p(i,\delta), b\in A:\ W_b(i)-W_a(i)\le\epsilon$. Here $\Gamma$ is the argmax. With finite $A$ this implies pointwise calibration: at each environment take $\epsilon$ below the smallest strictly positive gap.

For each convention, the **sequential calibration region** is the set of feasible width vectors at the given menus. Minimize $\sum_t d_t$ for total dimension and $\max_t d_t$ for peak dimension, using $+\infty$ for an empty region. Width can always be padded by unused coordinates. A minimum over all timetables is stated explicitly when used. Distinguish $m$ report slots from $H$ decisions of a policy. In Sections 6 and 8, for example, a report can prepare several future decisions. Feedback here means a population risk under the law of a specified query. A menu can release information at a known later step. This model does not estimate risks from noisy samples, track pending pulls initiated by the learner or price the precision of a real number.

### General exact recursion

[`calibration_iff_faces`](Sequential/Protocol.lean) characterizes the entire pointwise region without quantifying over losses. Choose one positive $\delta_i$ for each environment at the root. A leaf is feasible when all current target sets have a common action. At a slot choose $q\in M_t$ and marks $(u_i,h_{iy})$ with $u_i\in\mathbb R^{d_t}$. Put

$$
S=\operatorname{conv}\{u_i\},\qquad
f_y(u)=\inf\{z:(u,z)\in\operatorname{conv}\{(u_i,h_{iy})\}_i\}.
$$

Require each fiber bounded below, and each bill $B_i(u)=P_q(i)\cdot f(u)$ bounded below on $S$. For **every** $u\in S$, recurse on the remaining slots, keeping the constraint $\Gamma(i)$ when

$$B_i(u)\le P_q(i)\cdot h_i+\delta_i,$$

and replacing it by $A$ otherwise. All indices stay in the recursion. Feasibility for some positive vector $\delta$ is equivalent to pointwise calibration. This is a geometric criterion, possibly infinite.

For necessity, mark one half-tolerance reply per environment at each node and its actual loss vector. Convexity makes $f_y$ dominate the original section on the smaller domain. Every index retained at half tolerance therefore admits the original reply at full tolerance. Induct with the same two tolerances at all depths. For sufficiency the $f_y$ are convex sections, and their bill at $u_i$ is at most the marked cost. A near-minimizer retains the true index at every step. The hull facts are `ConvexReports.Domain.recorded` and `ConvexReports.Marks.sections`.

### Local tests versus uniform tests

On the compact signal balls of Section 2, [`Plan.local_iff`](Sequential/Robustness.lean) gives an equivalent test for uniform calibration of the **same plan**. For each $x$ there must be a neighborhood $U_x$ and $\delta_x>0$ such that replies at $y\in U_x$ decode to actions optimal at **$x$**. In one direction all strict gaps at $x$ persist locally. In the other, continuity makes those optimal actions $\epsilon$-optimal locally; a finite subcover gives a common tolerance. Pointwise calibration suffices under a common Lipschitz bound on changes of every pairwise conditional risk difference, across all histories and feasible reports (`calibrates.around`). Under this bound a transcript at $y$ transfers to $x$ with the tolerance enlarged by at most $C\|y-x\|$.

The general pointwise statement is the marked recursion. The rank theorems below specify where they require uniformity or attainment. In particular, taking the minimum of infinitely many positive pointwise tolerances would be invalid.

## 2. From an adaptive tree to a fixed linear schedule

Take the closed unit ball of a finite-dimensional real normed space $V$. The actions are finite and nonempty. Let $W_a\in V^*$ and $P_q(x)=p_q+C_qx$, with $p_q$ strictly positive, fixed positive mass per query and $P_q(x)\ge0$ throughout the ball. All actions tie at $0$. For a baseline $a_0$ write

$$D x=((W_a-W_{a_0})x)_a,\quad r=\operatorname{rank}D,\quad K_* = \ker D.$$

The common-tie kernel and rank are independent of the baseline. A **readout** chooses a fixed $q_t\in M_t$ and linear $B_t:\mathbb R^Y\to\mathbb R^{d_t}$ in each slot, giving the stack $F=(B_t C_{q_t})_t$. Define

- `Resolves`: some readout has $\ker F\subseteq K_*$, equivalently $D=GF$ for a linear $G$.
- `Approaches`: for every $\epsilon>0$ some readout has $|(W_a-W_b)x|\le\epsilon$ for every $a,b$ and every unit-ball $x\in\ker F$.

### A common transcript on a central section

[`Test.section`, `Plan.path`](Sequential/Linear.lean). For every $\delta>0$ a given plan has a readout and **one transcript** returning an action admissible at tolerance $\delta$ throughout the unit ball in $\ker F$. With on-path attainment at $0$, this holds at $\delta=0$ as well: `Test.section` transfers every center $0$-minimizer across the section, so `Plan.path` recurses along that on-path minimizer without any off-path attainment hypothesis. The first measurement matrix can be fixed before choosing $\delta$.

Here is why convex minimization gives linear information on that section. At a node apply the static `ConvexReports.Domain.support` theorem to $p=p_q$. It supplies affine minorants $l_y(u)=g_y(u)+c_y$ of the sections on their common feasible set. The weighted slopes sum to zero, $\sum_y p_y g_y=0$, and the constant weighted value is the risk infimum. This includes open domains and minima approached at infinity. Use $B:z\mapsto\sum_y z_y g_y$ in coordinates of the report dual. On $BC_qx=0$ the weighted minorant is still constant. Since $P_q(x)+P_q(-x)=2p$, the nonnegative residual $L_y-l_y$ of a center $\delta/2$-minimizer has weighted sum at most $\delta$ there. The same center reply works simultaneously on this whole section. At zero tolerance use a true center minimizer. Freeze that reply, continue down the corresponding subtree and intersect the kernels. The support of the first node never depends on the chosen reply.

### Exact collapse under attainment

[`attained_iff`, `elicitation_iff`](Sequential/Factory.lean). The following existence statements on a fixed timetable are equivalent:

1. Pointwise calibration with on-path attainment at $0$.
2. Elicitation (even with on-path attainment).
3. `Resolves`.
4. Uniform value calibration with tree-wide attainment at every environment.

On the zero-tolerance section a common action must be optimal at $x$ and $-x$. Every gap therefore vanishes there. Scaling gives the kernel inclusion. Conversely, regress the chosen linear measurements of the feedback law by squared loss, subtract their known intercepts, and maximize $G$ applied to the reconstructed tape. These losses have minima everywhere. A positive per-block scaling makes the decoded score error at most $\sqrt\delta$, hence regret at most $2\sqrt\delta$ (`meter`, `Reads.regress`, `Reads.control`). Adaptive choice of queries or convex sections cannot lower this optimum.

### The limit condition

Uniform calibration implies `Approaches` by the same argument at positive tolerance: an action with regret at most $\epsilon/2$ on $x$ and $-x$ forces every pairwise gap to have size at most $\epsilon$. By [`approaches_iff_linear`](Sequential/Good.lean), this is equivalent to $D$ lying in the operator-norm closure of $\{GF:F\text{ readable}\}$, with the sup norm on scores. For one row of $D$, extend its restriction to $\ker F$ by Hahn–Banach with the same small norm. Subtract that extension. The difference vanishes on $\ker F$ and thus factors through $F$. Do this for every row. Conversely two row errors of size $\epsilon/2$ give the desired pairwise bound.

Even a limiting schedule needs at least $r$ coordinates (`Approaches.rank_le` in [Horizon](Sequential/Horizon.lean)). Pick a bounded right inverse $U$ of $D$ onto its image. For sufficiently small $\epsilon$, $FU z=0$ implies $\|z\|\le\epsilon\|U\|\|z\|$, so $FU$ is injective. This requires neither bounded decoder norms nor compact menus.

## 3. The price of specifying precision

Let $b$ be the least total readout width giving `Approaches`, over arbitrary finite timetables on a nonempty query set, if finite. The minimum uniform width lies in $\{b,b+1\}$. More precisely, any limiting timetable works upon *prepending one scalar slot*. If the prepended query has zero gain, uniform calibration on the enlarged timetable is **equivalent** to `Approaches` on the original one ([`clock_iff`](Sequential/Adaptive.lean)).

Use a first report $c>0$ with risk $c$, dividing each constant-in-label loss by the query mass. This minimum is never attained. Every $\delta$-near reply satisfies $c\le2\delta$. At history $c$ choose a fixed schedule whose linear reconstruction error is at most $c$. Scale the subsequent squared losses to absorb the norm of that particular decoder. Every transcript incurs regret at most

$$2(c+\sqrt\delta)\le 4\delta+2\sqrt\delta.$$

There is a single protocol for all accuracies. It never reads the tolerance. The construction permits arbitrarily large coefficients and real reports, and it certifies conditional excess risk rather than stability under additive noise in the replies. The converse for a zero-gain first slot deletes its zero block from the path readout.

### Why a slot can be indispensable

[`Plan.uniform.first`, `Locked.saturated`](Sequential/First.lean). The first path block $L$ is fixed across precisions. If the total is at most $r$, then $L$ vanishes on $K_*$. To see this, append fictitious actions with scores $W_{a_0}+L_j$, one for each row of $L$. On the common kernel of $L$ and the later blocks the new scores equal $W_{a_0}$. Thus the enlarged task also has limiting readouts at the same width. Its rank is at most $r$, so adjoining the rows of $L$ leaves the common kernel unchanged. Zero-width leading slots can be removed since their reply is unique. This argument applies to the first **positive** width block whatever the adaptivity of the rest.

## 4. The smallest overlap example

For $n\ge1$ take three sup-norm blocks $x,y,z\in\mathbb R^n$. The left sensor sees $(x,z)$ and the right one $(y,z)$; a blank query is also available. The action scores are zero and the entries of $(x+y,z)$. The sensor notation denotes actual finite observation laws: for any linear signal $C_qx$ indexed by $j$, take masses

$$P_q(x)_{j,\pm}=1+\|C_q\|\ \pm (C_qx)_j.$$

The total is fixed per query and the half-difference recovers each signal. Dividing by the total and compensating in the loss gives probabilities. [`binary`, `Reads.signal`, `Reads.binary_head`](Sequential/Feedback.lean) implement both directions of the measurement reduction.

Two width-$n$ slots suffice for limiting recovery. Read $x+z/c$ and $y-z/c$. Their sum gives $x+y$ exactly; $c$ times the first gives $z$ with error at most $c$. No exact readout of total width below $3n$ works: a kernel vector must have $z=0$ and $x+y=0$; each private part then belongs to the kernel on its own, so both vanish. Read $(x,z)$ on the left and $y$ on the right to attain $3n$.

Uniform calibration costs exactly $2n+1$. At the rank budget $2n$ the first positive block must annihilate $(u,-u,0)$ for every $u$. Since it sees at most one private block, it sees neither private block when $z=0$. At kernel accuracy $1/2$ the tail must still be injective on the $2n$-dimensional private subspace: a silent pair can be split into silent parts, each of which has a score of magnitude one after normalization. This contradicts a positive first width. The scalar construction attains $2n+1$.

[`Overlap.totals`, `no_clock`, `same_slots`](Sequential/Separation.lean) also compare the **same** timetable (blank of width one, left and right of width $n$ each): uniform calibration succeeds, center-attained pointwise calibration fails. Deleting the blank destroys uniform feasibility despite limiting recovery. At $n=1$ both minima over all timetables equal three, but the fixed-timetable distinction still holds.

## 5. An unbounded gap

[`Tower.Network.separation`, `exact_elicits`, `exact_attainedUniform`, `unbounded`](Sequential/Blowup.lean). At every positive integer height $h$ there is a problem with $2^h$ finite-alphabet queries and $2^h+1$ actions. Over all finite timetables, all conditional convex losses and all adaptive controllers:

$$
\min_{\text{uniform}}\sum d_t = 2^h+1,\qquad
\min_{\text{pointwise, on-path attained at }0}\sum d_t = (h+2)2^{h-1}.
$$

The second number also holds for elicitation (`exact_elicits`, via `Factory.elicitation_iff`) and everywhere tree-wide attained uniform calibration (`exact_attainedUniform`, via `Factory.Resolves.protocol`). Both optima use scalar slots. Their ratio tends to infinity; Lean proves the quantified statement that it exceeds each prescribed natural number. Height indexes the sensor construction, not the report count.

**Construction.** At height zero take $V=\mathbb R$, one identity channel and $D=\mathrm{id}$. Maintain a surjection $D:V\to\mathbb R^r$ with a linear right inverse $U$ satisfying $\|Uz\|\le\|z\|$. Offer scores $0,(Dx)_1,\ldots,(Dx)_r$. Given a network form a larger one on $(u,v,z)\in V\times V\times\mathbb R^r$ in the maximum norm:

$$
C'_{L,q}=(C_q u,z),\qquad C'_{R,q}=(C_q v,z),\qquad D'(u,v,z)=(D(u+v),z).
$$

Use the binary embedding of Section 4. A right inverse is $(a,b)\mapsto(Ua,0,b)$. Channel count and rank double; the state dimension obeys $n'=2n+r$, $n_0=r_0=1$, giving $n_h=(h+2)2^{h-1}$ for positive $h$.

**Exact lower bound.** Call $K$ closed under the channels if $C_q w\in C_q K$ for every $q$ implies $w\in K$. This is a condition on local images, unrelated to topological closure. Every readout kernel has this property: each row sees the image of some kernel vector, possibly a different witness for each sensor. Inductively, every such $K\subseteq\ker D$ is zero. For the larger network a vector in $K$ has $z=0$. Its two private parts belong to $K$ individually by using the original vector as witness on one side and zero on the other. Pulling $K$ back along either private inclusion gives a subspace closed under the old channels and contained in the old gap kernel. Both parts vanish by induction. Thus exact recovery requires injectivity. Reading both old exact tapes and $z$ reaches $2n+r$ ([`Rigid.pair`](Sequential/Tower.lean), [`Exact.pair`](Sequential/Layers.lean)).

**Limiting upper bound.** Maintain $r$ local scalar rows whose common kernel satisfies $\|Dw\|\le\eta\|w\|$, for any $\eta>0$. To double, apply those rows to $u+tUz$ and $v-tUz$. Each row can form its shift locally. For desired $\epsilon>0$ let $M>0$ bound $\|D\|$ and choose

$$t=(M+\epsilon/2)/\epsilon,\qquad \eta=\epsilon/[2(1+t)].$$

On the new common kernel each shifted image under $D$ has norm at most $(\epsilon/2)\|(u,v,z)\|$. Adding cancels the shifts. Subtracting $Du$ from the first controls $t z$ by $(M+\epsilon/2)\|(u,v,z)\|$. Hence both new target blocks have error at most $\epsilon$ on the unit kernel. This uses $2r$ rows. A single first scalar funds *all* levels of precision selection ([`accuracy`, `Limit.pair`](Sequential/Layers.lean)).

**Sharp extra coordinate.** At total $2r$, the first positive support kills every $(u,-u,0)$ by Section 3. A channel sees one side, so that block kills all $(u,v,0)$. Fix a tail at kernel accuracy $1/2$. The tail is injective on $(Ua,Ub,0)$: otherwise split a silent pair into its two silent parts. For either part its norm is at most the norm of its target image by the section property, while silence bounds that image by half its norm. Thus $a=b=0$. The tail needs $2r$ coordinates even after the first positive expenditure. This proves the extra unit for arbitrary slot widths, schedules and unbounded decoder norms ([`Section.tail_lower`, `Section.lower`](Sequential/Forest.lean)).

## 6. Full feedback and irrevocable decisions

A timetable is **full** if each slot has an allowed channel with injective gain. This is access to a law from which any linear functional can be measured. It does not require observing a realization of every reward together.

[`Full.uniform_iff`, `Cost.width`](Sequential/Horizon.lean). Uniform calibration, pointwise calibration with center attainment, and elicitation all have region

$$\sum_t d_t\ge r.$$

The lower bound applies even to restricted channels. For the upper bound embed the $r$-dimensional gap image in the tape, pad by zeros, split it by slot and factor each block through an injective gain. For $m>0$ unrestricted full slots this gives peak $\lceil r/m\rceil$ and total $r$. With no slots the criterion is $r=0$.

### Decisions due before the end

In [`Online`](Sequential/Online.lean), the plan must emit an irrevocable answer to task $W^t$ as soon as it receives reply $t$. The next query can use all previous replies. Each task has a fixed linear score vector on the common signal, and every reached prefix must pass its own regret test. Put $K_j=\bigcap_{t\le j}\ker D^t$ and $r_j=\operatorname{codim}K_j$.

[`Online.deadline_iff`, `deadline_attained_iff`](Sequential/Deadline.lean). Under full feedback the uniform and on-path center-attained pointwise regions both equal

$$\sum_{t\le j} d_t\ge r_j\quad\text{for every prefix }j.$$

Since $r_j$ is nondecreasing in $j$, it follows directly from `Online.deadline_iff` that for equal widths the least width is $\max_{1\le j\le m}\lceil r_j/j\rceil$ for $m>0$, and for varying widths the increments $r_j-r_{j-1}$ attain total $r_m$. A future report cannot redeem a missed deadline.

For necessity apply the common path to a prefix. On its kernel every emitted action works on both signs. This bounds every gap in the stacked tasks, hence also the rank of the prefix bundle. For sufficiency suppose the information so far has kernel $K$. The missing rank in prefix $j$ is $\dim K-\dim(K\cap K_j)$. Take a gap functional nonzero on $K$ from the earliest unfinished task. Intersecting $K$ with its kernel lowers every positive missing prefix rank by one. Repeat to fill the current block. [`Due.slice`, `ready.first`](Sequential/Prefix.lean) prove that the current task becomes decodable and every later prefix stays feasible. `Online.build` carries squared-loss tape error forward and decodes each action immediately with regret bounded by a common constant times $\sqrt\delta$.

This deadline theorem handles tasks fixed in advance. The MDP theorem below instead permits a contingent policy indexed by the visited state; the training output is the whole policy. Neither statement treats an unknown transition kernel as a free linear reward block.

## 7. Bandits, delay and comparisons

Assume a finite menu universe of scalar signals $C_qx$, using the binary laws of Section 4. At most one query can be taken per slot, regardless of its width. `Picks` records the set $R$ of queries made in positive-width slots along a legal fixed schedule. Repetitions have no additional rank.

[`Bandit.scalar_iff`](Sequential/Bandit.lean). Even **pointwise** calibration without attainment is equivalent to

$$\exists R\text{ picked}:\quad \bigcap_{q\in R}\ker C_q\subseteq K_*.$$

If all schedules fail, choose a bad unit kernel direction for each possible picked set. There are finitely many sets. Take a common positive tolerance for those directions and their negatives, then take the path readout at that tolerance. Its picked set has a chosen bad direction; every row kills it, so one action must solve both signs. This contradicts a nonzero gap. Conversely read the scalars, obtaining an everywhere-attained uniform plan. This finite witness argument explains why the pointwise result here needs no uniformity hypothesis.

- **Bandit:** $C_jx=x_j$. A coordinate is critical if any action gap has a nonzero coefficient on it. The region is exactly the timetables admitting a selection covering all critical coordinates (`pointwise_iff`, `uniform_iff`). Each critical arm needs a distinct eligible positive-width slot. This is a matching condition with release dates encoded by menus, with every slot also requiring a nonempty menu. Extra width cannot offset missing opportunities. With $C$ contexts and $K\ge2$ actions, one free mean per context-action pair and a query choosing one such pair, the threshold is $CK$ free scalar slots (`contextual`), compared to $C(K-1)$ with full observation.
- **Trajectory preferences:** $C_{ij}x=x_i-x_j$. A binary verdict has bias proportional to the utility difference. A legal picked set suffices exactly when its undirected graph connects the trajectories: silent utilities are constant on components, and component indicators witness failure. A star attains $N-1$ free scalar queries for $N$ trajectories. On all length-$H$ words over $K$ tokens this gives $K^H-1$ even for adaptive pair choice ([`Preference.pointwise`, `trajectories`](Sequential/Preference.lean)). This is an affine comparison model, not a theorem for logistic links, noisy finite-data rankings or arbitrary human preferences.

## 8. Bellman structure and horizon laws

### Word rewards

[`additive_cost`, `shared`, `independent`, `horizons`](Sequential/Examples.lean). If a word $a_{1:H}$ has score $\sum_t R^t_{a_t}x$, all words tie exactly when each stage ties: change one coordinate at a time. Thus the full-feedback dimension is the **joint rank** of the stage gap maps, even under feature sharing. For $H\ge1$ the same word set gives three laws:

| Unknown reward model | Full-feedback total |
|---|---:|
| Same $K$ means reused at every step | $K-1$ |
| One independent table of $K$ means per step | $H(K-1)$ |
| One unconstrained mean per whole word | $K^H-1$ |

Independence here means free parameter blocks, not independent samples. The exponential example has exponentially many independent means. A terminal reward by itself need not be expensive; what matters is the dimension of its policy gaps. The preference example in Section 7 realizes the last law with a very restricted feedback channel.

### Known finite acyclic dynamics

[`MDP`](Sequential/MDP.lean) has finite decision nodes $s$, a common finite action set of size $K\ge1$, nonnegative start mass $\mu$, substochastic known transitions $P_{sat}$ advancing in a strict depth order and additive unknown rewards $r_{sa}$. Missing mass terminates the path. Time expansion accommodates repeated physical states. For deterministic policies let

$$d_\pi(s)=\mu_s+\sum_t d_\pi(t)P_{t,\pi(t),s},\qquad J_\pi(r)=\sum_s d_\pi(s)r_{s,\pi(s)}.$$

Write $Q_r(v;s,a)=r_{sa}+\sum_t P_{sat}v_t$. Occupancy flow gives the identity

$$J_\pi(r)=\mu\cdot v+\sum_s d_\pi(s)\big[Q_r(v;s,\pi(s))-v_s\big].$$

Backward evaluation constructs $v^*_s=\max_a Q_r(v^*;s,a)$ and a greedy policy. `MDP.bellman` proves that a policy is optimal from the specified start exactly when it is greedy at every node **it** occupies with positive mass. This qualification matters for stopping.

Call $s$ live if some policy reaches it with positive mass. Fix an action $a_0$, evaluate the constant baseline to get $v^0(r)$, and retain the linear map

$$A(r)_{s,b}=Q_r(v^0(r);s,b)-v^0_s(r),\qquad s\text{ live},\ b\ne a_0.$$

[`MDP.tied_iff`, `ker`, `onto`, `dimension`, `features`](Sequential/Advantage.lean). All policy returns tie iff $A(r)=0$. The reverse follows from the identity. For necessity work in increasing depth: reach a chosen live node by a witnessing policy up to its depth, play the desired action there, and use the baseline elsewhere from that depth onward. Earlier advantages vanish by induction; the chosen node has positive occupancy, so its advantage must vanish. The map is onto: zero out baseline rewards and write the requested advantages directly into all other live entries. Therefore

$$r_{\rm tabular}=\#\{s\text{ live}\}(K-1),\qquad r_{\rm feature}=\operatorname{rank}(A\circ T)\quad\text{for }r=Tx.$$

These are `Cost` statements: lower bounds for arbitrary menus under limiting recovery, and sharp under full feedback for both uniform and attained conventions. Bellman evaluation is nonlinear after maximization, but the **baseline** advantage map is linear. It counts just the information needed to preserve policy differences.

### Adaptive stopping

[`Stopping.contrast`, `horizon`, `chain_horizon`](Sequential/Stopping.lean). At a node the policy can stop or continue. Continuing either goes to the next node in a chain or reveals a fair bit and goes to one of two children. At the boundary continuation also terminates. Every node is live under perpetual continuation, and every path has at most $H$ decisions. With free rewards for both actions at each node, the chain costs $H$ and the full binary tree costs $2^H-1$. At deployment one path is followed. The charge is for learning the contingent policy, including responses after possible observations. Fixed compute costs or tied rewards require specifying the restricted model; for linear feature sharing use `MDP.features`.

## 9. Finite environment sets can reward adaptation

The central-ball lower bounds use a rich set of opposite directions. For finite nonempty environments and fixed positive mass per query, [`finite_iff`](Sequential/Finite.lean) instead identifies pointwise calibration with an ordinary decision tree. At width zero all hypotheses continue together. At positive width branch on the **whole law** of the chosen query. All hypotheses surviving at a leaf must share a common answer. Necessity uses a common tolerance over the finite set and a common near reply for identical laws. Sufficiency uses the static finite scalar reader: a linear functional can distinguish the finitely many distinct laws, then squared loss and a positive spacing margin identify the branch. The finite set of continuations has a common positive margin. This also provides attainment everywhere.

[`Address.totals`](Sequential/Address.lean). Let $h$ bits give an address in a table of $2^h$ bits. Each query reveals the law of one deterministic bit; the answer includes both the address and the addressed bit. Every successful transcript must inspect every address bit and that particular stored bit, since flipping an unread required bit changes the answer. Adaptive menus attain $h+1$ by reading the address first. Pinned menus require all $h+2^h$ coordinates because every address can occur and the queried set is fixed. The example isolates a gain from choosing *what* to observe; Section 5 isolates a gain from changing how already available vector signals are compressed.

## 10. Boundaries for review

- The plan and loss class is population-level, permits arbitrary real precision, and imposes no common bound on conditional loss scales. The unbounded gap uses these freedoms explicitly. The estimates do not give sample, bit, conditioning or runtime bounds.
- The marked recursion covers arbitrary target correspondences, including a nonlinear trajectory criterion once its optimal-action sets and feedback are specified. The closed rank and Bellman formulas assume linear values on a ball about a common tie, known dynamics in the MDP application, and the indicated calibration convention. A nonlinear risk-sensitive criterion generally needs another analysis.
- The sharp uniform gap compares a protocol allowed to use a nonattained first infimum with protocols required to attain the center. The latter lower bound already applies to pointwise calibration. An unrestricted pointwise formula by rank for general vector sensors is outside these results.
- `Approaches` is necessary for uniform calibration and sufficient with a scalar prepended. `Overlap.no_clock` disproves sufficiency on an arbitrary unchanged timetable. The exact marked criterion concerns pointwise calibration. These statements have different quantifiers.
