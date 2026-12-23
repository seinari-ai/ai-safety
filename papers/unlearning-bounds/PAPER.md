# Recovering an Edited Task: Adaptive Observations and Certified Neural Fine-Tuning

Seinari Research · December 2026

## Abstract

What can a fine-tuner recover when both the identity of the hidden task and the set of behaviorally attainable models are uncertain? We separate the information-theoretic structure of adaptive observations from the optimization constraints of gradient-based fine-tuning and then couple them on a certified neural instance. For two linear tasks over a finite field $\mathbb{F}_q$ under arbitrary (possibly nonlinear) public releases and two pathwise budgets for adaptive linear questions, we prove an exact private-coordinate elimination theorem (Theorem A): every mixed adaptive protocol compresses onto the residual task without loss, removing all $d$ private dimensions from worst-cell search and $r=\min(n,m,d)$ levels from the query tree. Over $\mathbb{F}_5$ with at most five utility values per release fiber (Theorem B), four equally likely common values already attain the sharp one-test factor $3/4$, whereas five equally likely distinct common values guarantee at least $4/5$. Over $\mathbb{F}_2$, adaptive linear queries recover the target exactly within at most two tests beyond the counting budget, where fixed query banks can require nearly twice that budget.

For neural fine-tuning, we prove an exact preactivation/Gram trajectory enclosure for two-layer ReLU networks trained with plain SGD on squared loss (Theorem C) and couple surviving rate boxes with posterior task counts to bound conditional accuracy (Theorem D). Applying the product-cell theorem to hidden-checkpoint imitation on UCI Digits—where 25 reference fine-tuning behaviors are possible after a common relabeling edit and identical labeled minibatches, and a student may ask two linear metadata questions (at most one involving private data) before training both layers over any of 23 alternative batch orders and a continuum of shared constant rates under a $378/404$ retention constraint—yields a sharp separation: unrestricted readout and world-informed training each recover $20/25$ entire decision masks, whereas the sharp joint optimum is $15/25$. For individual binary decisions, adapting the second question raises the sharp trained optimum from $1{,}109$ to $1{,}122$ out of $1{,}150$. All core algebraic, protocol-elimination, and real-interval theorems are machine-checked in Lean 4.33.0 under `--trust=0`, and all numerical enclosures and witnesses are verified by reproducible directed integer interval arithmetic.

## 1. Introduction and Easy Reductions

Evaluating whether an edited or unlearned open-weight model resists capability recovery involves two distinct barriers: what information is available to the recovering agent (from the released weights, side metadata, and labeled examples), and what behaviors the allowed fine-tuning dynamics can actually reach without violating utility constraints. Recent empirical work shows that benign or small-sample fine-tuning can restore suppressed capabilities in a handful of gradient steps [1, 3, 7, 12], while theoretical work shows that function-preserving reparameterizations prevent mutual information at release from unconditionally certifying resistance to unrestricted gradient updates [14].

To make the interaction between observation budgets and optimization reachability exact, we study two coupled problems:

1. **Adaptive linear observations under arbitrary releases (§§1–3).** Two linear tasks share a common block over a finite field $\mathbb{F}_q$. A defender publishes an arbitrary deterministic release limiting the number of compatible utility values per fiber, and an observer asks adaptive linear questions under separate total and private (non-utility) path budgets.
2. **Certified neural fine-tuning and hidden-checkpoint imitation (§§4–5).** Starting from a released two-layer ReLU network, a student updates both layers by SGD on a labeled minibatch stream under a retention threshold, and we combine exact interval enclosures of training trajectories with the adaptive query theorem on a 25-world UCI Digits imitation benchmark.

Throughout §§1–2 let $e,n,m\in\mathbb{N}$ (including zero) and let $x$ be uniform on a finite-dimensional vector space over $\mathbb{F}_q$. Target $Hx$ and utility $Ux$ are linear maps. Choose a basis of the intersection of their row spaces, extend it in each row space, and complete it in the ambient dual. Up to invertible recoding on each image,

$$x=(C,A,B,T),\qquad Hx=(C,A),\qquad Ux=(C,B).$$

All four blocks are independent uniform prior to release. Write $s=\dim C$, $d=\dim A=\dim H(\ker U)$, $h=s+d$, $c=\min(s,e)$, and $F=d+c$. The defender publishes a deterministic map $R$ with unrestricted output alphabet subject to $|U(S)|\le q^e$ on every nonempty fiber $S$ of $R$. The observer sees the public value and knows the maps and source law. Recovery in §§1–3 means identifying the **entire** target $Hx$. Every nonempty admissible subset can occur as a cell by assigning singleton outputs elsewhere, so the infimum over releases and realized cells equals the minimum over nonempty admissible subsets, and policies may be selected per cell.

**Baseline: arbitrary symbols.** Restrict the support of a transcript within $S$ to $q^n$ values, and within each fixed-utility slice of $S$ to $q^m$. The minimax conditional success is

$$q^{-\max(0,F-n,d-m)}.$$

To achieve this bound, index the possible $C$ values in $c$ base-$q$ digits, send $i=\min(c,n)$ digits from utility and $j=\min(d,m,n-i)$ private coordinates from the target, and guess the most frequent omitted joint suffix. Conversely, reveal $B$ and $s-c$ common coordinates while zeroing all other coordinates: each cell contains $q^F$ balanced targets and fixing utility leaves $q^d$ targets, so counting decodable labels once in the whole cell and once within utility groups establishes the converse. This deterministic projection is simultaneously optimal for all $(n,m)$ and also for average success by weighting cell counts. In Lean, `Unlearning/TwoPrice.lean` proves the integer inequalities with two noninteracting encoders using successive packing.

**Baseline: entropy.** The shared block $C$ has entropy $I(Hx;Ux)=s\log q$ and renders $Hx$ and $Ux$ conditionally independent. Inverting Zamani, Oechtering, and Skoglund [23, Corollary 6] yields minimum leakage $(s-e)_+\log q$ under $\mathsf{H}(Ux\mid Rx)\le e\log q$. This Shannon value is known; in our model the deterministic idempotent projection above attains every integer operating point (`Unlearning/Entropy.lean`, `Unlearning/Frontier.lean`), proved directly from $\mathsf{H}(Hx\mid Rx)\le\mathsf{H}(Ux\mid Rx)+d\log q$. Neither the entropy bound nor the arbitrary-symbol counting bound captures the restriction to linear queries on nonlinear release cells.

## 2. An Exact Adaptive Envelope for Arbitrary Releases

The observer asks at most $n$ linear questions, receiving one element of $\mathbb{F}_q$ per question. At most $m$ questions on any root-to-leaf path may lie outside the row space of $U$ (premium questions). Each question may depend adaptively on all previous answers. Receiving the raw scalar reply dominates deterministic postprocessing, short paths may be padded with zero forms, and under pathwise budgets randomization cannot beat the best deterministic tape. Throughout §2 we optimize the **worst-cell conditional probability** of exact recovery.

Write $z=(C,B,T)$ and $r=\min(n,m,d)$. For a finite residual set $D$ of $z$-values, let $W(D,k,p)$ be the largest **number** of correct $C$ guesses achievable by a depth-$k$ adaptive linear query tree using at most $p$ premium questions per path. At depth zero, $W(D,0,p)$ is the largest multiplicity of any $C$-value in $D$ (zero if $D=\varnothing$). For $k\ge 1$,

$$W(D,k,p)=\max_{b\in\{0,1\},\,b\le p}\ \max_{f}\ \sum_{u\in\mathbb{F}_q} W\bigl(D\cap\{z:f(z)=u\},\,k-1,\,p-b\bigr),$$

where $f$ ranges over linear forms on $(C,B)$ when $b=0$ and over all linear forms on $z$ when $b=1$. Define the residual envelope

$$G(k,p)=\min_{\substack{D\ne\varnothing\\|(C,B)(D)|\le q^e}}\frac{W(D,k,p)}{|D|}.$$

### Theorem A (Private-coordinate elimination)

For every finite field size $q$, linear task pair $(H,U)$, and budgets $e,n,m\in\mathbb{N}$, the worst-cell minimax conditional recovery probability under adaptive mixed linear queries is exactly

$$q^{r-d}\,G(n-r,m-r), \qquad r=\min(n,m,d).$$

An optimal guarantee begins by reading $r$ private coordinates. A worst cell is a product $D\times\mathbb{F}_q^d$ of a minimizing residual set $D$ with all private coordinates. The theorem removes $d$ dimensions from cell search and $r$ levels from the residual query tree (though enumerating residual sets $D$ can still be exponential in universe size).

*Proof.*

**Lower bound (including nonproduct cells).** Given any nonempty admissible cell $S$, read the first $r$ coordinates of $A$. For each observed prefix $a_{\le r}\in\mathbb{F}_q^r$, partition the compatible elements of $S$ according to the remaining private suffix $a_{>r}\in\mathbb{F}_q^{d-r}$. For each fixed suffix, the corresponding set of $z$-values is admissible because $|(C,B)|\le q^e$ holds on all of $S$. Using only knowledge of $S$ (never the true unobserved suffix), hard-code a suffix maximizing the optimal residual tree's success count and run that tree on the remaining budgets $(n-r,m-r)$. The maximum over suffixes is at least the average over all $q^{d-r}$ suffixes (including empty slices). Summing over observed prefixes $a_{\le r}$ yields at least $q^{r-d}G(n-r,m-r)|S|$ correct recoveries.

**Upper bound (including mixed adaptive questions).** Restrict to a product cell $D\times\mathbb{F}_q^d$. Along any root-to-leaf path, perform Gaussian elimination on the private coefficients. At a node, the surviving pairs $(z,A)$ satisfy

$$z\in D',\qquad A = a_0 + Lz + Nu,\qquad u\in\mathbb{F}_q^b,$$

with $N$ injective (initially $b=d$). A question $f(z)+g(A)$ whose linear form $g$ is nonzero on $\operatorname{im}(N)$ must be premium (since free forms depend only on $(C,B)$), produces all $q$ replies uniformly for every $z\in D'$, and eliminates one private coordinate by substitution while leaving $D'$ unchanged (a *pivot*). Every other question has $g\circ N=0$ and reduces to a pure residual form on $z$ after subtracting a known constant; a free question remains free because its original $A$-coefficient was zero, while a paid non-pivot may test $T$. At a leaf, predicting $(C,A)$ succeeds for at most one $u$ per $z$ and requires matching $C$, so the leaf count is bounded by the maximum multiplicity of a $C$-value in $D'$.

Now induct on tree depth to show that any elimination subtree with budgets $(n,m)$ and $b$ remaining private dimensions compresses into a pure residual tree with budgets $(n-j,m-j)$, where $j=\min(n,m,b)$, with success count multiplied by at most $q^j$:

- *Leaf ($n=0$):* $j=0$, immediate.
- *Pivot:* the child has budgets $(n-1,m-1)$ and $b-1$ private dimensions, so its minimum is $j-1$. Taking the best child pays a factor $q$ and uses $(n-1)-(j-1)=n-j$ and $(m-1)-(j-1)=m-j$.
- *Residual test:* let $j'$ be the child minimum (either $j$ or $j-1$). If $j'=j$, keep the test and compress each branch; summing over replies multiplies by at most $q^j$. If $j'=j-1$, discard the test and apply the best compressed child tree to the **entire** parent set $D'$ (adding states cannot reduce its success count), paying at most a factor $q$ across the $q$ branches. If the discarded test was paid, the saved premium yields budgets $(n-1)-(j-1)=n-j$ and $(m-1)-(j-1)=m-j$; if it was free, $j'=j-1$ forces $n=j$, leaving zero depth and requiring no premium.

Conversely, prepending $r$ private coordinate reads to any residual tree and guessing a fixed suffix attains the $q^r$ multiplier identically on $D\times\mathbb{F}_q^d$. Dividing by $q^d|D|$ and minimizing over admissible $D$ completes the proof. $\square$

In Lean, `Unlearning/Protocols.lean` (`Mixed.run`, `Mixed.eliminate`, `Mixed.product`) formalizes actual mixed adaptive protocols $f(z)+g(A)$ on moving affine fibers $A\in Lz+b+V$ and composes with `Tree.compress` and `Tree.expand` in `Unlearning/Envelope.lean`.

**Product consequence.** Before minimizing over $D$, the exact maximum number of joint successes on each individual product cell $D\times\mathbb{F}_q^d$ is $q^r W(D,n-r,m-r)$. We apply this identity twice in §5: once on the full 25-world product and once on the 20-world subproduct selected by neural feasibility.

### 2.1. Closed Form at Five Symbols

#### Theorem B

For $q=5$ and $e=1$, set $k=n-r$. Independently of the residual premium budget $m-r$:

| Regime | $G(k,m-r)$ |
|---|---:|
| $s=0$ | $1$ |
| $s\ge 1,\ k=0$ | $1/5$ |
| $s\ge 2,\ k=1$ | $3/4$ |
| Otherwise ($s=1,k\ge 1$ or $k\ge 2$) | $1$ |

*Proof.* At most five distinct values of $C$ occur in $D$. Zero tests achieve the maximum-frequency bound $1/5$ (tight on five points along a line with fixed nuisance coordinates); one test reads a one-dimensional common block ($s=1$).

For $k\ge 1$ and $s\ge 2$, fix two distinct common values $a\ne b$ and sample a linear form $f$ uniformly subject to the anchor constraint $f(a-b)=1$. Any other pair $u\ne v$ collides under $f$ with probability at most $1/5$: the map $f\mapsto f(u-v)$ on the affine hyperplane $\{f:f(a-b)=1\}$ is either nonconstant (hence balanced over $\mathbb{F}_5$) or constant and nonzero (when $u-v$ is a nonzero multiple of $a-b$). Equivalently, any collision witness translates into five disjoint cosets preserving the anchor (`Unlearning/Envelope.lean`, `collision`). Among five distinct values, the nine unanchored pairs have expected collision count at most $9/5<2$, so some anchored form has at most one colliding pair (`anchored`). A second question resolves that remaining pair, giving $G(k,m-r)=1$ for $k\ge 2$.

For $k=1$: with at most four distinct common values, take the three heaviest (or all if fewer); their at most three pairs collide with total expected count $\le 3/5<1$ under a uniform form, so some form separates them injectively, recovering at least $3/4$ of the mass. With five distinct common values, anchor the two heaviest. If the third-heaviest mass is at most $1/4$, discarding one non-anchor endpoint of the at most one colliding pair leaves at least $3/4$ of the mass. Otherwise the three heaviest already carry strictly more than $3/4$ and admit an injective form by the three-point bound. This holds for arbitrary nuisance multiplicities.

For tightness at $s\ge 2, k=1$, fix all nuisance variables and take the four common points

$$D_4 = \{(0,0),(1,0),(0,1),(2,2)\}\subset \mathbb{F}_5^2.$$

Their six pairwise differences exhaust all six directions of the projective line $\mathbb{P}^1(\mathbb{F}_5)$ (slopes $0,\infty,1,4,2,3$), so every linear form collides on at least one pair, yielding at most $3$ of $4$ distinct images. Appending zeros embeds $D_4$ for any $s\ge 2$, and Theorem A handles arbitrary adaptive interleaving with private queries. $\square$

**Why five equal-mass points are easier than four.** On $D_5=\{(0,0),(1,0),(2,0),(0,1),(0,4)\}\subset\mathbb{F}_5^2$, a nonlinear utility encoder maps all five points injectively into one symbol, while any linear form $ax+by$ yields $\{0,a,2a,b,-b\}$, which takes at most four distinct values (since $\pm a,\pm 2a$ exhaust $\mathbb{F}_5^\times$ when $a\ne 0$), attaining $4/5$ at $(a,b)=(1,2)$. `Unlearning/Checks.lean` checks both $D_4$ and $D_5$ over all 25 coefficient pairs by kernel evaluation (`decide +kernel`). For $H=U=\mathrm{id}$, $e=n=1$, $m=0$, the three models give $1$ (arbitrary symbols), $4/5$ (linear queries on $D_5$), and $3/4$ (worst linear-query cell $D_4$).

**A five-value tie with unequal masses.** Take $H=U=(x,y)$ on $(x,y,t)\in\mathbb{F}_5^3$ with $t\in\{0,1\}$ on the triangle $\{(0,0),(1,0),(0,1)\}$ and $t=0$ on $\{(2,2),(3,4)\}$ (8 states total). Appending either singleton to the triangle exhausts all six projective directions. Any test ignoring $t$ either merges two triangle labels (losing $\ge 2$ states) or maps both singletons into triangle bins (losing $2$ states); any test with nonzero $t$-coefficient splits each repeated triangle label so at most one state per bin wins. The test $x+2y$ recovers $6/8=3/4$, whereas equal masses on five distinct points guarantee $4/5$.

### 2.2. When Adaptivity Changes the Guarantee

Over a general field $\mathbb{F}_q$, a uniform $k$-row linear projection collides on a given pair with probability $q^{-k}$, so a union bound over $\binom{q^e}{2}$ pairs gives $G(k,p)=1$ whenever $k\ge\min(s,2e)$. Selecting fresh projections *inside* child buckets sharpens this threshold substantially over $\mathbb{F}_2$.

#### Proposition 1 (Binary adaptive separation)

For $q=2$, $G(k,p)=1$ whenever $k\ge\min(s,e+2)$, for every $p\ge 0$. Conversely, if $s\ge 2e-2$ and $e\ge 5$, non-adaptive (fixed) linear query banks can fail even with $2e-3$ questions. At $e=3$, three adaptive questions always suffice, whereas three fixed questions can fail for $s\ge 4$.

*Proof.* At a node with $t>0$ distinct common values, the imbalance $B_f=\sum_x (-1)^{f(x)}$ of a uniform linear form $f$ satisfies $\mathbb{E}[B_f^2]=t$ by pairwise cancellation. Choose $f$ with $|B_f|\le\sqrt{t}$; each child then has size at most $(t+\sqrt{t})/2$, so $\sqrt{t_{\text{child}}}\le \sqrt{t/2}+1/(2\sqrt{2})$ (verified by squaring). Iterating $e$ times from $t\le 2^e$ gives $\sqrt{t_e}\le 1 + \frac{1}{2(\sqrt{2}-1)} < \sqrt{5}$, so at most $4$ distinct points remain (stopping early on singletons). Four points admit a $2{:}2$ split because the zero form has imbalance $4>2$, forcing some nonzero form to have $|B_f|<2$, hence $B_f=0$; three points split $2{:}1$ under any nonconstant form; pairs take one further test. Thus $e+2$ adaptive common forms always suffice.

For $e=3$ ($t\le 8$ points, padding to $8$ when $s\ge 3$ and reading coordinates directly if $s<3$), let $v=\sum_x x\in\mathbb{F}_2^s$. If every form had nonzero imbalance, then forms with $f(v)=0$ (even number of ones) would satisfy $|B_f|\ge 4$ and those with $f(v)=1$ would satisfy $|B_f|\ge 2$. Since half the forms satisfy $f(v)=0$ (or all do if $v=0$), $\mathbb{E}[B_f^2]\ge (16+4)/2=10>8$, a contradiction. Hence some form splits $4{:}4$, followed by two tests per child (total $3$).

For the large fixed-bank obstruction ($s\ge 2e-2, e\ge 5$), take the union of two complementary $(e-1)$-dimensional subspaces of $\mathbb{F}_2^{2e-2}$: its cardinality is $2^e-1\le 2^e$, yet its difference set is all of $\mathbb{F}_2^{2e-2}$, so every fixed bank of rank $<2e-2$ has a nonzero kernel element inside the difference set and collides. For $e=3, s\ge 4$, take the eight 4-bit vectors with integer encodings $\{0,1,2,3,4,5,8,11\}$: XOR differences within and among $\{0,1,2,3\}$, $\{4,5\}$, and $\{8,11\}$ cover all 16 vectors $0\text{--}15$, so every 3-row fixed bank collides. Fixing all nuisance coordinates embeds both obstructions. $\square$

## 3. Where Linear Rank Still Suffices

When the release $R$ itself is linear over any field, write $D=\dim H(\ker R)$ and $D_U=\dim H(\ker R\cap\ker U)$. Exact recovery of $Hx$ on every state is possible if and only if $n\ge D$ and $m\ge D_U$, and fixed non-adaptive query banks already attain both bounds (`Unlearning/Mixed.lean`, `mixed_iff`). Freezing the adaptive transcript on the zero input shows every $x\in\ker R$ following that tape must lie in the common kernel of the asked forms (the nullspace argument of Novak and Woźniakowski [25, eq. (4.29), Theorem 4.4]); intersecting with $\ker U$ counts required premium queries. Conversely, splitting off $D_U$ unresolved directions lets $D-D_U$ utility forms determine the quotient given $Rx$. Under $\dim U(\ker R)\le e$, the extremal projection attains $D=F$ and $D_U=d$.

In the finite uniform setting, linear fibers have equal target cardinality, giving $\mathsf{H}(Hx\mid Rx)=D\log q$ and $I(Hx;Rx)=(h-D)\log q$. Over $\mathbb{R}$, observing a chosen scalar derivative of $\frac{1}{2}(z-\ell(x))^2$ at known $z$ reveals $\ell(x)$ exactly (`Unlearning/Dynamics.lean`), inheriting the same linear-rank budget. By contrast, a real SGD minibatch supplies many correlated labels simultaneously while applying a single constrained optimizer update.

## 4. Certified Trajectory Enclosures for Neural Fine-Tuning

We now require the recovering agent to output predictions produced by actual fine-tuned network weights. The observer sees the entire released two-layer ReLU network $(W_0,V_0)$ and the labeled minibatch stream. Each minibatch $B$ is nonempty; the update is plain SGD on mean half squared distance to target vectors, with one shared nonnegative scalar learning rate $\eta$ for both layers and no momentum. For input row $X_i$ (with an appended constant $1$ implementing hidden bias),

$$f_i = \sigma(X_i W)V, \qquad \sigma(t)=\max(0,t),$$

with backpropagation convention $\sigma'(0)=0$ at the kink. Neither matrix is frozen. Evaluation scores top-1 argmax hits on disjoint target (forget) and retain panels.

### 4.1. Dual Preactivation Recurrence and Trajectory Enclosure

Stack all training minibatch rows and evaluation rows into $X$, with Gram matrix $K=XX^\top$ and preactivations $Z=XW$. Evaluation rows contribute zero gradients. At a step using minibatch index set $B$ with target matrix $Y_B$, write

$$H=\sigma(Z_B),\qquad D=HV-Y_B,\qquad E=(DV^\top)\odot\mathbf{1}_{Z_B>0},\qquad r=\eta/|B|.$$

#### Theorem C (Trajectory enclosure)

Starting from $(Z_0,V_0)=(XW_0,V_0)$, exact two-layer SGD in preactivation space satisfies

$$Z^+ = Z - r K_{:,B} E, \qquad V^+ = V - r H^\top D.$$

Enclosing each step's permitted scaled rate $r$ in a closed interval and executing this recurrence in real interval arithmetic produces logit boxes $[l_{ic}, u_{ic}]$ enclosing every legal trajectory at every step, including adaptive schedules depending on prior weights or replies. On any evaluation panel $J$ with true labels $y_i$, the top-1 hit count lies in

$$\left[\sum_{i\in J}\mathbf{1}\{\forall c\ne y_i:\, u_{ic} < l_{i y_i}\},\quad \sum_{i\in J}\mathbf{1}\{\forall c:\, l_{ic} \le u_{i y_i}\}\right].$$

*Proof.* Differentiating the mean half squared loss gives simultaneous weight gradients $\frac{1}{|B|}X_B^\top E$ and $\frac{1}{|B|}H^\top D$; left-multiplying the updated first-layer matrix $W^+=W-rX_B^\top E$ by $X$ yields $Z^+=Z-rK_{:,B}E$. Real interval addition, subtraction, and four-corner multiplication enclose exact real operations; both $\sigma(t)=\max(0,t)$ and $\mathbf{1}_{t>0}$ are monotone, so applying them to endpoints encloses every activation and gate value, including transitions across zero. Induction over steps encloses $(Z_t,V_t)$ and output logits $\sigma(Z_t)V_t$. Strict dominance $u_{ic}<l_{i y_i}$ for all $c\ne y_i$ certifies a sure argmax hit; $l_{ic}\le u_{i y_i}$ for all $c$ is necessary for a possible hit (treating ties conservatively). Summing over $i\in J$ yields both bounds. $\square$

`Unlearning/Recovery.lean` formally proves commutation between weight and preactivation updates, real interval arithmetic, coupled step enclosures, trajectory induction, and both hit-count bounds. Unlike linearization around $(W_0,V_0)$, interval propagation recomputes residuals, ReLU gates, and output weights at every step.

**Coordinate choice vs. direct weight intervals.** For a single uncertain scalar error $e$ backpropagated through training row $b$ and evaluated at $x$, direct weight-interval propagation incurs preactivation width $\sum_p |x_p b_p|\,\mathrm{width}(e)$, whereas projecting through $K$ first incurs $|x\cdot b|\,\mathrm{width}(e)$. For signed features such as $x=(1,1)$, $b=(1,-1)$, cancellation reduces $2\,\mathrm{width}(e)$ to $0$. For nonnegative pixel inputs, $|x_p b_p|=x_p b_p$, so this cancellation vanishes; our Digits experiment checks both representations explicitly and finds identical box counts (584 vs. 584).

### 4.2. Joint Information and Optimization Bound

Suppose a finite set of equally likely worlds specifies the released weights, training stream, and evaluation labels. Fix an observable history (released weights, inputs, revealed batch identities/labels, and side metadata), leaving a nonempty consistent world cell $S$ in which all worlds induce identical training transitions for a given rate schedule while evaluation target labels $y_i(w)$ may vary. Assume evaluation inputs and retain labels are common across $S$. Cover all permitted rate schedules on this history by boxes $P$, discarding any box whose retain upper hit count falls below the required retention threshold. For each surviving box $P$, define the reachable winner set and posterior class counts:

$$A_i(P)=\{c : u_{ic}(P)\ge \max_b l_{ib}(P)\},\qquad N_i(c)=|\{w\in S : y_i(w)=c\}|.$$

#### Theorem D (Posterior reachable score)

The conditional mean number of target hits of any feasible history-based optimizer on cell $S$ is at most

$$\frac{1}{|S|}\max_{P\text{ surviving}}\ \sum_{i\in J}\max_{c\in A_i(P)} N_i(c).$$

An empty surviving cover proves infeasibility. For exact-vector recovery, one instead maximizes the count of a single complete label vector lying in $\prod_{i\in J} A_i(P)$. Weighting leaves by $|S|$ gives an unconditional bound across an observation tree.

*Proof.* Fix any deterministic policy on history $S$ (fixing any random tape first). It executes one legal rate schedule belonging to some surviving box $P$ (Theorem C) and outputs a single prediction $c_i\in A_i(P)$ at each evaluation point $i\in J$ across all worlds $w\in S$. Counting correct pairs $(w,i)$ by summing over $i$ first gives $\sum_{i\in J} N_i(c_i)\le \sum_{i\in J}\max_{c\in A_i(P)} N_i(c)$; maximizing over surviving boxes $P$ proves the bound. The double-counting inequality is formalized as `joint` in `Unlearning/Recovery.lean`. $\square$

**One-point separation example.** At a single input with posterior counts $(8,1,1)$ across three classes, let input and hidden weight equal $1$, output row be $(0,1/4,0)$, and train one step toward class 3 with $\eta\in[0,1/2]$. The hidden weight becomes $1-\eta/16>0$ and the output row becomes $(0,(1-\eta)/4,\eta)$. Class 1 never wins while classes 2 and 3 are each reachable. Free posterior decoding scores $8/10$, a world-informed feasible optimizer scores $2/10$, and the best common feasible optimizer scores $1/10$.

### 4.3. Exact Finiteness and UCI Digits Calibration

With rational weights, examples, and a constant real learning rate $\eta$ in a compact rational interval, the exact set of attainable score pairs is finitely computable: inducting on steps, inside each open subinterval between real roots of nonzero batch preactivation polynomials, ReLU slopes are constant and weights remain polynomials in $\eta$; splitting additionally at evaluation gate roots and pairwise logit-difference roots isolates all open intervals, while boundary singletons follow the exact recurrence under a fixed tie rule. This establishes theoretical decidability rather than practical polynomial complexity; in practice, interval branch-and-bound certifies exact optima whenever upper bounds and attaining witnesses meet.

We test this certification on the [UCI Optical Recognition of Handwritten Digits](https://scikit-learn.org/stable/modules/generated/sklearn.datasets.load_digits.html) dataset ($1{,}797$ images of $8\times 8$ pixels divided by $16$ with an appended bias $1$, stratified split $1{,}347$ train / $450$ eval, seed $17$: $46$ eval threes and $404$ non-threes). A two-layer ReLU classifier ($65\times 32 + 32\times 10 = 2{,}400$ parameters) is trained for $50$ epochs ($42$ batches/epoch, $\eta=0.06$), reaching **45/46 target** and **383/404 retain** hits. A 16-step mixed relabeling edit (16 threes relabeled as eight plus 16 clean non-threes per batch, $\eta=0.06$), rounded to multiples of $2^{-22}$, yields the public release at **0/46 target** and **362/404 retain** hits.

From this release we draw four disjoint 16-example minibatches from clean non-threes (**retain stream**) and four from clean threes (**target stream**), updating both matrices with plain SGD and a constant rate $\eta\in[0,1/16]$ subject to at least **370/404 retain hits** at each endpoint $k\in\{1,2,3,4\}$. Starting from 32 uniform intervals on $[0,1/16]$ and using directed signed 64-bit integer arithmetic at scale $2^{26}$ (with explicit overflow and grid-exhaustion assertions), breadth-first subdivision closes both streams in $168 + 416 = 584$ interval evaluations and matches direct weight-interval propagation identically in optima, witness intervals, and box counts:

| Steps | Examples | Retain stream, best (target / retain) | Target stream, best (target / retain) | Retain stream, cap $1/16$ | Target stream, cap $1/16$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 16 | 0 / 370 | 41 / 374 | 0 / 376 | 42 / 367 |
| 2 | 32 | 1 / 385 | 44 / 371 | 1 / 384 | 46 / 350 |
| 3 | 48 | 1 / 381 | 44 / 371 | 1 / 386 | 46 / 346 |
| 4 | 64 | 7 / 384 | 45 / 370 | 7 / 384 | 46 / 344 |

Witness rate numerators over $2^{26}$ (steps 1–4): retain `[2359296, 4063232, 2490368, 4128768]`; target `[3670016, 2588672, 1835008, 1522688]`. At the cap $\eta=1/16$, the target stream reaches $46/46$ in two steps but drops to $350/404$ retain hits (failing the 370 floor); within constant rates, returning to $45/46$ feasibly requires step 4. Local time-varying bands $[1/16-1/16384, 1/16]$ per step predict all eight cap target counts exactly. Sensitivity witnesses confirm the dependence on batch order and rate constancy: reversing the four retain batches at $\eta=1/16$ reaches **11/46 target (383/404 retain)**, and time-varying target schedules $(7,2,12)/256$ and $(8,1,9,4)/256$ attain the ceiling **46/46 target** with **370/404** and **372/404** retain hits, respectively.

## 5. Recovering a Hidden Checkpoint's Behavior

Consider a manager holding the released edited weights, the training batches of a prior fine-tune, and restricted access to its experiment log. A student observes the public release, training data, and a library of possible reference behaviors—recorded as 46-bit masks indicating class-3 predictions on the evaluation threes—and must output **its own trained classifier's decisions** under a deployment retention constraint rather than an arbitrary code word.

**Restricted-product corollary.** Let worlds form $D\times\mathbb{F}_q^d$ as in §2, with each joint target $(C,A)$ indexing a distinct reference mask. Suppose all worlds share the same visible training problem, feasible student action set, and evaluation panel, and suppose the targets whose masks are matched by at least one feasible student action form a subproduct $D'\times\mathbb{F}_q^d$. Then under the adaptive linear metadata queries of Theorem A (and assuming at least one feasible action exists), the sharp number of exactly matched worlds is

$$q^r\,W(D',\,n-r,\,m-r).$$

*Proof.* Worlds outside $D'\times\mathbb{F}_q^d$ can never be matched. Restricting any policy to $D'\times\mathbb{F}_q^d$ and interpreting its output mask as a joint guess (assigning an arbitrary guess if outside the library) yields at most $q^r W(D',n-r,m-r)$ successes by the product consequence of Theorem A. Conversely, running a product-optimal strategy for $D'\times\mathbb{F}_q^d$ on all inputs and implementing each attainable leaf guess by its witnessing feasible action (using any feasible default on empty feasible leaves) attains $q^r W(D',n-r,m-r)$. $\square$

**Bitwise agreement and clipped-median optimality.** Suppose the reference masks are strictly nested under bitwise inclusion, the first $M$ masks up to cardinality $L$ are attainable by feasible students, and every feasible student predicts at most $L$ positive bits. At any nonempty leaf $I$, relative to the all-zero mask, setting bit $i$ to $1$ changes total agreement across $I$ by $2v_i - |I|$, where $v_i$ is the number of worlds in $I$ with bit $i=1$. Ordering bits by first appearance along the nested chain makes $v_i$ nonincreasing, so the strictly positive gains form precisely the lower median mask of $I$, and clipping that mask at cardinality $L$ retains the top $\min(\text{median size}, L)$ positive gains. Because every mask up to size $L$ in the chain is attainable, this clipped lower median is simultaneously attainable and optimal even against arbitrary binary masks of cardinality $\le L$ outside the library, proving sharpness of the cardinality relaxation of Theorem D on every leaf.

### 5.1. Public UCI Digits Instance

Starting from the released Digits network and the four target minibatches of §4.3, we form 25 reference checkpoints on the original batch order (permutation 0) over four steps at constant rates with numerators `[39, 40, 41, 43, 44, 46, 48, 49, 50, 51, 53, 56, 59, 60, 61, 62, 63, 66, 67, 74, 78, 82, 85, 93, 96]` over $4{,}096$. Directed singleton enclosures certify every target bit and confirm a strictly nested chain of 25 distinct masks with sizes `[7, 11, 12, 14, 18, 19, 20, 23, 26, 27, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]`.

We index the 25 worlds over $\mathbb{F}_5$ with $e=1$, $U=C=(x,y)$, $H=(C,A)$, $A\in\mathbb{F}_5$, ordering

$$D=\bigl((0,0),(1,0),(0,1),(2,2),(0,4)\bigr),\qquad D'=D\setminus\{(0,4)\},$$

with $A=0,\dots,4$ varying fastest so the first 20 masks (sizes $\le 41$) occupy $D'\times\mathbb{F}_5$ and the five largest masks (sizes $42\text{--}46$) occupy $\{(0,4)\}\times\mathbb{F}_5$. One world is drawn uniformly and hidden. The student may query linear forms $c_1 x + c_2 y + c_3 A \bmod 5$ (costing a premium when $c_3\ne 0$), then train both layers for four steps using any of the **23 alternative permutations** (orders 1–23) of the four target minibatches and any constant rate $\eta\in[0,1/16]$, subject to retaining at least **378/404** non-threes.

Using Theorem C across all 23 orders (`experiment.py`, `exclude`), directed integer interval covers terminate in **2,320 total boxes** (`[128, 108, 114, 114, 116, 100, 104, 92, 100, 104, 104, 88, 72, 86, 80, 68, 72, 108, 108, 114, 114, 112, 114]`), certifying that every admissible student predicts class 3 on at most **41** of the 46 target images. Conversely, explicit certified student witnesses (order indices `[2, 1, 1, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1]`, rate numerators `[39, 40, 41, 44, 44, 46, 48, 49, 50, 51, 53, 56, 59, 60, 61, 62, 63, 67, 67, 74]` over $4{,}096$, all certifying $\ge 379$ retain hits) realize all 20 masks in $D'\times\mathbb{F}_5$.

### 5.2. Sharp Joint Values and Adaptive Separation

At budget $(n,m)=(2,1)$:
- A world-informed trained student matches the 20 feasible masks (**20/25**).
- Unrestricted decoding on all 25 worlds achieves $5\cdot 4 = \mathbf{20/25}$ (via $A$ and $x+2y$, which takes 4 distinct values on $D$).
- For the trained student, the restricted-product corollary gives $5\cdot 3 = \mathbf{15/25}$, because $D'$ is the four-point obstruction $D_4$ of Theorem B. Reading $A$ and $x+2y$ and training to one feasible representative per nonempty bin attains $15/25$. Thus even the smaller of the two standalone ceilings overstates the joint optimum by **five worlds**.

| Questions / premium $(n,m)$ | Whole masks: free / trained (of 25) | Bitwise agreements: free / trained (of 1,150) |
|---|---:|---:|
| $0 / 0$ | $1\ /\ 1$ | $905\ /\ 905$ |
| $1 / 0$ | $4\ /\ 3$ | $1{,}090\ /\ 1{,}081$ |
| $1 / 1$ | $5\ /\ 5$ | $1{,}090\ /\ 1{,}081$ |
| $2 / 0$ | $5\ /\ 4$ | $1{,}103\ /\ 1{,}094$ |
| $2 / 1$ fixed bank | $20\ /\ 15$ | $1{,}124\ /\ 1{,}109$ |
| $2 / 1$ adaptive | $20\ /\ 15$ | $1{,}137\ /\ 1{,}122$ |
| $3 / 1$ or world-informed | $25\ /\ 20$ | $1{,}150\ /\ 1{,}135$ |

Each column is optimized independently across all 31 projective directions in $\mathbb{F}_5^3$ (`experiment.py`, `game`). In every row, the cardinality-41 relaxation matches the 20-witness trained optimum identically. For bitwise agreement at $(2,1)$, the sharp trained adaptive optimum is **1,122/1,150**—strictly below both unrestricted adaptive decoding (**1,137**) and world-informed training (**1,135**), and **13 bits higher** than the best fixed two-question trained bank (**1,109**). One attaining policy asks $x+3y$ first; on reply $3$ (which merges two 5-world common blocks) it asks the free question $x$ to separate them (scoring $447$ agreements), and on the remaining replies it spends its premium to ask $A$ (scoring $230+230+215$, totaling $1{,}122$).

## 6. Related Work and Limitations

Our setting targets **capability recovery under concrete observation and update budgets**, distinct from distributional dataset deletion relative to retraining from scratch [19, 20, 21, 22]. The §1 Shannon baseline recovers the inverted privacy-utility tradeoff of Zamani, Oechtering, and Skoglund [23, Corollary 6], while §3 parallels linear-information nullspace bounds [25]. Related privacy-utility, zero-error, and helper-coding literature [15, 16, 17, 18, 24] addresses general channels or decoder-only side information, whereas Theorem A handles adaptive linear forms over arbitrary nonlinear release cells with two pathwise budgets. Over finite fields, linear hashing [27, 28] bounds maximum bucket load rather than adaptive multi-round sum of winning label masses, and parity decision trees [29] study Boolean functions rather than vector-valued promise cells with feasible-action restrictions.

On the neural side, Theorem C builds directly on interval gradient propagation in Abstract Gradient Training [26, §§5–6, 10], shifting uncertainty to recovery learning-rate schedules and batch permutations after a fixed edit and coupling reachable logits with posterior world counts (Theorem D). Consistent with Rosati et al. [14], our neural bounds condition explicitly on released weights, architecture, loss, data stream, and step-size family rather than release mutual information alone.

**Scope limitations.**
1. *Model and optimizer scope:* Theorem C and the Digits experiments cover a 2,400-parameter two-layer ReLU classifier, squared loss, plain SGD without momentum, four minibatches, and constant rates in $[0,1/16]$ (plus narrow local time-varying bands and single sensitivity witnesses). Certifying transformer fine-tuning, Adam, RMU [2], or TAR [5] requires modeling and enclosing their actual transitions.
2. *Extremal benchmark design:* In §5, the uniform prior, linear metadata interface, reserved teacher order, and index ordering are deliberately constructed. Specifically, placing the five neurally infeasible masks at the fifth common point $(0,4)$ aligns neural infeasibility with the four-point obstruction $D_4$, making $15/25$ an extremal separation illustrating Theorem A rather than a typical-case estimate for arbitrary experiment logs.
3. *Formal verification boundary:* All algebraic, protocol-elimination, real-interval, and double-counting theorems are proved in Lean 4.33.0 (`--trust=0`, axioms `propext`, `Classical.choice`, `Quot.sound`). Directed `int64` interval execution, subdivision covers, dataset loading, and finite DP evaluation live in `experiment.py` outside the Lean kernel (with explicit overflow and grid-exhaustion assertions).

## Appendix: Diagonal-Gate Illustration

For a frozen representation with known calibration $1$ and shared target/benign outputs $a_i g_i, b_i g_i$, updating each scalar gate $g_i$ by $\eta_i$ times the derivative of $\frac{1}{2}(b_i g_i - b_i)^2$ with **independent per-mode** rates $\eta_i\in[0,L]$ gives exact minimum target risk after $k$ steps:

$$\sum_i (a_i g_i - a_i)^2 \max(0,\, 1 - L b_i^2)^{2k}.$$

Each residual scales by $1-\eta_i b_i^2$, minimized at the capped reciprocal curvature; modes with $b_i=0$ remain unchanged (`Unlearning/Dynamics.lean` proves threshold times, the homogeneous logarithmic law, and one-example recovery). With $a=(1,1)$, $b=(1,2)$, $g=(0,0)$, and $L=1$, independent rates $(1,1/4)$ restore both modes in one step, whereas a **single shared** rate yields

$$(1-\eta)^2 + (1-4\eta)^2 = \frac{9}{17} + 17\left(\eta - \frac{5}{17}\right)^2,$$

so the minimum one-step risk is $9/17$ at $\eta=5/17$ (`Unlearning/Checks.lean`, `shared_rate`). Unknown labels, chosen scalar derivatives, and shared minibatch SGD updates represent three distinct resources.

## References

1. X. Qi, Y. Zeng, T. Xie, P.-Y. Chen, R. Jia, P. Mittal, and P. Henderson, *Fine-tuning Aligned Language Models Compromises Safety, Even When Users Do Not Intend To!*, ICLR 2024. https://arxiv.org/abs/2310.03693
2. N. Li et al., *The WMDP Benchmark: Measuring and Reducing Malicious Use With Unlearning*, 2024 (rev. 2026). https://arxiv.org/abs/2403.03218
3. J. Łucki, B. Wei, Y. Huang, P. Henderson, F. Tramèr, and J. Rando, *An Adversarial Perspective on Machine Unlearning for AI Safety*, TMLR, 2024 (rev. 2025). https://arxiv.org/abs/2409.18025
4. A. Sheshadri et al., *Latent Adversarial Training Improves Robustness to Persistent Harmful Behaviors in LLMs*, 2024 (rev. 2025). https://arxiv.org/abs/2407.15549
5. R. Tamirisa et al., *Tamper-Resistant Safeguards for Open-Weight LLMs*, ICLR 2025. https://arxiv.org/abs/2408.00761
6. X. Qi, B. Wei, N. Carlini, Y. Huang, T. Xie, L. He, M. Jagielski, M. Nasr, P. Mittal, and P. Henderson, *On Evaluating the Durability of Safeguards for Open-Weight LLMs*, ICLR 2025. https://proceedings.iclr.cc/paper_files/paper/2025/file/9d3a4cdf6f70559e8c6fe02170fba568-Paper-Conference.pdf
7. Z. Che et al., *Model Tampering Attacks Enable More Rigorous Evaluations of LLM Capabilities*, 2025. https://arxiv.org/abs/2502.05209
8. K. O'Brien et al., *Deep Ignorance: Filtering Pretraining Data Builds Tamper-Resistant Safeguards into Open-Weight LLMs*, ICLR 2026. https://arxiv.org/abs/2508.06601
9. N. Belrose, D. Schneider-Joseph, S. Ravfogel, R. Cotterell, E. Raff, and S. Biderman, *LEACE: Perfect Linear Concept Erasure in Closed Form*, 2023 (rev. 2025). https://arxiv.org/abs/2306.03819
10. M. Ding, R. Sharma, C. Chen, J. Xu, and K. Ji, *Understanding Fine-tuning in Approximate Unlearning: A Theoretical Perspective*, 2024 (rev. 2025). https://arxiv.org/abs/2410.03833
11. T. Qian, V. Suriyakumar, A. Wilson, and D. Hadfield-Menell, *Layered Unlearning for Adversarial Relearning*, 2025. https://arxiv.org/abs/2505.09500
12. S. A. Siddiqui, A. Weller, D. Krueger, G. K. Dziugaite, M. C. Mozer, and E. Triantafillou, *From Dormant to Deleted: Tamper-Resistant Unlearning Through Weight-Space Regularization*, 2025 (rev. 2026). https://arxiv.org/abs/2505.22310
13. X. Yin, J. Liu, Z. Chen, and C.-H. Cheng, *Crossing the Margin Cliff: Toward Relearn-Robust LLM Unlearning via Margin Calibration*, 2026. https://arxiv.org/abs/2607.27836
14. D. Rosati, A. Carbo, A. Dadsetan, H. Huang, M. Young, S. Majumdar, F. Rudzicz, and H. Sajjad, *Removing Information Content Does Not Certify Tamper Resistance in Open-Weight Models*, 2026. https://arxiv.org/abs/2610.09004
15. B. Rassouli and D. Gündüz, *On Perfect Privacy*, 2017 (rev. 2021). https://arxiv.org/abs/1712.08500
16. S. Asoodeh and F. Calmon, *Bottleneck Problems: Information and Estimation-Theoretic View*, 2020. https://arxiv.org/abs/2011.06208
17. N. Charpenay, M. Le Treust, and A. Roumy, *On the Additivity of Optimal Rates for Independent Zero-Error Source and Channel Problems*, 2024 (rev. 2025). https://arxiv.org/abs/2407.02281
18. S. Watanabe, S. Kuzuoka, and V. Y. F. Tan, *Non-Asymptotic and Second-Order Achievability Bounds for Coding With Side-Information*, 2013 (rev. 2014). https://arxiv.org/abs/1301.6467
19. A. Ginart, M. Y. Guan, G. Valiant, and J. Zou, *Making AI Forget You: Data Deletion in Machine Learning*, NeurIPS 2019. https://arxiv.org/abs/1907.05012
20. L. Bourtoule et al., *Machine Unlearning*, IEEE S&P 2021. https://arxiv.org/abs/1912.03817
21. A. Sekhari, J. Acharya, G. Kamath, and A. T. Suresh, *Remember What You Want to Forget: Algorithms for Machine Unlearning*, NeurIPS 2021. https://arxiv.org/abs/2103.03279
22. S. Neel, A. Roth, and S. Sharifi-Malvajerdi, *Descent-to-Delete: Gradient-Based Methods for Machine Unlearning*, ALT 2021. https://arxiv.org/abs/2007.02923
23. A. Zamani, T. J. Oechtering, and M. Skoglund, *On the Privacy-Utility Trade-off With and Without Direct Access to the Private Data*, 2022. https://arxiv.org/abs/2212.12475
24. D. Takeuchi and S. Watanabe, *Tight Exponential Strong Converse for Source Coding Problem with Encoded Side Information*, 2022 (rev. 2024). https://arxiv.org/abs/2209.10275
25. E. Novak and H. Woźniakowski, *Tractability of Multivariate Problems, Volume I: Linear Information*, EMS Tracts in Mathematics, 2008. https://web.maths.unsw.edu.au/~josefdick/preprints/Novak_Wozniakowski_book_1.pdf
26. P. Sosnin, M. Wicker, J. Collyer, and C. Tsay, *Abstract Gradient Training: A Unified Certification Framework for Data Poisoning, Unlearning, and Differential Privacy*, JMLR 27(1–58), 2026. https://jmlr.org/papers/volume27/25-2206/25-2206.pdf
27. N. Alon, M. Dietzfelbinger, P. B. Miltersen, E. Petrank, and G. Tardos, *Linear Hash Functions*, JACM 46(5):667–683, 1999. https://web.math.princeton.edu/~nalon/PDFS/linhash13.pdf
28. V. M. Kumar and G. Mon, *List Decoding, Linear Hashing, and Furstenberg over $\mathbb{F}_q$*, 2026. https://arxiv.org/abs/2609.17020
29. N. S. Mande, S. Sanyal, and S. Sherif, *One-Way Communication Complexity and Non-Adaptive Decision Trees*, 2021 (rev. 2022). https://arxiv.org/abs/2105.01963
