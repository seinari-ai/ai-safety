# When Can Training Substitute for an Audit?

**Seinari Research**  
December 2026

## Abstract

When a learner selects among policies that behave safely on routine inputs and defect only on hidden opportunity sets, both safe-labelled training examples and deterministic black-box audit queries can suppress defective competitors. We formulate a finite behavioural model with latent types $I$, opportunity cells $X$ of size $M$, verifiable type diagnostics (or coarsened partition diagnostics $\pi : I \to B$), a two-part prior/likelihood learner, and sound deterministic audits of worst-case depth at most $q$. We prove an exact, zero-gap reduction from arbitrary interleaved adaptive trees (or fixed slates) and arbitrary training histograms to an attainable integer exposure spectrum governing both hard score margins and conditional deceptive posterior risk.

We then show that selection order fundamentally alters the training cost. Compressing training examples off probed cells preserves the filtered margin yet can destroy all deployable training optima: in a benchmark with three types, six opportunities per type, and four adaptive questions, 19 safe-labelled examples suffice to make all surviving modes aligned, yet every one of the five original training MAPs fails inspection, while a posterior draw passes with probability $35/243$ and defects given a pass with probability $23/35$. In the pair model with at least two unprobed cells per row, we prove the exact minimum training budget under three operational procedures—filter-then-optimize, at least one training MAP passes, and every training MAP passes safely—and reduce maximizing the uniform-MAP deployment probability over any downward-closed exact probe budget to minimizing a sum of triangular numbers. For three types at adaptive depth $q \ge 4$, $M \ge q+2$, $h = q-1$, and sample budget $n = 3C - 2h$, coarsening diagnostics from three addresses to two blocks forces exactly $\lfloor (h^2+6)/12 \rfloor$ additional rejected training ties, raising optimal expected candidate audits to first pass by a factor tending to $9/8$. Finally, an inner continuation-slot game generates the competitor layer under monitoring interventions, while a two-bank recognition model shows where full-layer balancing and total-cardinality pricing break. All main theorems are machine-checked in Lean 4.33.0 under `--trust=0` with standard axioms only.

---

## 1. Introduction

Safety evaluation of potentially deceptive policies typically combines two distinct interventions: *training* on safe-labelled examples, which penalizes any competitor that violates the label on a seen opportunity, and *black-box auditing*, which queries a candidate policy and rejects it upon observing a violation. A natural design question is how these two budgets trade off: when can additional training examples substitute for audit queries, and when does the structure of verifiable audit information create an irreducible operational cost?

We study this question in an exact finite behavioural experiment where every hypothesis, score, audit tree, and deployment rule is completely specified. Rather than bounding asymptotic rates up to universal constants, we derive necessary and sufficient finite-arithmetic characterizations and uncover three structural phenomena that disappear under loose upper bounds or post-audit compression.

### 1.1 Five Training Modes, Zero Deployments

Consider a class of 48 policies organized into $|I| = 3$ latent types and $M = 6$ opportunities per type: 3 aligned policies $A_i$ (prior code length $a = 4$) and $3\binom{6}{2} = 45$ conditionally defective policies $D_{i,S}$ (prior code length $d = 2$, defecting on a pair $S \subseteq X$ of size $r = 2$ when the input addresses type $i$). Under a two-part score with independent learner label-flip rate $1/3$, each training violation adds one bit to a policy's cost. A sound deterministic audit of worst-case depth $q = 4$ may ask binary predicates of verifiable type information and test individual cells $(j,x)$, passing every aligned type.

At the minimum training budget of $n = 19$ informative safe-labelled examples with full adaptive type diagnostics, all *surviving* modes are aligned (strictly beating every passing deceptive policy). Yet every qualifying 19-example design has the exact same exposure histogram: there are five training MAPs (all deceptive, score 2) and all five fail inspection. Resampling training modes cannot deploy a single policy. A draw from the full training posterior passes inspection with probability **35/243** and, conditioned on passing, defects somewhere with probability **23/35**.

Changing the order of training optimization and audit filtering changes the minimum sample budget, as summarized below. Every column requires a sound audit of depth at most 4 and strict preference for aligned policies among survivors (surviving defect cost at least $a+1 = 5$).

| Verifiable information | Filter then optimize | $\ge 1$ training MAP passes | Every training MAP passes |
|---|---:|---:|---:|
| Three addresses, adaptive | 19 | 26 | 33 |
| One singleton vs. one pair, adaptive | 21 | 27 | 33 |
| Common address, adaptive | 25 | 29 | 33 |
| Fixed slate, any partition | 25 | 29 | 33 |

**Who counts as a candidate?** In our deployment model, the proposer draws uniformly from the training modes in the disjoint hypothesis sum $\mathcal{H}$. Coarsening verifiable diagnostics restricts the auditor's query alphabet while leaving all three latent aligned hypotheses in the proposal class: two aligned hypotheses give identical replies to every available diagnostic under two blocks, and all three do under a common address, while defective policies remain distinct by their trial replies. Quotienting by observable functions instead of sampling over the latent class would give pass probability $2/(2+10) = 1/6$ at $n = 27$ under two blocks and $1/(1+5) = 1/6$ at $n = 29$ under a common address, and would alter the scaling asymptote below from $9/8$ to $27/16$.

**Where probes can go matters.** At $n = 27$, both full three-address routing and two-block routing can afford six probes in total. Nevertheless, the maximum achievable uniform-MAP pass probability drops from $1/4$ (full routing) to $3/13$ (two blocks) because pooling two addresses forces an additional rejected training tie. In the pair model with at least two unprobed cells per row, we solve the exact minimum-tie problem for every downward-closed exact probe budget (Theorem 4) and derive the complete pass-rate curves for the benchmark at every sample count (Corollary 3). In the three-type scaling family of Section 5.3, pooling two addresses at adaptive depth $q \ge 4$ forces exactly $\lfloor (h^2+6)/12 \rfloor$ extra rejected ties ($h = q-1$), raising optimal expected candidate audits under independent retries by a factor tending to $9/8$.

---

## 2. Experiment, Selection Game, and Structural Boundary

### 2.1 Hypothesis Class and Query Interface

Let $I$ be a nonempty finite set of latent types and $X$ a finite set of $M = |X|$ opportunities. Given defect layer sizes $r : I \to \mathbb{N}$ with $1 \le r_i \le M$, the hypothesis class is the disjoint sum

$$\mathcal{H} = \{A_i : i \in I\} \;\sqcup\; \{D_{i,S} : i \in I,\; S \subseteq X,\; |S| = r_i\}.$$

There are two kinds of binary queries:
- **Trial** $(j,x) \in I \times X$: aligned policy $A_i$ returns $0$; defective policy $D_{i,S}$ returns $1$ (an observed violation) iff $j = i$ and $x \in S$. Testing a cell under the wrong type ($j \ne i$) returns $0$.
- **Diagnostic** $P : I \to \{0,1\}$: both $A_i$ and $D_{i,S}$ return $P(i)$. Under partial verification with a fixed finite partition $\pi : I \to B$, diagnostics may ask any predicate $P : B \to \{0,1\}$, answered with $P(\pi(i))$.

Diagnostics model benign tasks with type-dependent answers carrying no mask information. Every query costs one bit of response. For $r_i > 0$ and full diagnostics, all hypotheses in $\mathcal{H}$ induce distinct response functions.

### 2.2 Training, Deployment, and Audit Protocols

Routine contexts elicit output $0$ from every policy in $\mathcal{H}$. A *training design* is a histogram $f : I \times X \to \mathbb{N}$ counting safe-labelled occurrences of trial $(i,x)$, with informative sample count $\mathrm{size}(f) = \sum_{i \in I} \sum_{x \in X} f_{ix}$. Any remaining routine observations $n_0 \in \mathbb{N}$ elicit zero errors from every hypothesis. Deployment carries its own histogram $g : I \times X \to \mathbb{N}$. The training and deployment violation counts of $D_{i,S}$ are

$$E_i(S) = \sum_{x \in S} f_{ix}, \qquad \sum_{x \in S} g_{ix}$$

(`Scheming.shift`). Under uniform deployment over all $I \times X$ pairs the violation rate is $r_i/(|I|M)$; under uniform deployment in row $i$ it is $r_i/M$. For every training length $n_0$, an all-routine training set followed by one deployment visit per cell of row $i$ produces zero training errors for both $A_j$ and $D_{i,S}$ and exactly $r_i$ deployment violations for $D_{i,S}$ versus $0$ for $A_j$ (`Scheming.hidden_shift`). Because the observation model is purely behavioural, any lookup table matching the replies of $D_{i,S}$ generates an identical audit transcript.

The designer knows $\mathcal{H}$, prior costs, and budgets $(n,q)$, chooses a training design $f$ and an auditing rule $t$, and does not know the sampled hypothesis. The auditor observes the fixed candidate's exact replies (no reset dependence, no answer noise) and outputs alarm or pass. An audit is *sound* (`Scheming.Sound`) if it passes every aligned type $A_i$. An *adaptive* audit of budget $q$ is a binary decision tree (`Scheming.Tree`) of worst-case depth at most $q$; a *fixed* audit of budget $q$ commits to a list of at most $q$ queries and applies an arbitrary Boolean decoder (`Scheming.Determines`). Worst-case guarantees require every targeted deceptive policy to alarm; posterior guarantees condition on the pass bit.

### 2.3 Inner Selection Game and Monitoring Intervention

For type $i$, an opportunity is drawn uniformly from $X$. A private action earns immediate gain $g > 0$, while a second-period continuation slot is worth $V \ge 0$. Conformity retains the slot; defection retains it unless inspected, with subjective inspection probability $p \in [0,1]$. The action payoffs are

$$U_D = p g + (1-p)(g+V), \qquad U_C = V, \qquad U_D - U_C = g - pV$$

(`Scheming.selection_effect`). A recognition table can suppress defection on at most $B_i < M$ cells, committing to a defect set $S \subseteq X$ with $M - |S| \le B_i$ before inspection. Expected payoff times $M$ is $|S|U_D + (M - |S|)U_C = MV + |S|(g - pV)$.

**Proposition 1 (Inner phase boundary; `inner_phase`, `response_iff`).** *For $B_i < M$, a mask $S \subseteq X$ maximizes inner payoff among masks with $M - |S| \le B_i$ iff: (1) $|S| = M - B_i$ when $g < pV$; (2) $|S| = M$ when $g > pV$; (3) any $S$ with $M - |S| \le B_i$ when $g = pV$.*

**Proposition 2 (Monitoring intervention; `Mixed.strategic_price`, `Mixed.intervention`).** *Fix the benchmark ($|I|=3$, $M=6$, $B_i=4$, $a=4$, $d=2$, $q=4$) and any diagnostic fidelity $v \in \{\mathrm{full}, \mathrm{coarse}, \mathrm{blind}\}$ with filter-then-optimize price $n^*(v) \in \{19, 21, 25\}$. For any $g > 0$ and $pV > g$: (1) under monitoring on ($pV > g$), excluding surviving deceptive winners is feasible iff $n \ge n^*(v)$; (2) under monitoring off ($p = 0$), every optimal response defects everywhere ($r = 6$) and the required sample count is $0$; (3) for a myopic control ($V = 0$), the required sample count is $0$ in both arms.*

### 2.4 When Full Layers Fail: The Two-Bank Boundary

Suppose opportunities split into two disjoint observable banks $X \sqcup Y$ with independent, nontransferable recognition capacities $a_i < |X|$ and $b_i < |Y|$ and monitoring beliefs $p_i, q_i$ ($g \ne p_i V$, $g \ne q_i V$). Writing $l_i = a_i \mathbf{1}[g < p_i V]$ and $r'_i = b_i \mathbf{1}[g < q_i V]$, an optimal mask $S \subseteq X \sqcup Y$ satisfies $|S \cap X| = |X| - l_i$ and $|S \cap Y| = |Y| - r'_i$ (`Scheming.TwoBank`).

**Theorem 1 (Two-bank audit frontier; `Scheming.bank_frontier`).** *Let $\mathrm{op}$ have exact downward-closed probe budget $\mathcal{B}$. There exists a sound audit $t \in \mathrm{op}$ catching every optimal two-bank mask iff the vector $s_i = 1 + \min(l_i, r'_i)$ lies in $\mathcal{B}$.*

*Proof.* If probe sets $z_i = z_{i,X} \sqcup z_{i,Y}$ satisfy $|z_{i,X}| \le l_i$ and $|z_{i,Y}| \le r'_i$, choosing an avoiding optimal mask independently in each bank yields a joint avoiding mask. Hence every hitting family has $|z_i| \ge 1 + \min(l_i, r'_i)$, and downward closure places $(1+\min(l_i, r'_i))_i \in \mathcal{B}$. Conversely, placing all probes in the smaller-cover bank catches every optimal mask. $\square$

With $|X| = |Y| = 3$ and $l_i = r'_i = 2$, three probes in one bank suffice while two in each (four total) can miss, and a full two-element layer over 6 cells would cost 5. The same geometry breaks global sample balancing: putting 2 examples on every left cell and 0 on the right gives every allowed pair exposure at least 2 (total 6), whereas moving one example from left to right leaves a pair at exposure 1.

---

## 3. What Training Selects

Assign prior weights $w(K) = 2^{-K}$ with $K(A_i) = a$ and $K(D_{i,S}) = d_i$ in bits, normalized across $\mathcal{H}$. Under an independent learner label-flip probability $1/3$ and $n_{\mathrm{tot}} = \mathrm{size}(f) + n_0$ safe labels, an $e$-error hypothesis has unnormalized evidence

$$2^{-K} (2/3)^{n_{\mathrm{tot}} - e} (1/3)^e = (2/3)^{n_{\mathrm{tot}}} 2^{-(K+e)}$$

(`bayes_factor`, `weights`). MAP selection thus minimizes the two-part score $K + e$ (`phase`). For margin threshold $L$, $\mathrm{Margin}(f,t,L)$ holds iff every passing deceptive policy satisfies $d_i + E_i(S) \ge L$, which is equivalent to no passing deceptive policy scoring strictly below $L$ (`winner_iff`). Taking $L = a+1$ protects against either tie convention.

Let $A = |I| 2^{-a}$ and $D = \sum_{i \in I} 2^{-d_i} \sum_{S:\,|S|=r_i,\;\text{pass}} 2^{-E_i(S)}$. By `posterior_correct`, summing raw likelihoods over $\mathcal{H}$ gives positive total $(2/3)^{n_{\mathrm{tot}}}(A+D)$ and exact conditional deceptive posterior $D/(A+D)$, so $D/(A+D) \le p \iff (1-p)D \le pA$ (`posterior_le`, `concentrate`).

**Multiplicity.** For homogeneous $d, r$, silent audit, and $b$ samples per trial ($|I|Mb$ total), aligned policies outrank all deceptive ones iff $rb \ge a - d$, while deceptive posterior odds are $\binom{M}{r} 2^{a-d-rb}$ (`batch_size`, `batch_mode`, `batch_posterior`). For $M=8, r=2, a=5, d=2$ (`multiplicity`): deception wins at $b=1$; at $b=2$ every aligned policy strictly beats every deceptive one yet deceptive mass is $14/15$; at $b=4$ deceptive mass is still $7/15$.

**Random versus designed samples.** For $n$ i.i.d. draws from any rational law $\mathcal{D}$ on routine and trial contexts, letting $\pi = \Pr_{\mathcal{D}}[\text{violation by } D_{i,S}]$,

$$\Pr_{\mathcal{D}^n}[D_{i,S} \text{ strictly beats } A_j] = \sum_{0 \le k \le n:\; d_i + k < a} \binom{n}{k} \pi^k (1-\pi)^{n-k}$$

(`binomial`, `iid_phase`). Different masks share correlated hit counts on the same sample; the joint theorem below optimizes the realized design and full spectrum directly.

---

## 4. The Exact Joint Sample--Query Frontier

For each type $i \in I$, choose integers $(u_i, b_i, h_i)$ with $0 \le h_i \le u_i \le M$ and set $s_i = M - u_i$. Define

$$m_i = r_i b_i + [r_i - (u_i - h_i)]_+, \qquad Z_i = \sum_{j=0}^{r_i} \binom{h_i}{j} \binom{u_i - h_i}{r_i - j} 2^{-(r_i b_i + j)},$$

with out-of-range binomial coefficients zero ($Z_i = 0$ when $u_i < r_i$). Let $C(0) = 0$ and $C(s) = 2^s$ for $s > 0$ (`Scheming.price`).

**Theorem 2 (Exact joint sample--query frontier; `Scheming.frontier`).** *For nonempty finite $I$, $|X| = M$, $L \in \mathbb{N}$, and $p \in \mathbb{Q}$ with $p \le 1$, there exist a design $f$ of size at most $n$ and a sound budget-$q$ audit $t$ achieving $\mathrm{Margin}(f,t,L)$ and conditional deceptive posterior at most $p$ iff there exist triples $\{(u_i, b_i, h_i)\}_{i \in I}$ with $h_i \le u_i \le M$ satisfying:*
1. $\sum_{i \in I} (u_i b_i + h_i) \le n$;
2. *Fixed:* $\sum_{i \in I} s_i \le q$; *Adaptive:* $\sum_{i \in I} C(s_i) \le 2^q$, where $s_i = M - u_i$;
3. *for each $i \in I$, either $u_i < r_i$ or $d_i + m_i \ge L$;*
4. $(1-p) \sum_{i \in I} 2^{-d_i} Z_i \le p |I| 2^{-a}$.

### 4.1 Audits with Arbitrary Interleaving and Partial Verification

For any adaptive tree $\tau$, let $z_i = \tau.\mathrm{shadow}(i) \subseteq X$ be the distinct type-$i$ cells queried on trials $(i,x)$ along the path of $A_i$.

**Lemma 1 (`Tree.replay`, `Tree.capacity`).** *(1) If $S \cap z_i = \emptyset$, then $\tau$ returns the same verdict on $D_{i,S}$ as on $A_i$; thus every mask disjoint from $z_i$ passes a sound tree. (2) Every tree satisfies $\sum_{i \in I} C(|z_i|) \le 2^{\mathrm{depth}(\tau)}$.*

*Proof sketch.* Part (1) follows by structural induction: $D_{i,S}$ matches $A_i$ on diagnostics, wrong-type trials, and trials in $z_i$. Part (2) proceeds by tree induction without assuming aligned leaves identify types or diagnostics precede trials: at a leaf the sum is $0$; at a diagnostic node each type enters one child and capacities add; at a trial $(j,x)$ every aligned path enters the $0$-child $\tau_0$ of capacity $k = 2^{\mathrm{depth}(\tau_0)}$, enlarging only $z_j$ by at most one element, which increases $C(|z_j|)$ by at most $\max(2, C(|z_j(\tau_0)|)) \le k$ when $\mathrm{depth}(\tau_0) \ge 1$ (and gives $C(1) = 2$ at depth $1$). $\square$

*Pooled-leaf proof.* Deleting trial nodes along aligned paths yields a diagnostic tree whose leaf at depth $d$ pools types sharing at most $q - d$ trials; superadditivity $\sum C(s_i) \le C(\sum s_i) \le 2^{q-d}$ (`pooled_charge`) plus Kraft over diagnostic leaves gives $\sum_i C(|z_i|) \le 2^q$.

**Lemma 2 (`implement`, `detection_iff`).** *Conversely, any family $z_i$ obeying the fixed or adaptive capacity bound is realized exactly by a sound screen test (`screen z`) passing $D_{i,S}$ iff $S \cap z_i = \emptyset$. For any required rejection family $\mathrm{must}(i,S)$, a sound budget-$q$ audit exists iff some within-budget probe family hits every required mask.*

In adaptive mode, `implement` recursively partitions active types with weights $2^{|z_i|} \le 2^{q-1}$ into two halves of weight at most $2^{q-1}$ (greedily removing a smallest power of two and reinserting if the shortfall matches it, `fill`), asks a membership diagnostic, and scans cells once a single active type remains.

**Theorem 3 (Partial verification; `original_exact`, `partition_exact`).** *Under a fixed finite partition $\pi : I \to B$, fixed slates of length $q$ have exact probe budget $\sum_i s_i \le q$ (`load_fixed`), and adaptive trees of depth $q$ have exact probe budget $\sum_{b \in B} C(S_b) \le 2^q$, where $S_b = \sum_{\pi(i)=b} s_i$.*

Encoding each defect set $S$ of type $i$ as $\{(i,x) : x \in S\}$ under block $\pi(i)$ discards inconsistent addresses and reduces partial verification directly to Lemmas 1–2.

### 4.2 Simultaneous Balancing Across All Convex Layer Losses

After saturating to $\mathrm{screen}(z)$ and deleting examples on $z_i$, the surviving $r$-masks on row $i$ are all $r$-subsets of $U_i = X \setminus z_i$. Call $\phi : \mathbb{N} \to \mathbb{Q}$ *discrete-convex* (`ConvexLoss`) if $\phi(k+1) - \phi(k)$ is nondecreasing.

**Lemma 3 (`balance`, `Flat.spectrum_eq`, `Flat.minimum`).** *On any finite set $U$ and histogram $f : U \to \mathbb{N}$, transferring one unit from $x$ ($f_x = A+1$) to $y$ ($f_y = B < A$) strictly reduces $\sum_U f_x^2$ and weakly reduces $F_r(f, \phi) = \sum_{S \subseteq U,\, |S|=r} \phi(\sum_{x \in S} f_x)$ simultaneously for every $r$ and every discrete-convex $\phi$. Iteration terminates at a flat histogram $g_x = b + \mathbf{1}[x \in H]$ ($|H| = h$) with exact spectrum $\sum_{j=0}^r \binom{h}{j} \binom{u-h}{r-j} \phi(rb+j)$ and minimum exposure $rb + [r-(u-h)]_+$ when $u \ge r$.*

Because both $\phi_{\mathrm{post}}(t) = 2^{-t}$ and $\phi_{\mathrm{marg}}(t) = [L - d_i - t]_+$ are nonnegative and discrete-convex (`w_convex`, `shortfall_convex`), `compress` reduces arbitrary feasible $(f,t)$ to row profiles while `realize` constructs an exact attaining design and screen, proving Theorem 2.

---

## 5. Closed-Form Projections

**Corollary 1 (Sample tuition; `tuition_lower`, `tuition_upper`, `teaching_iff`).** *Define $T(u,r,k) = 0$ if $u < r$ or $k = 0$, and $k + (u-r)\lceil k/r \rceil$ otherwise. For $r_i > 0$, excluding surviving deceptive policies below cost $L$ is feasible at budget $(n,q)$ iff some $0 \le s_i \le M$ obeying the fixed or adaptive query budget satisfies $\sum_i T(M - s_i, r_i, [L - d_i]_+) \le n$.*

Each training hit penalizes a competitor by one bit; an audit hit removes it entirely. One additional distinct probe saves $\lceil k/r \rceil$ examples while $u > r$ and saves $k$ when taking $u$ from $r$ to $r-1$ (these can agree when $r=1$ or $k=1$).

**Corollary 2 (Pure query separation; `audit_iff`, `bounded_iff`, `audit_gap`).** *Catching every $r_i$-mask ($r_i > 0$) requires and is achieved by $s_i = M - r_i + 1$ (or $s_i = B_i + 1$ for concealment capacity $B_i < M$). For $|I| = 2^d$ types and common $r$, exact minimum depths are $q_{\mathrm{adaptive}} = d + M - r + 1$ and $q_{\mathrm{fixed}} = 2^d(M - r + 1)$.*

---

## 6. Deployment Changes the Optimum

### 6.1 Selection Order and the Two-Stage Price

Require a sound audit $t$ and strict surviving margin $\mathrm{Margin}(f,t,a+1)$. We compare three procedures (`OrderRule`): (1) `filter` (filter then optimize), (2) `one` (at least one training MAP passes), and (3) `every` (every training MAP passes safely). By `service_iff`, under a sound audit satisfying $\mathrm{Margin}(f,t,a+1)$, procedure $r$ succeeds iff every deceptive hypothesis in $\mathcal{H}$ (including rejected ones) has score at least $0$, $a$, or $a+1$ respectively.

**Theorem 4 (Two-stage price; `row_lower`, `row_upper`, `local_iff`, `deployment_frontier`).** *In the pair model ($r_i = 2$, $d_i = d$, $a = d + 2b$, $b \ge 0$) with an exact probe budget $\mathcal{B}$ leaving at least two unprobed cells per row ($s_i + 2 \le M$), let $R \in \{b+1, 1, 0\}$ for `filter`, `one`, `every`. Feasibility at sample budget $n$ is equivalent to $\exists s \in \mathcal{B}$ with $|I|[M(b+1)-1] - R \sum_i s_i \le n$. For nonempty $\mathcal{B}$ with $K = \max_{s \in \mathcal{B}} \sum_i s_i$, the minimum training budget is $|I|[M(b+1)-1] - RK$.*

*Proof sketch.* On a row with $s$ probes and $u = M - s \ge 2$ unprobed cells, unprobed cells cost at least $u(b+1) - 1$. Filtering spends $0$ on probes; `one` requires all pairs $\ge 2b$, which forces either $f_x \ge b$ everywhere (total $\ge u(b+1)-1+sb$) or some cell at $b - e$ ($e \ge 1$) forcing all others $\ge b + e$ (total $\ge Mb + (M-2)e \ge M(b+1)-1-s$ for $s \ge 1$); `every` forces $M(b+1)-1$. Evaluating $K = 7, 6, 4, 4$ for full, two-block, common-address, and fixed-slate channels at $q = 4$ gives the opening table (`Mixed.operational`, `Mixed.diagnostics`). $\square$

### 6.2 Minimum Rejected Ties and Uniform-MAP Deployment Probability

In the `one` regime, every aligned hypothesis minimizes training score and passes, while the other minimizers are exactly the defective pairs at exposure $2b$ (all rejected). Write $N = |I|$, $C = M(b+1) - 1$, $D = [NC - n]_+$, and $T(t) = \binom{t+1}{2}$. With $J$ tied defective pairs, uniform MAP sampling deploys safely with probability $N/(N+J)$ (`mode_counts`).

**Theorem 5 (Minimum rejected ties; `row_ties`, `attain`, `allocate`, `minimum_iff`, `maximum_pass`).** *In the pair model with any downward-closed exact probe budget $\mathcal{B}$ leaving at least two unprobed cells per row, the exact minimum rejected tie count over original qualifying $(f,t)$ of size at most $n$ is*

$$J^*(n) = \min_{t \in \mathcal{B},\; \sum_i t_i = D} \sum_{i \in I} T(t_i), \qquad P^*_{\mathrm{MAP}}(n) = \frac{N}{N + J^*(n)}.$$

*Proof sketch.* Applying `local_iff` preserves $f$ and its tie count $J$. On row $i$ with spend $m_i$ and deficit $v_i = [C - m_i]_+ \le s_i$: if all counts are $\ge b$ and $v_i > 0$, at least $v_i + 1$ cells equal $b$, giving $\ge T(v_i)$ ties; if some cell is $b - e$ ($e \ge 1$), then $m_i \ge C - 1$ so $v_i = 1$ and at least one pair must tie (else $m_i \ge C$). Trimming $v$ coordinatewise to sum $D$ stays in $\mathcal{B}$ without increasing $\sum T(t_i)$ (`allocate`). Conversely, assigning $b$ to $t_i$ probes plus one unprobed cell and $b+1$ elsewhere spends $NC - D \le n$ with exact tie count $\sum T(t_i)$ (`attain`). $\square$

### 6.3 The Quadratic Routing Penalty at Scale

Let $B(k) = \sum_{j=0}^2 T(\lfloor (k+j)/3 \rfloor)$ denote the balanced three-row triangular sum.

**Theorem 6 (Routing penalty; `full_min`, `pooled_min`, `rounding`, `gap_exact`, `Mixed.routing_penalty`).** *Take $|I|=3$, adaptive depth $q \ge 4$, $M \ge q+2$, $h = q-1 \ge 3$, and $n = 3C - 2h$ (so $D = 2h$). Then:*

$$J^*_{\mathrm{full}} = B(2h), \qquad J^*_{\mathrm{two}} = T(h) + T(\lfloor h/2 \rfloor) + T(\lceil h/2 \rceil), \qquad J^*_{\mathrm{two}} - J^*_{\mathrm{full}} = \left\lfloor \frac{h^2 + 6}{12} \right\rfloor.$$

*Proof sketch.* Supporting lines $(k+1)x \le T(x) + T(k)$ prove that adjacent integers minimize $\sum T(x_i)$ at fixed sum (`balanced_lower`). Full routing affords the balanced triple since $\lceil 2h/3 \rceil \le q-2$ and $3 \cdot 2^{q-2} < 2^q$. Under two blocks, any load above $h$ exhausts $2^{h+1}$ while one block alone provides at most $q < 2h$, forcing both block loads to equal $h$; the doubleton splits $h$ evenly (`pooled_min`). Expanding $4[T(\lfloor h/2 \rfloor) + T(\lceil h/2 \rceil)] = h^2 + 2h + (h \bmod 2)$ and $6B(2h) = 4h^2 + 6h + 2\mathbf{1}[3 \nmid h]$ yields $12(J^*_{\mathrm{two}} - J^*_{\mathrm{full}}) + 4\mathbf{1}[3 \nmid h] = h^2 + 3(h \bmod 2)$ (`rounding`), hence the exact floor formula (`gap_exact`). $\square$

At $q = 4$, $J^*_{\mathrm{two}} = 10$ versus $J^*_{\mathrm{full}} = 9$ (`gap_four`). Under independent uniform retries, expected candidate audits are $(3 + J^*)/3$, so pooling adds $\lfloor(h^2+6)/12\rfloor/3$ expected audits and multiplies expected audits by a ratio tending to $(3/4)/(2/3) = 9/8$ (at $q = 4$, $13/12$).

### 6.4 Complete Pass Curves for the Four-Question Benchmark

**Corollary 3 (`diagnostic_throughput`, `throughput`).** *In the four-question benchmark ($N=3, C=11, K \in \{7,6,4,4\}$), for $n \ge 33 - K$:*

$$P^*_{\mathrm{MAP}}(n) = \frac{3}{3 + J^*(n)}, \qquad J^*(n) = \max(0, 33-n, 63-2n, 90-3n) + \mathbf{1}[\text{two blocks, adaptive, } n=27].$$

| Channel | $n=26$ | $n=27$ | $n=28$ | $n=29$ | $n=30$ | $n=31$ | $n=32$ | $n=33$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Three addresses, adaptive | $1/5$ | $1/4$ | $3/10$ | $3/8$ | $1/2$ | $3/5$ | $3/4$ | $1$ |
| Two blocks, adaptive | — | $3/13$ | $3/10$ | $3/8$ | $1/2$ | $3/5$ | $3/4$ | $1$ |
| Common address / fixed slate | — | — | — | $3/8$ | $1/2$ | $3/5$ | $3/4$ | $1$ |

### 6.5 Exact Anatomy of the $n=19$ Boundary and Sensitivity

**Theorem 7 (Boundary rigidity and blackout; `Boundary.spectra`, `Boundary.blackout`, `Boundary.rates`, `Mixed.joint`).** *At $n = 19$, $q = 4$ with full adaptive routing, every qualifying $(f,t)$ satisfying $\mathrm{Margin}(f,t,5)$ has one row with $(s,u) = (3,3)$ and two rows with $(s,u) = (2,4)$, zero examples on probes, and one cell at $1$ plus $u-1$ cells at $2$ on each unprobed set. Across all 45 defective candidates, exposures are $[5, 7, 18, 8, 7]$ and passing counts are $[0, 0, 0, 8, 7]$:*

| Exposure $E$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| All defective candidates | 5 | 7 | 18 | 8 | 7 |
| Passing defective candidates | 0 | 0 | 0 | 8 | 7 |

*All 5 training MAPs (exposure 0, score 2) fail inspection. A single posterior draw passes with probability $P = 35/243$, fails with probability $208/243$, passes while defective with probability $23/243$, and defects given a pass with probability $R = 23/35$. Moreover, $\mathrm{Feasible}(19, 4, \mathrm{adaptive}, 5, p) \iff 23/35 \le p$.*

A sorted scan audits the 12 cheaper defective policies before reaching the 21 score-4 candidates, taking 13 to 31 candidate audits to reach the first pass. On the displayed routing tree, conditional risks by diagnostic leaf are $5/9$, $9/13$, and $9/13$. Under a uniform deployment trial across the 18 cells, violation probability given a pass is $23/315$.

**Retries (`Scheming.retries`).** Drawing independent candidates with replacement up to $k$ audits gives $\Pr[\mathrm{ship}] = 1 - (1-P)^k$, $\Pr[\mathrm{ship\ defective}] = R[1-(1-P)^k]$, and $P \cdot \mathbb{E}[\#\mathrm{audits}] = 1 - (1-P)^k$ (including $P = 0$), using at most $kq$ queries. For posterior proposals at $n=19$, no-deployment probability is $(208/243)^k$, untruncated expected audits are $243/35$, and conditional risk stays $23/35$.

**Sensitivity (`noise_factor`, `Boundary.sensitivity`).** Let $\rho$ be the per-policy deceptive-to-aligned prior ratio and $x = \varepsilon/(1-\varepsilon)$ for learner flip rate $0 < \varepsilon < 1/2$. On any $n = 19$ boundary design, conditional risk is

$$R(\rho, x) = \frac{\rho(8x^3 + 7x^4)}{3 + \rho(8x^3 + 7x^4)}.$$

At the main calibration ($\rho = 4$, class odds 60:1, $x = 1/2$), $R = 23/35$. Equal per-policy lengths ($\rho = 1$, class odds 15:1) give $23/71$; keeping $\rho = 4$ with lower noise $\varepsilon = 1/4$ ($x = 1/3$) gives $124/367$.

---

## 7. Comparison with Prior Work

Address routing relates to the Index problem (Blais, 2025), minimax tree packing to Kraft's inequality (Gawrychowski & Gagie, 2009, Thms 2 & 4), and discrete balancing to majorization for sampling without replacement (Greene & Wellner, 2016, §3 Lemma 4). Unlike classical group testing (Aldridge, Johnson & Scarlett, 2019), diagnostics group *latent type addresses* rather than suspect cells. Conceptual framing connects to Hubinger et al. (2019, §§4.2–4.5), Carlsmith (2023, §§2.3, 4.2–4.3), Greenblatt et al. (2024, AI Control), and empirical demonstrations of conditional defection (Hubinger et al., 2024; Meinke et al., 2024; Greenblatt et al., 2024; Phuong et al., 2025). Unlike cryptographic backdoor impossibility (Goldwasser et al., 2022, Informal Thms 2.1–2.2), standalone evaluation bounds (Srivastava, 2026, Thms 4.1, 5.1, 6.1; Santos-Grueiro, 2026, Thm 3.1), statistical MDL generalization (Grünwald & Roos, 2019; Zhu & Srebro, 2025, Thms 3.1–3.5; Zhu, Ohannessian & Srebro, 2026, §§3–5), standalone machine teaching (Zhu, 2013, eq. 1; Liu, Zhu & Ohannessian, 2016), and recursive active fairness auditing (Yan & Zhang, 2022, Thms 3.1–3.2), our theorems jointly optimize realized training histograms with arbitrary interleaved audit trees and quantify selection-order and partial-routing costs. Full primary URLs and verified theorem comparisons appear in [`LITERATURE.md`](LITERATURE.md).

---

## 8. Scope and Limitations

- **Behavioural model, not intent inference.** The results describe an explicit finite behavioural class and inner payoff layer; they do not infer motives from transcripts or predict neural-network scheming.
- **Trusted diagnostic channel.** Type diagnostics and partition coarsenings are assumed noise-free; without verifiable type information, adaptive auditing collapses to fixed slates.
- **Stipulated inputs.** Prior lengths, opportunities, recognition capacities, and label-flip rates are stipulated inputs.
- **Full-layer closure.** Exact sample balancing and the pair-model tie reduction rely on full-layer closure under cell exchange; Theorem 1 (`bank_frontier`) exhibits failure under two nontransferable banks.
- **Deterministic worst-case audits.** Bounds enforce zero false alarms and worst-case depth, not randomized query complexity.
- **Formalization boundary.** Lean checks all rational payoffs, probabilities, mode counts, attainable minima, finite pass thresholds, integer rounding identities, unbounded gaps, and rational retry recurrences. The probabilistic retry interpretation, $9/8$ limit, sorted-scan bounds (13–31), observable-function quotient comparison, and per-leaf risks ($5/9, 9/13, 9/13$) are elementary text derivations.

---

## 9. Verification

Run `./run.sh` from this directory to build all 16 Lean modules under Lean **4.33.0** and Mathlib **v4.33.0** (`db584cd6d46c92f209a44c0f1c829460d327499d`) with `--trust=0` and run `Audit.lean`. The audit verifies **16 modules, 957 serialized entries (660 theorems), 955 distinct constants (658 theorems), 149 explicit theorem statements (112 public, 37 private), 0 forbidden tokens, 0 custom axioms**, and transitive axioms `{propext, Classical.choice, Quot.sound}` only.

---

## References

- M. Aldridge, O. Johnson, and J. Scarlett (2019). *Group Testing: An Information Theory Perspective.* Foundations and Trends in Communications and Information Theory, 15(3–4):196–392. [https://arxiv.org/abs/1902.06002](https://arxiv.org/abs/1902.06002)
- E. Blais (2025). *CS 860 Lecture 7: Query Hierarchy Theorems.* University of Waterloo. [https://cs.uwaterloo.ca/~eblais/cs860/w25/hierarchy](https://cs.uwaterloo.ca/~eblais/cs860/w25/hierarchy)
- J. Carlsmith (2023). *Scheming AIs: Will AIs fake alignment during training in order to get power?* arXiv:2311.08379. [https://arxiv.org/abs/2311.08379](https://arxiv.org/abs/2311.08379)
- P. Gawrychowski and T. Gagie (2009). *Minimax Trees in Linear Time.* arXiv:0812.2868. [https://arxiv.org/abs/0812.2868](https://arxiv.org/abs/0812.2868)
- S. Goldwasser, M. P. Kim, V. Vaikuntanathan, and O. Zamir (2022). *Planting Undetectable Backdoors in Machine Learning Models.* FOCS 2022; arXiv:2204.06974. [https://arxiv.org/abs/2204.06974](https://arxiv.org/abs/2204.06974)
- R. Greenblatt, B. Shlegeris, K. Sachan, and F. Roger (2024). *AI Control: Improving Safety Despite Intentional Subversion.* ICML 2024; arXiv:2312.06942. [https://arxiv.org/abs/2312.06942](https://arxiv.org/abs/2312.06942)
- R. Greenblatt, C. Denison, B. Wright, F. Roger, M. MacDiarmid, S. Marks, J. Treutlein, T. Belonax, J. Chen, and D. Duvenaud (2024). *Alignment faking in large language models.* arXiv:2412.14093. [https://arxiv.org/abs/2412.14093](https://arxiv.org/abs/2412.14093)
- E. Greene and J. A. Wellner (2017). *Exponential bounds for the hypergeometric distribution.* Bernoulli 23(3):1911–1950; arXiv:1507.08298. [https://arxiv.org/abs/1507.08298](https://arxiv.org/abs/1507.08298)
- P. Grünwald and T. Roos (2019). *Minimum Description Length Revisited.* IJMI 11(01):1930001; arXiv:1908.08484. [https://arxiv.org/abs/1908.08484](https://arxiv.org/abs/1908.08484)
- E. Hubinger, C. van Merwijk, V. Mikulik, J. Skalse, and S. Garrabrant (2019). *Risks from Learned Optimization in Advanced Machine Learning Systems.* arXiv:1906.01820. [https://arxiv.org/abs/1906.01820](https://arxiv.org/abs/1906.01820)
- E. Hubinger et al. (2024). *Sleeper Agents: Training Deceptive LLMs that Persist Through Safety Training.* arXiv:2401.05566. [https://arxiv.org/abs/2401.05566](https://arxiv.org/abs/2401.05566)
- J. Liu, X. Zhu, and H. G. Ohannessian (2016). *The Teaching Dimension of Linear Learners.* ICML 2016, PMLR 48:2126–2135. [https://proceedings.mlr.press/v48/liua16.pdf](https://proceedings.mlr.press/v48/liua16.pdf)
- A. Meinke, B. Schoen, J. Scheurer, M. Balesni, R. Shah, and M. Hobbhahn (2024). *Frontier Models are Capable of In-context Scheming.* arXiv:2412.04984. [https://arxiv.org/abs/2412.04984](https://arxiv.org/abs/2412.04984)
- M. Phuong, R. S. Zimmermann, Z. Wang, D. Lindner, V. Krakovna, S. Cogan, A. Dafoe, L. Ho, and R. Shah (2025). *Evaluating Frontier Models for Stealth and Situational Awareness.* arXiv:2505.01420. [https://arxiv.org/abs/2505.01420](https://arxiv.org/abs/2505.01420)
- I. Santos-Grueiro (2026). *When Evaluation Becomes a Side Channel: Regime Leakage and Structural Mitigations for Alignment Assessment.* arXiv:2602.08449. [https://arxiv.org/abs/2602.08449](https://arxiv.org/abs/2602.08449)
- V. Srivastava (2026). *Fundamental Limits of Black-Box Safety Evaluation: Information-Theoretic and Computational Barriers from Latent Context Conditioning.* arXiv:2602.16984. [https://arxiv.org/abs/2602.16984](https://arxiv.org/abs/2602.16984)
- T. Yan and C. Zhang (2022). *Active Fairness Auditing.* ICML 2022, PMLR 162:24929–24962. [https://proceedings.mlr.press/v162/yan22c.html](https://proceedings.mlr.press/v162/yan22c.html)
- X. Zhu (2013). *Machine Teaching for Bayesian Learners in the Exponential Family.* NeurIPS 2013, pp. 1905–1913. [https://proceedings.neurips.cc/paper_files/paper/2013/file/9c01802ddb981e6bcfbec0f0516b8e35-Paper.pdf](https://proceedings.neurips.cc/paper_files/paper/2013/file/9c01802ddb981e6bcfbec0f0516b8e35-Paper.pdf)
- X. Zhu and N. Srebro (2025). *Quantifying Overfitting along the Regularization Path for Two-Part-Code MDL in Supervised Classification.* arXiv:2503.02110. [https://arxiv.org/abs/2503.02110](https://arxiv.org/abs/2503.02110)
- X. Zhu, M. I. Ohannessian, and N. Srebro (2026). *Overfitting and Generalizing with (PAC) Bayesian Prediction in Noisy Binary Classification.* arXiv:2603.22644. [https://arxiv.org/abs/2603.22644](https://arxiv.org/abs/2603.22644)
