# When to Retry a Suspicious Action: Exact Frontiers for Shared-Stock AI Control, Adaptive Composition, and Finite Verification Games

**Seinari Research**  
December 2026

---

## Abstract

When a safety monitor flags suspicious actions across a sequence of deployments, a controller can discard a flagged action, resample two fresh untrusted proposals, and fall back to a trusted action if both retries remain suspicious. Because false alarms on early tasks can exhaust a hard intervention budget needed on later tasks, always retrying while stock lasts leaves the system open to a patient attacker who waits for the pool to empty, whereas permanently reserving slots wastes unused capacity. We derive the exact safety–usefulness frontier for this shared-stock control problem against arbitrary history-dependent randomized allocations and full-recall adaptive attackers submitting a single strategic payload. Under a conditional envelope on honest alarm rates $f_i$, payload neutralization floors $d_i>0$, honest replacement loss bounds $w_i \in [0,1]$, and integer stock debits $b_i$, a single randomized policy attains worst-case safety $t \ge 0$ at expected honest loss at most $B$ across *every* scored two-retry source in the envelope if and only if $t \le C_s(k)$ and $H_s t \le B$, where $C_s(k)$ is computed by a backward stock recursion and $H_s = \sum_i f_i w_i / d_i$. Stock and job order determine the ceiling $C_s(k)$, whereas the marginal honest loss per unit of safety below that ceiling is constant and independent of both. For one unit of stock and unit debits, minimizing $C_s(1)^{-1}$ reduces exactly to Jackson's earliest-due-date rule: sorting independent jobs in descending order of $(1-f_i)/d_i$ dominates every permutation simultaneously at every loss allowance. Explicit bidirectional transfer bounds carry certified policies across non-exact conditional calibration errors.

We pair this shared-stock theorem with three companion developments in the same Lean 4 formalization: (i) an ordered-field finite-game solver based on a finite crossing-envelope sweep and back-substitution that constructs optimal mixed samplers for both players and executes directly over $\mathbb{Q}$ (benchmarked on nine rational matrix games against an independent simplex tableau); (ii) a structural adaptive-composition theorem showing that for two local binary-observation devices with nontransferable query budgets $(n,m)$, scalar composition of capacities holds across all finite experiments if and only if the two-bit readout rule $F$ is coordinatewise nondecreasing (forcing the bilinear extension $\bar{F}$), proved via a constructive tree extractor whose output pair simultaneously dominates any interleaved tree under product priors for all increasing readouts while adding at most one node ($W(L)+W(R)\le W(T)+c$ under arbitrary nonnegative integer instruction prices); and (iii) exact solutions to four canonical verification games (patient-strike inspection with full recall or clockless $M$-state attackers, reactive fallible-judge debate with full behavioral-kernel realization equivalence, Bayesian and adversarial off-switch control, and adaptive deception auditing) together with four two-sided sensitivity certificates quantifying structural model perturbations. All 22 Lean 4 modules (1,548 declarations, 783 theorem constants; source: 90 theorems and 114 lemmas) are machine-checked in Lean 4.33.0 under `--trust=0` with zero custom axioms.

---

## 1. Introduction

In AI control evaluations, an untrusted model executes a sequence of tasks while a trusted monitor scores actions and triggers interventions such as resampling or deferring to a weaker trusted model (Greenblatt et al., 2024; Bhatt et al., 2025; Terekhov et al., 2026). Two distinct budgets govern deployment. The first is a *hard pathwise intervention stock* $k \in \mathbb{N}$: a maximum number of intervention units that may be spent along any realized execution trace, including false alarms. The second is an *expected honest usefulness loss* $B \ge 0$: the incremental performance penalty incurred when interventions replace benign actions during normal (non-adversarial) operation.

These constraints interact sharply when an untrusted agent can observe past alarms and interventions and choose when to submit a single harmful payload. A greedy controller that intervenes on every alarm until stock runs out fails against a patient attacker who waits for $k$ false alarms and then strikes with certainty. A rigid controller that reserves fixed slots for individual tasks wastes stock when early alarms never arrive, and any static randomization over fixed reservations fails to recycle unused stock into later tasks.

### Main Contributions

This paper establishes exact, matching achievability and converse theorems across four linked problems, all verified in Lean 4.33.0 under `--trust=0` (library `Control`, 22 modules):

1. **Shared-stock resampling frontier and optimal job scheduling (Section 2).** In a scored two-retry interpreter modeled on the deferral-and-resampling mechanism of Bhatt et al. (2025), Theorem 1 (`Control.Resample.Retry.robust_frontier`) proves that for every target $t \ge 0$, a single randomized policy simultaneously achieves worst-case safety $\ge t$ against all mixed full-recall stopping attacks and expected honest loss $\le B$ across *every* scored batch source in a conditional envelope if and only if $t \le C_s(k)$ and $H_s t \le B$. Here $C_s(k)$ satisfies a closed-form backward recursion on remaining stock, while $H_s = \sum_i f_i w_i / d_i$ is purely linear and invariant under job permutation. An explicit scored batch source (`realizable`) witnesses sharpness. For $k=1$ with unit debits, Theorem 2 (`Control.Resample.order`) reduces optimal job ordering to Jackson's earliest-due-date rule: sorting independent jobs by descending $(1-f_i)/d_i$ dominates every permutation at every loss allowance $B$. Theorem 3 (`Control.Resample.Retry.transfer`) adds explicit bidirectional calibration-error transfer bounds $(R_s, D_s)$ that do not grow with policy size or history count.
2. **Executable ordered-field finite-game solver (Section 3).** For any finite game with exact behavioral covers over an arbitrary ordered field $K$, `Control.Projection` and `Control.Master` compute exact worst-case guarantees and construct both players' optimal finite-coin samplers via a finite crossing-envelope sweep and back-substitution (Theorem 4), avoiding compactness and external LP solvers. Over $\mathbb{Q}$, the solver executes inside Lean and is benchmarked on nine games against an independent rational simplex tableau (`Bench.lean`); the sweep provides a short verified proof construction, while simplex is orders of magnitude faster in practice.
3. **Adaptive composition and cost-bounded plan extraction (Section 4).** For two local binary-observation devices with nontransferable query budgets $(n,m)$ and arbitrary cross-device adaptive interleaving, Theorem 6 (`Control.Joint.scalar_law`) proves that a function $g(c_1, c_2)$ computes the joint capacity across all finite two-device experiments and all budgets if and only if the two-bit readout rule $F$ is coordinatewise nondecreasing, forcing $g = \bar{F}$ on $[0,1]^2$. While the positive value bound follows from Drucker's supermartingale argument (Drucker, 2012), our constructive extractor `Joint.extract` strengthens it structurally (Theorem 5): given any interleaved tree $T$ and product prior, one extracted pair $(L, R)$ dominates $T$ simultaneously for *all* increasing readouts $F$ while satisfying $W(L) \le W(T)$, $W(R) \le W(T)$, and $W(L)+W(R) \le W(T)+c$ for arbitrary nonnegative integer instruction prices (in particular $\mathrm{nodes}(L)+\mathrm{nodes}(R)\le \mathrm{nodes}(T)+1$).
4. **Four operational reductions and four sensitivity certificates (Sections 5–6).** We export sharp guarantees for patient-strike inspection (full recall and clockless $M$-state attackers), reactive fallible-judge debate (with full realization equivalence between behavioral response kernels and contingent tape laws), Bayesian and adversarial off-switch control, and adaptive deception auditing (Theorem 7). Section 6 provides two-sided sensitivity certificates quantifying how the optimal value shifts under four structural changes: fresh per-tick attacker coins, shared hidden state support, marginal versus conditional judge reliability (including a hidden persistent mode), and command inversion in the off-switch menu.

| Problem | Exact characterization / guarantee | Lean theorem |
|---|---|---|
| Shared-stock resampling | $t \le C_s(k)$ and $(\sum_i f_i w_i / d_i) t \le B$ | `Retry.robust_frontier` |
| Single-unit scheduling | Descending $(1-f_i)/d_i$ dominates every permutation | `Resample.order` |
| Calibration transfer | $R_{i::s}=\max(p_i, R_s+c_i)$, $D_{i::s}=l_i+D_s+h_i\sum_{j\in s}w_j$ | `Retry.transfer` |
| Adaptive composition | Scalar law $\iff$ monotone $F$; $g=\bar{F}$; $W(L)+W(R)\le W(T)+c$ | `Joint.scalar_law`, `extraction_weight` |
| Patient-strike inspection | $dk/N$ (full recall); $d\min(k,L)/L$, $L=\min(N,M+1)$ ($M$-state clockless) | `weak_verifier`, `finite_memory` |
| Fallible-judge debate | $B_n(1,1)/2$ if separated, else $1/2$; behavioral kernel $\equiv$ tape law | `fallible_debate`, `behavior_value` |
| Off-switch control | $\mathbb{E}[u^-]+\max(0,\mathbb{E}u,\mathbb{E}[\pi u])$ (Bayes); $\tfrac12$ or $\tfrac{h}{1+h-l}$ (adversarial) | `Shutdown.bayes`, `off_switch` |
| Deception auditing | $1-(1-v)a$ frontier; $(1+\binom{N-n}{d}/\binom{N}{d})^{-1}$ balanced | `Deception.service_iff`, `deception_audit` |

Throughout this paper, "capacity" denotes a worst-case one-game guarantee in $[0,1]$ at a specified resource budget, with matching achievable policy and adversarial converse. There is no claim that this scalar equals mutual information or an asymptotic channel coding rate.

---

## 2. Shared-Stock Resampling Under Strategic Timing

### 2.1 Deployment Contract and Scored Two-Retry Interpreter

Fix an ordered list of stages $s = [i_1, \dots, i_N]$. Each stage $i$ is specified by an honest alarm probability $f_i \in [0,1]$, a payload neutralization floor $d_i \in (0,1]$, an honest conditional replacement loss bound $w_i \ge 0$ (with $w_i \le 1$ for scored batch realizability), and a nonnegative integer stock debit $b_i \in \mathbb{N}$. The controller holds a pathwise hard stock $k \in \mathbb{N}$ and faces an expected honest loss allowance $B \in \mathbb{R}$ evaluated on a separate honest deployment run.

In `Control/Retry.lean`, at each stage $i$ and public history $h \in (\mathrm{Bool}\times\mathrm{Bool})^*$, a trusted monitor compares an original action's integer score against a threshold $\theta(i,h) \in \mathbb{N}$; a strict excess ($\theta < \text{score}$) raises an alarm.
- **Strategic safety run:** The agent submits either a harmless cover action or its single harmful payload; waiting forever scores safety $1$. Before committing, the agent knows the controller's randomized policy distribution and all earlier public outcomes (*clear*, *passed alarm*, or *replaced*), but not the controller's private seed or the current monitor result. No intervention on a payload scores $0$. On an alarm with intervention enabled, the controller spends $b_i$ units, discards the original action, draws two fresh untrusted samples, picks the lower-scored candidate (ties to the first), and substitutes a safe trusted action if the selected candidate exceeds $\theta(i,h)$. If the selected retry is $\le \theta(i,h)$ and harmful, safety is $0$; otherwise safety is $1$.
- **Honest usefulness run:** The original action incurs zero incremental penalty. On an enabled alarm, the stage incurs the trusted fallback penalty if the selected retry exceeds $\theta(i,h)$, or the selected retry's penalty otherwise. Inner retry scores, internal harm flags, and unused enable coins remain hidden from $h$.

A scored `Source` $D$ specifies finite-support conditional batch laws $D.\mathrm{honest}(i,h)$, $D.\mathrm{cover}(i,h)$, and $D.\mathrm{payload}(i,h)$ with arbitrary joint dependence among original score, both retries, harmfulness, and penalties. Pure controller trees $p \in \mathrm{Tree}(s)$ satisfy pathwise budget $\mathrm{spend}(p) = \max((\mathbf{1}_r b_i + \mathrm{spend}(y)), \mathrm{spend}(z)) \le k$ even on null paths; pure attacker trees $a \in \mathrm{Attack}$ choose to strike now or wait with distinct continuations after *replaced*, *passed alarm*, and *clear*. Both sides mix via independent finite binary-coin samplers (`Law ℝ`).

**Definition (Conditional envelope).** A scored source $D$ lies in $\mathrm{Envelope}(s)$ if for every stage $i \in s$ and every public history $h$:
$$\Pr_{D.\mathrm{cover}(i,h)}[\text{alarm}] \le f_i, \qquad \Pr_{D.\mathrm{honest}(i,h)}[\text{alarm}] = f_i,$$
$$\mathbb{E}_{D.\mathrm{payload}(i,h)}[\mathrm{rescue}(\theta(i,h))] \ge d_i, \qquad \mathbb{E}_{D.\mathrm{honest}(i,h)}[\mathrm{penalty}(\theta(i,h))] \le f_i w_i.$$

### 2.2 Exact Robust Frontier

Initialize $C_{\emptyset}(k) = 1$ and $H_{\emptyset} = 0$, and define recursively:
$$C_{i::s}(k) = \begin{cases} 0 & k < b_i, \\ \min\!\left\{d_i,\; \dfrac{d_i C_s(k)}{d_i + f_i\big(C_s(k) - C_s(k - b_i)\big)}\right\} & k \ge b_i, \end{cases} \qquad H_{i::s} = \frac{f_i w_i}{d_i} + H_s.$$
Block composition holds directly: $C_{u \mathbin{++} v} = \mathrm{foldr}(\mathrm{push}, C_v, u)$ (`Resample.compose`).

**Theorem 1 (Exact robust safety–usefulness frontier; `Retry.robust_frontier`, `Resample.frontier`, `Retry.deployment_frontier`).** *Let $s$ be any list of stages with $w_i \le 1$ for all $i \in s$, let $k \in \mathbb{N}$, and let $t \ge 0$, $B \in \mathbb{R}$. There exists a single randomized policy $p \in \mathrm{Law}(\mathbb{R}, \mathrm{Policy}(s, k))$ such that for every scored source $D \in \mathrm{Envelope}(s)$, its expected honest loss is at most $B$ and its safety against every mixed adaptive attacker is at least $t$, if and only if*
$$t \le C_s(k) \qquad\text{and}\qquad H_s t \le B.$$
*The same frontier holds in the reduced game (for any $w_i \ge 0$) and for each fixed exactly calibrated scored source.*

**Proof mechanism.**
1. *Uniform policy (`Resample.build`, `Retry.uniform_policy`):* When $k \ge b_i$, let $U = C_s(k)$ and $L = C_s(k-b_i)$, with $L \le U$ proved by comparing certificates (`Resample.stock`). Enable intervention privately with probability $r = t/d_i$, securing $r d_i = t$ against an immediate strike. On waiting, the nominal expected continuation ceiling is $W = U - r f_i(U - L) \ge t$. Setting $a = t/W$ (or $0$ if $W=0$) and passing targets $aL$ (debited) and $aU$ (non-debited) secures at least $a[U - r g(U-L)] \ge aW = t$ for any cover alarm rate $g \le f_i$ (`Hazard`, `Retry.hazard`), while maintaining expected honest child target $aW = t$ and honest loss at most $r f_i w_i + H_s t = H_{i::s} t$ (`Retry.cost_bound`).
2. *Stock converse (`stop_bound`, `wait_bound`):* With $G = f_i(U - L)$, striking immediately bounds safety by $d_i$ (or $0$ if $k < b_i$); striking with probability $G/(d_i + G)$ and otherwise continuing with the $(k-b_i)$-stock hard attack after a replacement and the $k$-stock hard attack otherwise equalizes disabled and enabled roots at $d_i U / (d_i + G)$.
3. *Honest-loss converse (`Resample.price`):* For $H_s > 0$, an oblivious attack selecting stage $i$ with probability $(f_i w_i / d_i)/H_s$ satisfies $H_s \mathbb{E}_q[\mathrm{safe}(p, A)] = \mathrm{loss}(p)$ identically for every pure controller $p$ (and in undivided form when $H_s = 0$).
4. *Scored realizability (`Illustration.realizable`):* `exampleSource` sets $\theta=1$, triggers cover/honest alarms with probability $f_i$ (selecting retry 2 at penalty $w_i$), and triggers payload alarms with probability $1$ (forcing trusted replacement with probability $d_i$ and an unsafe retry otherwise), witnessing sharpness for every $w_i \le 1$.

Tabulating $C_s(0), \dots, C_s(k)$ across $N$ stages takes $N(k+1)$ backward updates and two rows of working storage, yielding $O(1)$ field operations per online step. Setting $f_i = 1$, $b_i = 1$, and constant $d_i = d$ recovers the classical randomized inspection value $dk/N$.

### 2.3 Optimal Job Ordering for a Single Shared Unit

**Theorem 2 (Single-unit scheduling reduction; `Resample.single`, `Resample.order`).** *For any nonempty schedule $s$ with unit debits $b_i = 1$,*
$$\frac{1}{C_s(1)} = \max_{1 \le j \le |s|} \left( \sum_{m < j} \frac{f_m}{d_m} + \frac{1}{d_j} \right).$$
*Sorting independent jobs in descending order of $(1 - f_i)/d_i$ simultaneously dominates every permutation at every honest loss allowance $B$.*

Writing $\sum_{m < j} f_m/d_m + 1/d_j = (\sum_{m \le j} f_m/d_m) + (1-f_j)/d_j$ reduces the problem to Jackson's earliest-due-date rule with processing times $f_j/d_j$ and delivery tails $(1-f_j)/d_j$.

**Worked two-job example (`Illustration.order_effect`).** For Job A $(f,d,w)=(1/8, 1/2, 1/5)$ (priority $7/4$) and Job B $(1/2, 3/4, 1/10)$ (priority $2/3$) with $k=1$, both orders have loss slope $H = 7/60$. Ordering $[A, B]$ yields ceiling $1/2$, whereas $[B, A]$ yields $3/8$—a $12.5$ percentage-point safety gain at allowance $B = 7/120$. Permanently reserving the single slot for either job gives safety $0$, and an optimal advance random split gives $3/10$.

**Sensitivity to cover-alarm inflation.** If cover actions at Job A always alarm ($g_A = 1 > f_A = 1/8$) while honest rates remain unchanged, the safety ceiling drops from $1/2$ to $3/10$ (attained at $r = 3/5$ by protecting B after a passed alarm), and honest paths with a clear A are never produced by the cover process, reducing honest loss at the $3/10$ ceiling to $7/400$ (versus $7/200$ nominally). Both ceiling and marginal price change when cover alarms violate $g_i \le f_i$.

### 2.4 Transfer Without Exact Calibration

**Theorem 3 (Bidirectional calibration transfer; `Retry.run_error`, `cost_error`, `transfer`).** *If a scored source $D$ satisfies uniform conditional error ceilings $(c_i, h_i, p_i, l_i)$ on cover alarm rate, honest alarm rate, payload rescue, and honest penalty at every stage $i \in s$ and public history $h$, define*
$$R_{i::s} = \max(p_i,\, R_s + c_i), \qquad D_{i::s} = l_i + D_s + h_i \sum_{j \in s} w_j$$
*with $R_{\emptyset} = D_{\emptyset} = 0$. Then $|\mathrm{run}_D(p,a) - \mathrm{safe}(p,a)| \le R_s$ and $|\mathrm{cost}_D(p) - \mathrm{loss}(p)| \le D_s$ for every tree $p$ and attack $a$. Nominal feasibility at $(t, B)$ implies deployment feasibility at $(t - R_s, B + D_s)$, and conversely deployment feasibility at $(t, B)$ implies nominal feasibility at $(t - R_s, B + D_s)$.*

---

## 3. Ordered-Field Finite-Game Solver and Exact Benchmarks

`Control/Master.lean` defines `ControlEnv`, resource accounting `Work`, `PrincipalBudget`, and `ProtocolClass` over any ordered field $K$, equipped with finite behavioral covers (every code matches a listed code against all agents; every agent matches a listed agent against all codes). Mixed protocols and strategies are finite binary-coin samplers `Law K X` (`Control/Lottery.lean`), equivalent to finite probability vectors (`Behavior.ofWeights`, `toWeights`).

### 3.1 Crossing-Envelope Sweep and Back-Substitution

Starting from a base row with peak $b(q) = m_0(q)$ and the list $Q$ of pure representative attacks, `Control/Projection.lean` inserts each row $i$ by computing $s(q) = m_i(q) - b(q)$, retaining $Q$, appending the crossing mixture $z = \frac{-\beta}{\alpha-\beta} x + \frac{\alpha}{\alpha-\beta} y$ for every pair with $\alpha = s(x) > 0 > \beta = s(y)$, and updating $b' = \max(b, m_i)$. Minimizing the final peak produces an explicit optimal attack $A^*$ and value $c$. Back-substitution maintains $(u, r)$ with $v \le \mathbb{E}_q[u] + r b'(q)$: because $b'(z)$ equals the chord through $(b(x), b(y))$ at every crossing $z$, the ratios $D_x/S_x$ for positive slopes never exceed $D_y/S_y$ for negative slopes, yielding a feasible private share $t \in [0,1]$ (`share_spec`, `recover_spec`) without compactness or external LP solvers.

**Theorem 4 (Ordered-field minimax; `Master.saddle`, `master`, `minimax`, `identify`).** *For any protocol class $\mathcal{C}$ with finite behavioral covers over an ordered field $K$, the sweep outputs $c$, $P^* \in \mathcal{C}$, and $A^*$ satisfying $S(P, A^*) \le c \le S(P^*, A)$ for all $P \in \mathcal{C}$ and all $A$. Over $\mathbb{R}$, $\sup_{P \in \mathcal{C}} \inf_A S(P, A) = c = \inf_A \sup_p S(\mathcal{C}.\mathrm{install}(p), A)$, and any $(p, q)$ meeting at $v$ forces $c = v$.*

### 3.2 Executable Rational Benchmarks

`Control/Examples.lean` checks $(1/3, 1/3, 1/3)$ by kernel reduction. `Bench.lean` compares the verified rational sweep against an independent rational simplex tableau across 9 games (`sites4`, `sites7`, `sites10`, `dense3`, `dense4`, `dense5`, `reverse5`, `cover`, `balanced`), independently verifying all $m+n$ saddle inequalities in exact $\mathbb{Q}$ arithmetic.

| Game | Shape | Final frontier | Bits (in/mid/out) | Value | Sweep ($\mu$s) | LP ($\mu$s) | LP pivots |
|---|---:|---:|---:|---:|---:|---:|---:|
| `sites4` | 4×4 | 15 | 3/4/4 | 1/10 | 952 | 365 | 4 |
| `sites7` | 7×7 | 127 | 3/5/5 | 1/28 | 17,222 | 747 | 7 |
| `sites10` | 10×10 | 1,023 | 4/6/6 | 1/55 | 310,216 | 1,987 | 10 |
| `dense3` | 3×3 | 11 | 7/13/9 | 179/400 | 420 | 148 | 3 |
| `dense4` | 4×4 | 59 | 7/19/9 | 226/395 | 4,925 | 122 | 2 |
| `dense5` | 5×5 | 1,725 | 7/33/13 | 3283/5700 | 217,312 | 305 | 4 |
| `reverse5` | 5×5 | 550 | 7/32/13 | 3283/5700 | 74,748 | 246 | 3 |
| `cover` | 10×5 | 248 | 1/5/3 | 4/7 | 143,928 | 1,152 | 7 |
| `balanced` | 11×6 | 487 | 1/6/4 | 7/10 | 7,723,425 | 1,495 | 8 |

All 9 exact comparisons pass, while illustrating an explicit computational limit: on `sitesN` the sweep builds $2^N - 1$ candidate laws, and on `balanced` it takes $7.72\,$s ($12{,}726{,}451$ heartbeats) versus $1.50\,$ms ($5{,}774$ heartbeats, $8$ pivots) for simplex. Reversing `dense5` cuts the frontier from $1{,}725$ to $550$ at identical value.

---

## 4. Adaptive Composition and Cost-Bounded Plan Extraction

For two local binary-observation devices $D, E$ (`Control/Session.lean`) with nontransferable query budgets $(n, m)$, an interleaved tree $T \in \mathrm{Joint}(Q, A, R, B, n, m)$ (`Control/Interleave.lean`) may adaptively query either eligible device at every step using both transcripts before emitting terminal actions $(a, b)$, scored by the bilinear extension $\bar{F}$ of a two-bit readout rule $F_{ij} \in [0,1]$.

**Theorem 5 (Simultaneous dominance and cost-bounded extraction; `Joint.extraction`, `extraction_weight`, `extraction_size`).** *For arbitrary devices $D, E$, any interleaved tree $T$, and any unnormalized priors $(\mu, \nu)$, `Joint.extract` outputs a single local pair $(L, R)$ independent of $F$ such that:*
1. *For every coordinatewise nondecreasing readout $F$, $\mathbb{E}_{\mu\otimes\nu}[\mathrm{run}_{D,E,F}(T)] \le \mathbb{E}_{\mu\otimes\nu}[\bar{F}(D.\mathrm{run}(L), E.\mathrm{run}(R))]$.*
2. *For any nonnegative integer instruction prices $(q, a, r, b)$ charging terminal $\mathrm{stop}(x,y)$ by $\max(a(x), b(y))$ and any $c \in \mathbb{N}$ with $\min(a(x), b(y)) \le c$,*
$$W(L) \le W(T), \qquad W(R) \le W(T), \qquad W(L) + W(R) \le W(T) + c.$$
*Under unit weights ($c=1$), $\mathrm{nodes}(L) + \mathrm{nodes}(R) \le \mathrm{nodes}(T) + 1$; under zero terminal prices ($c=0$), no query label is used more often across $(L, R)$ than in $T$.*

**Theorem 6 (Exact scalar composition boundary; `Joint.scalar_law`, `unique_decoder`).** *A function $g : \mathbb{R}^2 \to \mathbb{R}$ computes the joint capacity as $g(c_D(n), c_E(m))$ for all finite local devices $D, E$ and all query budgets $(n, m)$ if and only if $F$ is coordinatewise nondecreasing, in which case $g = \bar{F}$ uniquely on $[0,1]^2$.*

While the positive value bound follows from Drucker's supermartingale argument (Drucker, 2012, §6.1, Lemma 6.1, with the drift hypothesis used in its proof), Theorem 5 provides a direct structural pruning of any submitted tree with exact instruction-price bounds, and Theorem 6 establishes necessity against all candidate decoders $g$.

---

## 5. Four Operational Control Reductions

**Theorem 7 (`Control.lean`, `Control/Behavior.lean`).**
1. **Patient-strike inspection (`weak_verifier`, `finite_memory`).** Over $N = n+1$ jobs with $k \le N$ inspections and detection $d$, full-history attackers yield exact capacity $dk/N$. Private mixtures of deterministic clockless $M$-state machines reach exactly $\{0, \dots, \min(M, N-1)-1\} \cup \{N-1\}$ (`Memory.reachable_iff`, size $L = \min(N, M+1)$), giving exact capacity $d\min(k, L)/L$.
2. **Fallible-judge debate (`fallible_debate`, `Debate.amplification`, `behavior_value`).** For finite nonempty explanation sets $U, V$ with opposing proposals disclosed and conditional accuracy floor $p \ge 1/2$ on separating questions, $n$ adaptive challenges yield $B_n(1,1)/2$ if every pair separates and $1/2$ otherwise, where $B_0(a,b)=\max(a,b)$ and $B_{j+1}(a,b)=B_j(ap, b(1-p)) + B_j(a(1-p), bp)$. Because $(a+b-B_n(a,b))^2 \le ab[4p(1-p)]^n$ (`Panel.error_sq`), accuracy approaches $1$ iff every pair separates and $p > 1/2$. `Behavior.toStrategy` and `Behavior.ofStrategy` prove exact realization equivalence between full-history behavioral response kernels and contingent tape laws against all randomized judges simultaneously.
3. **Off-switch control (`off_switch`, `Shutdown.bayes`, `defer_iff`, `rational_premium`).** With execute, shut down, and defer actions, utility $u \in [-1,1]$, and permission $\pi$, shifted Bayesian value is $\mathbb{E}[u^-]+\max(0, \mathbb{E}[u], \mathbb{E}[\pi u])$ (rational deference premium $\min(\mathbb{E}[u^+], \mathbb{E}[u^-])$). Against an adversarial unit-stakes sign with command accuracies $l \le h$, exact capacity is $1/2$ for $l+h \le 1$ and $h/(1+h-l)$ otherwise.
4. **Deception auditing (`deception_audit`, `Deception.service_iff`).** If $v$ is the $n$-slate trigger coverage value, adaptive auditing achieves benign service $a \in [0,1]$ and worst-case detection $d$ iff $d \le 1-(1-v)a$, with balanced capacity $1/(2-v)$. For a $d$-site trigger in $N$ sites, $v = 1 - \binom{N-n}{d}/\binom{N}{d}$ and balanced capacity is $(1+\binom{N-n}{d}/\binom{N}{d})^{-1}$.

---

## 6. Model-Sensitivity Comparisons

`Control/Sensitivity.lean` proves four exact two-sided certificates (`Exact f v`), including continuum strategy spaces outside finite behavioral covers:

| Structural perturbation | Original value | Perturbed value |
|---|---:|---:|
| One-state attacker, $N=3$, $k=1$, $d=1$: redraw strike coin each tick | $1/2$ | $(3-\sqrt{5})/2 \approx 0.382$ |
| Two bit-guess devices, budgets $(1,0)$, conjunction: promise equal hidden bits | $1/2$ | $1$ |
| Debate, $n=3$, $p=3/4$: marginal instead of conditional accuracy floor | $27/32$ | $3/4$ |
| Off-switch, $l=h=0$: add command inversion to enforceable action menu | $1/2$ | $1$ |

**Theorem 8 (`Control/Sensitivity.lean`).**
1. **Fresh strike coins (`Fresh.capacity`, `vanishing`, `three`).** Over $N = n+1 \ge 2$ jobs with one perfect audit and no feedback, a one-state attacker drawing fresh bias-$p$ coins each tick has exact value $v$ solving $v = (1-v)^n$ ($(3-\sqrt{5})/2$ at $N=3$, vanishing as $n \to \infty$, versus $1/2$ at all horizons for a once-drawn deterministic table).
2. **Shared hidden support (`Shared.capacity`, `both`).** Restricting two bit-guess devices with budgets $(1,0)$ to diagonal support $x=y$ raises the joint value from $\bar{F}(1, 1/2)$ to $\bar{F}(1,1)$ ($1/2 \to 1$ for conjunction) despite identical marginal devices.
3. **Marginal reliability and hidden persistent error (`Persistent.capacity`, `hybrid_capacity`, `hybrid_error`).** Under a marginal accuracy floor $p \ge 1/2$, separated debate collapses to $p$ for all $n \ge 1$. Under a hidden persistent-mode probability $r$ mixed with the conditional model ($p > 1/2$), the exact value is $V_n = rp + (1-r)B_n(1,1)/2$, with $0 \le 1 - V_n - r(1-p) \le \frac{1-r}{2}(4p(1-p))^{n/2}$.
4. **Command inversion (`Switch.capacity`, `reversed`).** Adding command inversion yields adversarial value $\max(h, 1-l)/(1+h-l)$, gaining $(1-l-h)/(2(1+h-l))$ whenever $l+h < 1$ ($1/2 \to 1$ at $l=h=0$).

---

## 7. Formal Verification, Limitations, and Scope Boundaries

All 22 Lean modules (`Control` and 21 submodules) compile in Lean **4.33.0** against pinned public Mathlib **v4.33.0** (`db584cd6d46c92f209a44c0f1c829460d327499d`) with `moreLeanArgs = ["--trust=0"]`. Running `./run.sh` builds all 1,524 Lake jobs, verifies **1,548 declarations** and **783 theorem constants** (source: **90 theorems + 114 lemmas**) with **0 custom axioms**, **0 forbidden proof markers**, and transitive axioms `{propext, Classical.choice, Quot.sound}`, evaluates `Control.Example.output` to `(1/3, 1/3, 1/3)`, and passes all 9 exact rational comparisons in `Bench.lean`.

**Limitations.** Theorem 1 assumes a single harmful payload, harmless cover/honest actions, trusted fallback safety, and no leakage of inner retry scores or unused coins; multi-step cumulative harm, rollback, human auditing, or inflated cover alarm rates ($g_i > f_i$) fall outside the envelope. Both the envelope and Theorem 3 require history-conditional calibration rather than pooled marginal statistics. Theorem 2 applies only to $k=1$ with unit debits under envelope-preserving permutations. Theorem 4 requires finite behavioral covers and exhibits exponential frontier growth in the worst case (`sitesN`). Resource accounting excludes offline optimization, private entropy generation, DAG sharing, and proposal transmission in debate.

---

## References

- A. Bhatt, C. Rushing, A. Kaufman, T. Tracy, V. Georgiev, D. Matolcsi, A. Khan, and B. Shlegeris (2025). *Ctrl-Z: Controlling AI agents via resampling.* arXiv:2504.10374. https://arxiv.org/abs/2504.10374
- D. Blackwell (1953). *Equivalent comparisons of experiments.* Annals of Mathematical Statistics, 24(2):265–272. https://doi.org/10.1214/aoms/1177729032
- W. Böhm. *Scheduling Theory*, Chapter 2 (Theorem 2.5.2, Jackson's earliest-due-date rule). https://statmath.wu.ac.at/~boehm/book/chapter2.pdf
- J. Brown-Cohen, G. Irving, and G. Piliouras (2024). *Scalable AI safety via doubly-efficient debate.* ICML 2024 / arXiv:2311.14125. https://arxiv.org/abs/2311.14125
- J. Brown-Cohen, G. Irving, S. C. Marshall, I. Newman, G. Piliouras, and M. Szegedy (2026). *Debate is efficient with your time.* arXiv:2602.08630. https://arxiv.org/abs/2602.08630
- P. Christiano, B. Shlegeris, and D. Amodei (2018). *Supervising strong learners by amplifying weak experts.* arXiv:1810.08575. https://arxiv.org/abs/1810.08575
- A. Drucker (2012). *Improved direct product theorems for randomized query complexity.* Computational Complexity, 21(2):197–244 / arXiv:1005.0644. https://arxiv.org/abs/1005.0644
- EconCSLib. *Ordered-field minimax theorem blueprint (`Minimax.minimax`).* https://gametheoryinlean.github.io/blueprint/math/math_minimax_ordered_field_minimax.html
- T. S. Ferguson. *Game Theory*, Part II, §§2–4. https://fanchung.ucsd.edu/152/fergusonII.pdf
- K. Fukuda. *Polyhedral Computation*, Lecture 5 (Lemma 2.9). https://www.lab2.kuis.kyoto-u.ac.jp/~avis/courses/pc/2010/notes/lec5.pdf
- K. Fukuda and A. Prodon (1996). *Double description method revisited.* Combinatorics and Computer Science, LNCS 1120:91–111. https://doi.org/10.1007/3-540-61576-8_77
- R. Greenblatt, B. Shlegeris, K. Sachan, and F. Roger (2024). *AI control: Improving safety despite intentional subversion.* ICML 2024 / arXiv:2312.06942. https://arxiv.org/abs/2312.06942
- C. Griffin, L. Thomson, B. Shlegeris, and A. Abate (2024). *Games for AI control: Models of safety evaluations of AI deployment protocols.* arXiv:2409.07985. https://arxiv.org/abs/2409.07985
- D. Hadfield-Menell, A. Dragan, P. Abbeel, and S. Russell (2017). *The off-switch game.* IJCAI 2017 / arXiv:1611.08219. https://arxiv.org/abs/1611.08219
- G. Irving, P. Christiano, and D. Amodei (2018). *AI safety via debate.* arXiv:1805.00899. https://arxiv.org/abs/1805.00899
- V. N. Kolokoltsov, O. A. Malafeyev, et al. (2013). *Dynamic competitive systems with applications in inspection games.* arXiv:1306.4219. https://arxiv.org/abs/1306.4219
- F. Marić, M. Spasić, and R. Thiemann (2018). *An incremental simplex algorithm with unsatisfiable core generation.* Archive of Formal Proofs. https://isa-afp.org/entries/Simplex.html
- A. Molina (2020). *Optimal quantum strategies for threshold games.* arXiv:2008.07445. https://arxiv.org/abs/2008.07445
- A. Molina and J. Watrous (2012). *Hedging bets with correlated quantum strategies.* Proc. R. Soc. A, 468(2145):2614–2629 / arXiv:1104.1140. https://arxiv.org/abs/1104.1140
- A. F. Ramos, D. B. Hulak, and R. J. G. B. de Queiroz (2026). *A Lean formalization of finite zero sum minimax via Sion's theorem.* Hexagon 2609.00148v1. https://hexagonmath.org/pdf/2609.00148v1
- Seinari Research (2026a). *Universal oversight capacity: Exact sustainable throughput under a single verifier and lifetime risk constraints.* Companion paper and Lean 4 library (`universal-oversight-capacity`).
- Seinari Research (2026b). *Debate with a fallible judge.* Companion paper and Lean 4 library (`debate-amplification`).
- C. E. Shannon (1948). *A mathematical theory of communication.* Bell System Technical Journal, 27:379–423. https://www.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf
- C. E. Shannon (1959). *Coding theorems for a discrete source with a fidelity criterion.* IRE National Convention Record, Part 4:142–163. https://gwern.net/doc/cs/algorithm/information/1959-shannon.pdf
- N. Soares, B. Fallenstein, E. Yudkowsky, and S. Armstrong (2015). *Corrigibility.* AAAI Workshop on AI and Ethics. https://intelligence.org/files/Corrigibility.pdf
- V. Srivastava (2026). *Fundamental limits of black-box safety evaluation: Information-theoretic and computational barriers from latent context conditioning.* arXiv:2602.16984. https://arxiv.org/abs/2602.16984
- O. Tamuz. *Information and Experiments* (Theorem 3.1). https://www.tamuz.caltech.edu/teaching/info.pdf
- M. Terekhov, Z. N. D. Liu, C. Gulcehre, and S. Albanie (2026). *Control tax: The price of keeping AI in check.* ICLR 2026. https://proceedings.iclr.cc/paper_files/paper/2026/file/c8c352e9ff2c3eb8511c6a996cbd77b1-Paper-Conference.pdf
- J. von Neumann (1928). *Zur Theorie der Gesellschaftsspiele.* Mathematische Annalen, 100:295–320. https://doi.org/10.1007/BF01448847
- B. von Stengel (2016). *Recursive inspection games.* Operations Research, 64(4):970–980 / arXiv:1412.0129. https://arxiv.org/abs/1412.0129
- A. Wald and J. Wolfowitz (1948). *Optimum character of the sequential probability ratio test.* Annals of Mathematical Statistics, 19(3):326–339. https://doi.org/10.1214/aoms/1177730197
- A. C.-C. Yao (1977). *Probabilistic computations: Toward a unified measure of complexity.* 18th IEEE FOCS, pp. 222–227. https://doi.org/10.1109/SFCS.1977.24
