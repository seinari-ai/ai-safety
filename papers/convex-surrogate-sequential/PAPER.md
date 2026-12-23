# Sequential Convex Calibration Dimension

**Seinari Research**  
December 2026

## Abstract

How many real prediction coordinates must a sequence of conditional convex risk minimizations report to select an optimal decision or policy? In our sequential model, each step chooses an observation channel from a permitted menu, a nonempty convex report domain, and a convex outcome loss, all depending arbitrarily on earlier reports; every transcript of near-minimizers must decode to an optimal action (or emit irrevocable prefix decisions along the way). We establish exact population-level report-dimension characterizations across attainment regimes, partial feedback, irrevocable deadlines, acyclic Markov decision processes, and finite hypothesis spaces.

Our central result is an unbounded separation between attained and nonattained conditional risk minima on the same family of finite sensor networks. For every integer height $h \ge 1$, we construct a finite-alphabet experiment with $2^h$ observation channels and $2^h + 1$ actions whose minimum total width over all adaptive timetables and conditional convex losses is exactly $2^h + 1$ under uniform value calibration, yet jumps to $(h+2)2^{h-1}$ as soon as even a single zero-tolerance minimizer path is required at the central tie—even under the weaker pointwise calibration test (while the matching upper bound achieves tree-wide attainment everywhere). At height $10$, the exact minima are $1{,}025$ versus $6{,}144$ real coordinates; the ratio $(h+2)2^{h-1}/(2^h+1) \sim (h+2)/2$ is unbounded. The $2^h + 1$ uniform upper bound relies explicitly on unbounded history-dependent conditional loss rescaling across one nonattained scalar precision slot.

Driving this separation is a central-section reduction: every adaptive convex plan extracts a fixed linear measurement schedule whose first positive block is locked across accuracies, collapsing on-path center attainment to exact linear recovery (`Resolves`) and uniform calibration to limiting linear recovery (`Approaches`) plus at most one nonattained scalar slot. Applying this machinery yields exact dimensions for full feedback ($\sum d_t \ge r$), irrevocable online deadlines ($\sum_{t \le j} d_t \ge r_j$), bandit release-date matching ($CK$ contextual scalar slots vs. $C(K-1)$ full-observation), affine trajectory preferences (graph connectivity, $K^H - 1$ for $K$-ary words), horizon laws for word rewards ($K-1$, $H(K-1)$, $K^H - 1$), known finite acyclic MDPs ($\#\{s\text{ live}\}(K-1)$ tabular and $\operatorname{rank}(A \circ T)$ with linear reward features via the linear baseline-advantage map), adaptive stopping ($H$ on a chain vs. $2^H - 1$ on a binary tree), and finite environment sets (exact reduction to decision trees on feedback laws, giving $h+1$ adaptive vs. $h + 2^h$ non-adaptive coordinates for the address function). All theorems are machine-checked in Lean 4 (`v4.33.0`) under `--trust=0` and `-DwarningAsError=true` using only standard axioms.

---

## 1. Introduction

Static surrogate theory asks how many real numbers a single convex risk minimization must report to recover an optimal decision (Ramaswamy and Agarwal, 2016; Finocchiaro, Frongillo, and Waggoner, 2021; Seinari Research, 2026). Calling the decoded action a multi-step policy does not by itself make the problem sequential: if all information arrives in one population risk, the problem reduces to a static multiclass loss matrix. Genuinely sequential learning couples *information acquisition* and *convex minimization* across multiple rounds: at each slot $t \in \{1, \dots, m\}$, an adaptive controller observes the transcript of earlier real reports and selects an observation channel from a menu $M_t$, a convex report domain $S \subseteq \mathbb{R}^{d_t}$, and convex outcome losses $L_y : S \to \mathbb{R}$. Every path of $\delta$-near-minimizers must produce a valid action (or valid irrevocable prefix actions).

| Problem family | Criterion / regime | Exact dimension (total width) |
|---|---|---|
| Height-$h$ sensor tower ($2^h$ channels, $h \ge 1$) | Uniform value calibration | $2^h + 1$ (nonattained 1st scalar) |
| Height-$h$ sensor tower ($2^h$ channels, $h \ge 1$) | Pointwise + on-path center attainment | $(h+2)2^{h-1}$ (also elicitation / attained) |
| Minimal overlap ($3$ blocks in $\mathbb{R}^n$, $n \ge 1$) | Limiting / uniform / center-attained | $2n$ / $2n + 1$ / $3n$ |
| Full feedback (rank $r$, $m > 0$ slots) | Uniform, attained, or elicitation | $\sum_t d_t \ge r$ (equal peak $\lceil r/m \rceil$) |
| Irrevocable deadlines (prefix ranks $r_j$) | Uniform or center-attained pointwise | $\sum_{t \le j} d_t \ge r_j\ \forall j$ |
| Contextual bandits ($C$ contexts, $K \ge 2$ arms) | Pointwise or uniform, 1 arm/slot | $CK$ slots (vs. $C(K-1)$ full) |
| Affine trajectory preferences ($N$ trajectories) | Pointwise or uniform, 1 pair/slot | $N - 1$ (connected graph; $K^H - 1$ words) |
| $K$-ary words, length $H \ge 1$ | Shared / independent / unconstrained | $K - 1$ / $H(K - 1)$ / $K^H - 1$ |
| Known acyclic MDP ($K \ge 1$ actions) | Tabular / linear features $r = Tx$ | $\#\{s\text{ live}\}(K - 1)$ / $\operatorname{rank}(A \circ T)$ |
| Adaptive stopping (horizon $H$) | Chain vs. binary tree (free rewards) | $H$ vs. $2^H - 1$ |
| Finite environments: $h$-bit address table | Adaptive vs. fixed-query menus | $h + 1$ vs. $h + 2^h$ |

*Table 1: Exact population sequential convex calibration dimensions proved in this paper and machine-checked in Lean 4 (`Sequential/`).*

---

## 2. Sequential Convex Protocols, Marked-Hull Recursion, and Local Uniformity

Let $I$ be a nonempty set of environments, $Y$ a finite observation alphabet, and $A$ an action set. Each query $q$ specifies a nonnegative feedback vector $P_q(i) \in \mathbb{R}_{\ge 0}^Y$, and $\Gamma(i) \subseteq A$ specifies the allowed actions at $i$. A *timetable* $s = ((d_t, M_t))_{t=1}^m$ specifies report widths $d_t \in \mathbb{N}$ and query menus $M_t$. At slot $t$, depending arbitrarily on earlier reports $(u_1, \dots, u_{t-1})$, a deterministic *plan* $p$ picks a query $q \in M_t$, a nonempty convex set $S \subseteq \mathbb{R}^{d_t}$, and convex outcome losses $L_y : S \to \mathbb{R}$ such that $R_i(u) = \sum_y P_q(i)_y L_y(u)$ is bounded below on $S$ for every $i \in I$. At tolerance $\delta \ge 0$, any $u \in S$ with $R_i(u) \le \inf_v R_i(v) + \delta$ is admissible; at the leaf, a decoder outputs an action in $A$. Write $T_p(i, \delta) \subseteq A$ for the actions reachable along $\delta$-admissible transcripts.

- **Pointwise calibration:** $\forall i \in I\ \exists \delta_i > 0:\ T_p(i, \delta_i) \subseteq \Gamma(i)$.
- **On-path attainment at $i$ (`Plan.attainedOnPath`):** $T_p(i, 0) \ne \varnothing$. **Tree-wide attainment (`Plan.attained`)** requires a minimizer at every node of the tree at $i$. **Elicitation (`Plan.elicits`)** requires on-path attainment at every $i$ and $T_p(i, 0) \subseteq \Gamma(i)$.
- **Uniform value calibration** (for real scores $W_a(i)$ with $\Gamma(i) = \arg\max_a W_a(i)$): $\forall \epsilon > 0\ \exists \delta > 0\ \forall i, a \in T_p(i, \delta), b \in A:\ W_b(i) - W_a(i) \le \epsilon$.

**Theorem 1 (Exact marked-hull recursion; `calibration_iff_faces`).** *A timetable $s = ((d_t, M_t))_{t=1}^m$ admits a pointwise calibrated sequential convex plan for $(P, \Gamma)$ if and only if there exists $\delta : I \to (0, \infty)$ making the marked-hull game feasible from $\Gamma$: a leaf is feasible iff $\bigcap_i \Gamma_i \ne \varnothing$; a slot chooses $q \in M_t$ and marks $(u_i, h_{iy})$ with $S = \operatorname{conv}\{u_i\}$, lower hulls $f_y(u) = \inf\{z : (u,z) \in \operatorname{conv}\{(u_i, h_{iy})\}_i\}$, and bounded-below bills $B_i(u) = P_q(i) \cdot f(u)$ on $S$, such that for every $u \in S$ the remaining timetable is feasible when keeping $\Gamma_i$ whenever $B_i(u) \le P_q(i) \cdot h_i + \delta_i$ and relaxing to $A$ otherwise.*

**Theorem 2 (Local characterization of uniform calibration; `Plan.local_iff`, `calibrates.around`).** *On the compact unit ball $B_V$ with finite $A$ and continuous linear scores $W_a \in V^*$, a fixed plan $p$ is uniformly value calibrated iff for every $x \in B_V$ there exist a neighborhood $U_x$ and $\delta_x > 0$ such that $T_p(y, \delta_x) \subseteq \Gamma(x)$ for all $y \in U_x \cap B_V$. Under a uniform Lipschitz bound on pairwise conditional risk differences across all histories and feasible reports, pointwise calibration implies uniform value calibration.*

---

## 3. Central-Section Extraction, Attainment Collapse, and the Precision Slot

Take the closed unit ball $B_V$ of a finite-dimensional real normed space $V$, finite nonempty $A$, linear scores $W_a \in V^*$ (all actions tie at $0$), and affine queries $P_q(x) = p_q + C_q x \in \mathbb{R}_{\ge 0}^Y$ with $p_q \in \mathbb{R}_{>0}^Y$ and constant total mass per query. Fix a baseline $a_0 \in A$ and put $D x = ((W_a - W_{a_0})x)_a$, $r = \operatorname{rank} D$, and $K_* = \ker D$. A *readout* selects fixed queries $q_t \in M_t$ and linear maps $B_t : \mathbb{R}^Y \to \mathbb{R}^{d_t}$, forming $F = (B_t C_{q_t})_t$. Define `Resolves` ($\exists F,\ \ker F \subseteq K_*$, equivalently $D = GF$) and `Approaches` ($\forall \epsilon > 0\ \exists F\ \forall a, b, x \in B_V \cap \ker F:\ |(W_a - W_b)x| \le \epsilon$).

**Theorem 3 (Central-section transfer and attainment collapse; `Test.section`, `Plan.path`, `Factory.attained_iff`, `elicitation_iff`, `approaches_iff_linear`, `Approaches.rank_le`).**
1. *For every $\delta > 0$, any plan $p$ extracts a readout $F$ and a single action $a \in A$ with $a \in T_p(x, \delta)$ for all $x \in B_V \cap \ker F$, with first block $F_1$ independent of $\delta$. Under on-path attainment at $0$ (`Plan.attainedOnPath`), this holds at $\delta = 0$ as well.*
2. *On a fixed timetable $s$, the following are equivalent: (i) pointwise calibration with on-path attainment at $0$; (ii) elicitation; (iii) `Resolves`; and (iv) uniform value calibration with tree-wide attainment at every $x \in B_V$.*
3. *Uniform value calibration implies `Approaches`, which holds iff $D$ lies in the operator-norm closure of $\{GF : F\text{ legal}\}$ and always requires $\sum_t d_t \ge r$.*

**Theorem 4 (Precision clock and locked first support; `clock_iff`, `Plan.uniform.first`, `Locked.saturated`).**
1. *Prepending one scalar slot with any query $q_0$ makes `Approaches` on $s$ sufficient for uniform value calibration (using an unattained first risk $R_x(c) = c$ on $(0, \infty)$ and history-dependent loss rescaling). When $C_{q_0} = 0$, uniform calibration on $(1, \{q_0\}) :: s$ is equivalent to `Approaches` on $s$. Thus the minimum uniform total width lies in $\{b, b+1\}$, where $b$ is the minimum width for `Approaches`.*
2. *If a uniformly calibrated plan has total width at most $r$, then the linear support $L$ extracted from its first positive-width slot satisfies $K_* \subseteq \ker L$.*

---

## 4. Minimal Overlap and an Unbounded Nonattainment Separation

Embed any linear sensor $C_q : V \to \mathbb{R}^J$ into nonnegative finite-alphabet feedback via $P_q(x)_{j, \pm} = 1 + \|C_q\| \pm (C_q x)_j$ (`Feedback.binary`, `Reads.signal`, `Reads.binary_head`).

**Theorem 5 (Minimal overlap separation; `Overlap.totals`, `no_clock`, `same_slots`).** *For $n \ge 1$ on $V = \mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}^n$ (sup norm) with channels $C_L(x, y, z) = (x, z)$, $C_R(x, y, z) = (y, z)$, $C_0 = 0$, and action scores $0$ and $(x+y, z)$ ($r = 2n$): over all timetables, minimum total widths are $2n$ for `Approaches`, $2n + 1$ for uniform value calibration, and $3n$ for on-path center-attained pointwise calibration (and elicitation). On the fixed timetable $((1, \{C_0\}), (n, \{C_L\}), (n, \{C_R\}))$, uniform calibration succeeds while center-attained pointwise calibration fails; deleting the blank slot destroys uniform feasibility despite `Approaches` holding.*

**Theorem 6 (Unbounded nonattainment separation; `Tower.Network.separation`, `exact_elicits`, `exact_attainedUniform`, `unbounded`).** *For every integer height $h \ge 1$, there exists a finite-alphabet experiment with $2^h$ observation channels and $2^h + 1$ actions such that, over all finite timetables, conditional convex losses, and adaptive controllers:*

$$\min_{\text{uniform}} \sum_t d_t = 2^h + 1, \qquad \min_{\text{pointwise, on-path attained at } 0} \sum_t d_t = (h + 2) 2^{h-1}.$$

*The second minimum also holds for elicitation and everywhere tree-wide attained uniform calibration. Both optima use scalar slots, and their ratio $(h+2)2^{h-1}/(2^h+1)$ is unbounded as $h \to \infty$. The $2^h + 1$ uniform upper bound uses unbounded history-dependent conditional loss rescaling across the nonattained first scalar.*

**Proof sketch.** Build the recursive tower starting from $V_0 = \mathbb{R}$, $D_0 = \mathrm{id}$, $U_0 = \mathrm{id}$ by setting $V_{h+1} = V_h \times V_h \times \mathbb{R}^{r_h}$ (sup norm), $C_{h+1,(L,q)}(u,v,z) = (C_{h,q} u, z)$, $C_{h+1,(R,q)}(u,v,z) = (C_{h,q} v, z)$, $D_{h+1}(u,v,z) = (D_h(u+v), z)$, and right inverse $U_{h+1}(a, b) = (U_h a, 0, b)$, giving $r_h = 2^h$ and $n_h = (h+2)2^{h-1}$ ($h \ge 1$). Channel-closure of any readout kernel inside $\ker D_h$ forces $\ker F = \{0\}$ inductively (`Rigid.pair`), proving exact width $(h+2)2^{h-1}$ (`Exact.pair`). Applying the height-$h$ limiting rows to $u + tU_h z$ on the left and $v - tU_h z$ on the right achieves `Approaches` in $2^h$ scalar rows (`Limit.pair`), giving $2^h + 1$ uniform via Theorem 4(1). At total width $2^h$, Theorem 4(2) locks the first positive block to vanish on all $(u, v, 0)$, while any accuracy-$1/2$ tail must be injective on the $2^h$-dimensional subspace $\{(U_{h-1} a, U_{h-1} b, 0)\}$ (`Section.tail_lower`, `Section.lower`), ruling out $2^h$. $\square$

---

## 5. Full Feedback and Irrevocable Online Deadlines

**Theorem 7 (Full-feedback dimension; `Full.uniform_iff`, `Cost.width`).** *When every slot menu contains an injective channel gain, uniform calibration, on-path center-attained pointwise calibration, and elicitation all have feasible region $\sum_{t=1}^m d_t \ge r$ (equal-slot peak $\lceil r/m \rceil$ for $m > 0$).*

**Theorem 8 (Irrevocable online deadlines; `Online.deadline_iff`, `deadline_attained_iff`).** *When each slot $t$ must emit an irrevocable answer to linear task $W^t$ with cumulative prefix kernel $K_j = \bigcap_{t \le j} \ker D^t$ and rank $r_j = \operatorname{codim} K_j$, under full feedback both the uniform and on-path center-attained pointwise regions equal $\sum_{t=1}^j d_t \ge r_j$ for every $j \in \{1, \dots, m\}$ (equal-slot minimum $\max_{1 \le j \le m} \lceil r_j/j \rceil$; increments $r_j - r_{j-1}$ attain total $r_m$).*

---

## 6. Partial Feedback: Bandits and Trajectory Preferences

**Theorem 9 (Finite scalar-menu pointwise calibration; `Bandit.scalar_iff`).** *For a finite menu universe of scalar signals $C_q \in V^*$ with at most one query per slot, even pointwise calibration without attainment is equivalent to existence of a legal picked set $R$ with $\bigcap_{q \in R} \ker C_q \subseteq K_*$ (and whenever feasible, everywhere tree-wide attained uniform calibration also holds).*

**Theorem 10 (Bandits and trajectory preferences; `Bandit.pointwise_iff`, `contextual`, `Preference.pointwise`, `trajectories`).**
1. *For bandit coordinate queries $C_j x = x_j$, feasibility is equivalent to covering all critical coordinates across eligible positive-width slots (plus nonempty menus in every slot). For $C$ contexts and $K \ge 2$ arms with one context-action query per slot, the exact minimum is $CK$ free scalar slots (vs. $C(K-1)$ with full observation).*
2. *For affine pairwise trajectory comparisons $C_{ij} x = x_i - x_j$ on $N$ trajectories with free utilities, feasibility is equivalent to graph connectivity (minimum $N - 1$ free scalar slots, $K^H - 1$ on $K$-ary length-$H$ words even under adaptive pair selection).*

---

## 7. Horizon Laws, Acyclic MDPs, and Adaptive Stopping

**Theorem 11 (Additive word rewards; `Examples.{additive_cost, shared, independent, horizons}`).** *For additive stage scores $\sum_{t=1}^H R^t_{a_t} x$, the full-feedback dimension is the joint rank of the stage gap maps. For $K$-ary length-$H$ words ($H \ge 1$), shared, independent per-stage, and unconstrained per-word means cost $K - 1$, $H(K - 1)$, and $K^H - 1$ respectively.*

**Theorem 12 (Acyclic MDP report dimension; `MDP.{bellman, tied_iff, onto, dimension, features}`).** *In a known finite acyclic MDP with $K \ge 1$ actions, initial mass $\mu$, substochastic transitions $P_{sat}$, and unknown additive rewards $r_{sa}$: (1) a deterministic policy $\pi$ is optimal iff it is greedy at every node $s$ with occupancy $d_\pi(s) > 0$; (2) all deterministic policies tie iff the linear baseline-advantage map $A(r)_{s,b} = Q_r(v^0(r); s, b) - v^0_s(r)$ ($s$ live, $b \ne a_0$) vanishes, and $A$ is surjective; (3) the exact full-feedback dimension (and lower bound under `Approaches`) is $\#\{s\text{ live}\}(K - 1)$ for tabular rewards and $\operatorname{rank}(A \circ T)$ for linear features $r = Tx$.*

**Theorem 13 (Adaptive stopping contrast; `Stopping.{contrast, horizon, chain_horizon}`).** *For stop/continue with horizon $H$ and free unknown rewards per node, the exact dimension is $H$ on a chain and $2^H - 1$ on a binary observation tree.*

---

## 8. Finite Environments and Query Adaptation

**Theorem 14 (Decision-tree equivalence; `Finite.finite_iff`).** *For finite nonempty $I$ with fixed positive query mass, pointwise sequential convex calibration on $s$ is equivalent to a decision tree on $I$ where zero-width slots pass surviving environments unchanged, positive-width slots partition by exact equality of $P_q(i)$, and every leaf shares a common allowed action (yielding tree-wide attainment everywhere).*

**Theorem 15 (Adaptive vs. fixed-query address separation; `Address.totals`).** *Returning an $h$-bit address and its addressed bit in a $2^h$-bit table from deterministic single-bit queries costs exactly $h + 1$ adaptive versus $h + 2^h$ fixed-query coordinates.*

---

## 9. Limitations and Open Boundaries

1. **Population risks versus finite samples and precision.** All bounds measure population-level real report coordinates from $\delta$-near conditional minimizers, not sample complexity, bit precision, or runtime.
2. **Unbounded loss rescaling in Theorem 6.** The $2^h + 1$ uniform upper bound relies explicitly on unbounded history-dependent positive rescalings across the nonattained precision report; bounded loss scales change the hypothesis and remain open.
3. **Linear-ball structure and known transitions.** Theorems 3–13 assume linear values on a ball around a common tie and known finite acyclic transitions in the MDP theorems; unknown transitions and nonlinear risk-sensitive criteria require separate analysis.
4. **Unrestricted pointwise calibration for general vector channels.** Exact rank characterization of pointwise calibration without attainment for general vector sensors (beyond finite scalar menus in Theorem 9) remains open.

---

## 10. Machine-Checked Verification (Lean 4)

Every theorem in this paper (Theorems 1–15 and every entry in Table 1) is machine-checked in Lean 4 (`v4.33.0`) under `--trust=0` and `-DwarningAsError=true`. Running `./run.sh` verifies zero proof escape hatches, builds all local libraries, and executes `Audit.lean` via `Seinari.auditProject`, auditing 27 modules (26 source modules plus umbrella), 766 compiled declarations, and 409 theorem declarations in `Sequential` alongside 19 imported modules, 584 declarations, and 326 theorem declarations in `ConvexReports`, using only `Quot.sound`, `Classical.choice`, and `propext`.

| Paper Result | Lean Module(s) (`Sequential/`) | Exact Lean Symbols |
|---|---|---|
| Theorem 1 | `Protocol.lean` | `Plan.{attainedOnPath, attained, elicits}`, `calibration_iff_faces` |
| Theorem 2 | `Robustness.lean` | `Plan.local_iff`, `calibrates.around` |
| Theorem 3 | `Linear.lean`, `Factory.lean`, `Good.lean`, `Horizon.lean` | `Test.section`, `Plan.path`, `Factory.{attained_iff, elicitation_iff}`, `Reads.{regress, control}`, `approaches_iff_linear`, `Approaches.rank_le` |
| Theorem 4 | `Adaptive.lean`, `First.lean` | `clock_iff`, `Plan.uniform.first`, `Locked.saturated` |
| Theorem 5 | `Feedback.lean`, `Overlap.lean`, `Separation.lean` | `Feedback.binary`, `Reads.{signal, binary_head}`, `Overlap.{totals, no_clock, same_slots}` |
| Theorem 6 | `Tower.lean`, `Layers.lean`, `Forest.lean`, `Blowup.lean` | `Rigid.pair`, `Exact.pair`, `Limit.pair`, `accuracy`, `Section.{tail_lower, lower}`, `Network.{separation, exact_elicits, exact_attainedUniform, unbounded}` |
| Theorem 7 | `Horizon.lean` | `Full.uniform_iff`, `Cost.width` |
| Theorem 8 | `Online.lean`, `Prefix.lean`, `Deadline.lean` | `Due.slice`, `ready.first`, `Online.{build, deadline_iff, deadline_attained_iff}` |
| Theorems 9–10 | `Bandit.lean`, `Preference.lean` | `Bandit.{scalar_iff, pointwise_iff, uniform_iff, contextual}`, `Preference.{pointwise, trajectories}` |
| Theorem 11 | `Examples.lean` | `additive_cost`, `shared`, `independent`, `horizons` |
| Theorem 12 | `MDP.lean`, `Advantage.lean` | `MDP.{bellman, tied_iff, ker, onto, dimension, features}` |
| Theorem 13 | `Stopping.lean` | `Stopping.{contrast, horizon, chain_horizon}` |
| Theorems 14–15 | `Finite.lean`, `Address.lean` | `finite_iff`, `Address.totals` |

---

## References

1. D. Bini. Relations between exact and approximate bilinear algorithms. Applications. *Calcolo*, 17:87–97, 1980. <https://link.springer.com/article/10.1007/BF02575865>
2. S. Casalaina-Martin, R. Frongillo, T. Morgan, and B. Waggoner. Multi-observation elicitation. In *COLT*, PMLR 65:449–464, 2017. <https://proceedings.mlr.press/v65/casalaina-martin17a.html>
3. M. Chen, R. Gummadi, C. Harris, and D. Schuurmans. Surrogate objectives for batch policy optimization in one-step decision making. In *NeurIPS*, 32, 2019. <https://proceedings.neurips.cc/paper/2019/file/84899ae725ba49884f4c85c086f1b340-Paper.pdf>
4. P. F. Christiano, J. Leike, T. Brown, M. Martic, S. Legg, and D. Amodei. Deep reinforcement learning from human preferences. In *NeurIPS*, 30, 2017 (arXiv:1706.03741). <https://arxiv.org/abs/1706.03741>
5. V. de Silva and L.-H. Lim. Tensor rank and the ill-posedness of the best low-rank approximation problem. *SIAM J. Matrix Anal. Appl.*, 30(3):1084–1127, 2008 (arXiv:math/0607647). <https://arxiv.org/abs/math/0607647>
6. S. Emmer, M. Kratz, and D. Tasche. What is the best risk measure in practice? A comparison of standard measures. *Journal of Risk*, 18(2):31–60, 2015 (arXiv:1312.1645). <https://arxiv.org/abs/1312.1645>
7. J. Finocchiaro, R. Frongillo, and B. Waggoner. Unifying lower bounds on prediction dimension of consistent convex surrogates. In *NeurIPS*, 34, 2021 (arXiv:2102.08218). <https://proceedings.neurips.cc/paper_files/paper/2021/file/b91a76b0b2fa7ce160212f53f3d2edba-Paper.pdf>
8. T. Fissler and J. F. Ziegel. Higher order elicitability and Osband's principle. *Annals of Statistics*, 44(4):1680–1707, 2016 (arXiv:1503.08123). <https://arxiv.org/abs/1503.08123>
9. R. Frongillo and I. A. Kash. Elicitation complexity of statistical properties. *Biometrika*, 108(4):857–879, 2021 (arXiv:1506.07212). <https://arxiv.org/abs/1506.07212>
10. X. Jiang, L.-H. Lim, Y. Yao, and Y. Ye. Statistical ranking and combinatorial Hodge theory. *Mathematical Programming*, 127(1):203–244, 2011 (arXiv:0811.1067). <https://arxiv.org/abs/0811.1067>
11. A. Khalesi and P. Elia. Tessellated distributed computing. arXiv:2404.14203, 2024. <https://arxiv.org/abs/2404.14203>
12. A. Khalesi and M. R. D. Salehi. Typical solutions of multi-user linearly-decomposable distributed computing. arXiv:2512.09858, 2025. <https://arxiv.org/abs/2512.09858>
13. D. Krieg, E. Novak, and M. Ullrich. On the power of adaption and randomization. arXiv:2406.07108, 2024. <https://arxiv.org/abs/2406.07108>
14. N. Laha, A. Sonabend-W, R. Mukherjee, and T. Cai. Finding the optimal dynamic treatment regimes using smooth Fisher consistent surrogate loss. arXiv:2111.02826, 2021. <https://arxiv.org/abs/2111.02826>
15. T. Le, E. Riccietti, and R. Gribonval. Spurious valleys, NP-hardness, and tractability of sparse matrix factorization with fixed support. arXiv:2112.00386, 2021. <https://arxiv.org/abs/2112.00386>
16. W. Li, S. Shrotriya, and A. Rinaldo. $\ell_\infty$-bounds of the MLE in the BTL model under general comparison graphs. In *UAI*, PMLR 180:1178–1187, 2022. <https://proceedings.mlr.press/v180/li22g.html>
17. C. K. Ling and G. Manek. Scoring rules for adaptive multi-stage questions. Carnegie Mellon University project report, 2017. <https://www.cs.cmu.edu/~nihars/teaching/10709-Fa17/Fa17projects/multistage.pdf>
18. J. Müller. *Geometry of Optimization in Markov Decision Processes and Neural Network Based PDE Solvers*. PhD thesis, Universität Leipzig, 2024. <https://muellerjohannes.github.io/files/thesis-jm.pdf>
19. A. Y. Ng, D. Harada, and S. Russell. Policy invariance under reward transformations: Theory and application to reward shaping. In *ICML*, pp. 278–287, 1999. <https://ai.stanford.edu/~ang/papers/shaping-icml99.pdf>
20. L. Ouyang et al. Training language models to follow instructions with human feedback. In *NeurIPS*, 35, 2022 (arXiv:2203.02155). <https://arxiv.org/abs/2203.02155>
21. H. G. Ramaswamy and S. Agarwal. Convex calibration dimension for multiclass loss matrices. *JMLR*, 17(14):1–45, 2016. <https://www.jmlr.org/papers/volume17/14-316/14-316.pdf>
22. M. Saks. Boolean decision trees: Problems and results, old and new. Lecture notes, Rutgers University. <https://rutcor.rutgers.edu/Saks.pdf>
23. Seinari Research. Exact prediction dimension of convex surrogates. Companion paper and Lean 4 library (`ConvexReports`, `06-convex-surrogate-complexity`), December 2026.
24. Y. Shibukawa, T. Tsuchiya, S. Sakaue, and K. Yamanishi. Bandit and delayed feedback in online structured prediction. In *NeurIPS*, 38, 2025. <https://proceedings.neurips.cc/paper_files/paper/2025/file/2567c95fd41459a98a73ba893775d22a-Paper-Conference.pdf>
25. J. Skalse, L. Hammond, C. Griffin, and A. Abate. Invariance in policy optimisation and partial identifiability in reward learning. In *ICML*, PMLR 202:32033–32058, 2023. <https://proceedings.mlr.press/v202/skalse23a.html>
26. J. Skalse, L. Farrugia-Roberts, S. Russell, A. Abate, and A. Gleave. STARC: A general framework for quantifying differences between reward functions. In *ICLR*, 2024 (arXiv:2309.15257). <https://arxiv.org/abs/2309.15257>
27. J. Xu and G. Ge. Linear network codes for vector-linear network function computation over three-layer networks. arXiv:2608.01566, 2026. <https://arxiv.org/abs/2608.01566>
28. H. Ye, W. Zhou, R. Zhu, and A. Qu. Stage-aware learning for dynamic treatments. arXiv:2310.19300, 2023. <https://arxiv.org/abs/2310.19300>
