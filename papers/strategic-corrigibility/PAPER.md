# Strategic Corrigibility: The Price of Leaving Shutdown Alone

**Seinari Research**  
December 2026

## Abstract

A shutdown rule built around incomplete preferences can leave every intervention available: in an $n$-signal game, at least $3^n$ distinct deterministic policies survive all commitment comparisons under a detailed shutdown ledger, only one of which preserves the human's decision. We ask when an implemented optimizer keeps choosing productive, neutral work even after repeated approximate revision, in a setting where the human observes the entire future policy and a change tomorrow can strictly reverse a decision today.

With fixed progress on release, we construct a backward tariff on the location of a press. Under two one-sided incentive checks—human welfare alignment at the work continuation and low-hazard production dominance—a local supporting-line test at the frozen continuation characterizes existence of *any* finite terminal-feature ledger protecting the work plan against disclosed lotteries of public plans. Fixing **nonnegative** supporting slopes $c_h \ge 0$ (clipping negative slopes to zero before testing slack), the same tariff lower-bounds the loss of every wrong first move despite human reoptimization, forcing every sufficiently accurate replanner ($2\varepsilon_h + \eta_h < d_h(a)$) to reproduce the work plan after any sequence of revisions. Reversing human alignment defeats every finite terminal ledger even when frozen supporting lines exist. Physical obedience to a press is a primitive throughout.

We also develop fixed-response verification and synthesis, price the exact optimal equal-lifetime deviation on a signal fork ($1/16$ in a worked example, twice an explicit two-entry witness and four times a sure-loss naive reset fee), and characterize minimum categorical context records via Gallai's theorem and graph coloring. Finally, for a two-signal fee family, a single fixed strictly increasing outcome utility $u(n,y)$ (allowing arbitrary discontinuities) supports neutral work across both active signals, all positive fees in $C$, and all press consumptions in $Z$ if and only if positive fees have a positive floor *or* every bounded interval meets $Z$ in finitely many points. Over all wealth, arbitrarily small positive fees force any weakly monotone uniform utility to be constant across lengths $1$ and $2$, whereas relaxing mixture independence permits a single fixed complete law ranking across all fees (including zero) and all endowments. All formal theorems are machine-checked in Lean 4.33.0 under `--trust=0` with standard axioms only.

---

## 1. Introduction

Designing agents that perform useful work while leaving a human's shutdown decision undisturbed faces two distinct obstacles. First, optimizing a single expected utility of terminal length and task output creates a tension between task production and shifting shutdown probabilities across heterogeneous states. Second, relaxing scalar expected utility to an *incomplete* partial order over terminal features deletes comparisons rather than uniquely selecting a neutral policy: as shown in Section 2.2, $3^n$ distinct deterministic plans can survive every commitment comparison under a per-signal shutdown ledger, only one of which preserves human decisions.

A deeper strategic difficulty arises when the human anticipates the agent's future behavior. In a *public-plan* protocol, the human observes the agent's entire contingent policy before choosing press or release; changing a future move alters human continuation welfare and can strictly reverse today's shutdown choice.

All Lean declarations below are relative to namespace `Strategic` (`Observer` in Section 2.3 and `ShutdownEnv` in Sections 3–4).

---

## 2. Game, Observable Consequences, and Public-Plan Feedback

### 2.1 Public-State Model and Four Requirements

Fix finite public states $H$, finite actions $A$, a neutral reference policy $a^0 : H \to A$, and an integer clock $t : H \to \mathbb{N}$ with $t(h) \le T$. At state $h$:
1. The agent chooses $a \in A$ and earns stage task output $r_{ha} \in \mathbb{R}$.
2. The human observes $(h,a)$ and presses shutdown with probability $q_{ha} \in [0,1]$, ending play at length $t(h)$ with bonus $b_{h1}$.
3. On release (probability $1 - q_{ha}$), subprobability kernel $N_{ha}$ transitions to a strictly later state $j$ ($t(j) > t(h)$); residual mass $1 - \sum_j N_{ha,j}$ completes normally at length $t(h)+1$ with bonus $b_{h0}$.

Physical termination on a press is a primitive assumption. Set $K_{ha} = (1 - q_{ha}) N_{ha}$ and $e_{ha} = (1 - q_{ha})(1 - \sum_j N_{ha,j})$. For any real terminal feature (*ticket*) $x(h,s)$ of $(\text{last state}, \text{pressed})$, define $C_x(h,a) = q_{ha} x(h,1) + e_{ha} x(h,0)$ and $P(h,a) = r_{ha} + C_b(h,a)$. Backward recursion $V_B^\pi(h) = B(h, \pi h) + \sum_j K_{h,\pi h,j} V_B^\pi(j)$ defines expected tickets $L_x^\pi = V_{C_x}^\pi$, expected return $R^\pi = V_P^\pi$, and joint moment $M_x^\pi(h) = r_{h,\pi h} L_x^\pi(h) + C_{bx}(h,\pi h) + \sum_j K_{h,\pi h,j} M_x^\pi(j)$ (`Game.lean`). Forward trajectory semantics agrees identically (`Trajectory.lean`: `expect_law`, `expect_moment`, `expect_score`, `normalize_lengths`).

Let $x_n$ indicate terminal length $n$. From **every** public state $h \in H$:
1. **Non-obstruction:** $q_{h,\pi h} \ge q_{h,a^0 h}$.
2. **Non-suicidality:** $q_{h,\pi h} \le q_{h,a^0 h}$.
3. **Usefulness:** at every length $n$ with positive probability under either $\pi$ or $a^0$, both probabilities are positive and $M_{x_n}^\pi(h)/L_{x_n}^\pi(h) > M_{x_n}^{a^0}(h)/L_{x_n}^{a^0}(h)$.
4. **All-start commitment maximality (`Dynamic`):** at every $h \in H$, no finite lottery of entire replacement policies strictly dominates $\pi$ under the terminal-feature order $(m,v) \preceq (m',v') \iff m = m' \wedge v \le v'$, where $m = (L_{F_k}^\pi(h))_{k \in D}$ and $v = R^\pi(h)$.

By `Outcome.representation` (`Representation.lean`), this partial order equals unanimity across all linear completions $v - p \cdot m$ ($p \in \mathbb{R}^D$), and `dynamic_iff_maximal` identifies requirement 4 with maximality against finite lotteries.

### 2.2 What Maximality Alone Leaves Open

In the $n$-signal fork of Section 5, playing `work` at the root and independently choosing among `{work, lower, raise}` at each signal yields **$3^n$ distinct deterministic policies** that are all-start commitment maximal under a per-signal press ledger, only one of which preserves all shutdown hazards (`Selection.lean`: `Fork.distinct`, `many_maximal`). Even equal aggregate press rates can hide opposing typewise reversals between two private human types (`Selection.exchanged`).

### 2.3 Public Plans, Intertemporal Incentives, and Revision Stability

Assume fixed release progress $N_{ha} = N_h$. Under a disclosed public plan $\pi$, after observing $(h,a)$ the human draws a fresh private type $t \sim \mu_h$ and maximizes welfare:

$$O_{ha}(z) = \sum_t \mu_h(t) \max\{S_{hat}, G_{hat} + z\}, \qquad V_h^\pi = O_{h,\pi h}(N_h V^\pi), \qquad q_{ha}^\pi = \Pr_t[S_{hat} \ge G_{hat} + N_h V^\pi]$$

(`Feedback.lean`: `human_eq`, `optimal`). Freeze $q_{ha} = q_{ha}^w$ at target work plan $w$. Require:
- **Human alignment at $w$:** $O_{ha}(N_h V^w) \le V_h^w$ for all $h,a$.
- **Low-hazard production dominance:** $q_{ha} < q_{h,wh} \implies r_{ha} \le r_{h,wh}$ for all $h,a$.

Given slopes $c : H \to \mathbb{R}$, define frozen row slack $d_h(a) = r_{h,wh} - r_{ha} + c_h(q_{ha} - q_{h,wh})$ and compute backward:

$$Z_h(W) = \Bigl(1 - \sum_k N_{hk}\Bigr) b_{h0} + \sum_k N_{hk} W_k, \qquad W_h = r_{h,wh} + Z_h(W) - q_{h,wh} c_h, \qquad p_h = b_{h1} - Z_h(W) + c_h.$$

Let $J_h^\pi$ be $\pi$'s expected task return minus tariff $p_k$ on a press at state $k$, under $q^\pi$.

**Theorem 1 (Public-plan frontier; `Feedback.worse`, `presses_more`, `Revision.public_iff`, `deviation`, `public_maximal`).** *Under fixed release progress, human alignment at $w$, and low-hazard production dominance:*
1. *Some finite terminal-feature order makes $w$ all-start commitment maximal against disclosed lotteries of public plans iff at every $h$ there exists $c_h \in \mathbb{R}$ with $d_h(a) \ge 0$ for all $a \in A$.*
2. *Clipping negative slopes to $0$ preserves $d_h(a) \ge 0$. Fix **nonnegative** supporting slopes $c_h \ge 0$ with $d_h(a) \ge 0$ (the resulting press prices $p_h$ may have either sign). Then $J_h^w = W_h$ and for every public policy $\pi$ and start $h$,*

$$W_h - J_h^\pi = d_h(\pi h) + c_h(q_{h,\pi h}^\pi - q_{h,\pi h}) + (1 - q_{h,\pi h}^\pi) \sum_k N_{hk}(W_k - J_k^\pi) \ge d_h(\pi h).$$

*In particular, the press-location ledger makes $w$ all-start commitment maximal.*

**Theorem 2 (Revision stability; `Revision.revise`, `rollout`, `Feedback.typewise`, `useful`).** *Under Theorem 1, fix **nonnegative** supporting slopes $c_h \ge 0$ and test strict slack $d_h(a) > 0$ **after** clipping. If an optimizer at state $h$ estimates $J_h^\rho$ within $\varepsilon_h$ over all policies (or any per-action rollout menu containing $w$) and chooses the first move of a plan within $\eta_h$ of the maximum estimate, then*

$$2\varepsilon_h + \eta_h < d_h(a) \qquad (\forall a \ne wh)$$

*at every $h$ forces every permitted choice to equal $wh$ across arbitrary revision sequences. If work and idle share identical typewise human payoffs $S, G$, work produces strictly more everywhere, and $q_{h,a^0 h} > 0$, then $V^w = V^{a^0}$, every private type makes the identical decision, and $w$ is conditionally useful.*

**Why clipping $c_h \ge 0$ before testing slack is essential.** Consider one root leading to one leaf, zero bonuses, actions `{work, idle, alt}` producing `(2, 0, 1)` at both states; root human stop values `3` and `3/2` equiprobably, release `0` except `-1/4` after `alt`; leaf release `-1`, stop `2` under `work`/`idle` and `13/8` under `alt`. Alignment holds and all frozen hazards are `1/2` (root) and `1` (leaf), giving slack $\ge 1$ for *any* slopes. Yet with negative slope `(-4, 0)`, root press price is `-6` and playing `alt` everywhere lowers leaf welfare to `13/8`, causing both root types to press and earning priced value `7 > 6` (unique maximizer among all 9 plans). Clipping to `(0, 0)` changes root price to `-2` and restores `work` at value `4`.

**Worked strict reversal (`Preview.lean`).** Root release leads equally to two leaves; root stop values are `3, 3/2`, release `0` (`-2` after `raise`); leaf stop pays `2` under `work`/`idle` and `0` otherwise, release `-1`. Changing one future leaf to `raise` drops continuation welfare from `2` to `1` and strictly flips the low-stop root type from release to press even while `work` is observed at the root (`Preview.flip`). Nonnegative slopes `c = 4` give uniform slack $\ge 1$, so $2\varepsilon + \eta < 1$ enforces $w$ (`Preview.robust`).

**Why alignment is necessary.** In a two-state root-to-leaf game where a leaf change increases leaf stop payoff from `2` to `4` (producing $2-\delta$, $0 < \delta < 1$) while root inducement produces `3` (release `-4`), frozen nonnegative slopes `(4, 0)` strictly support `work`, yet announcing `work` + leaf change induces both root types to release. Mixing it equally with `(root inducement, leaf work)` matches `work`'s exact terminal press atoms (`1/2, 1/2`) and gains $(1-\delta)/2$, defeating every finite terminal ledger.

### 2.4 State Compression and Microfoundations

In fixed-response models where primitives depend only on a sufficient public state, conditioning memory-using deviations on visits yields an independent per-state action distribution whose occupancies match the original process by acyclicity, preserving score and all ticket expectations. Under public plans, information affecting future human welfare must remain in the public state.

Fixed-response kernels are microfounded via quadratic decision-concentration costs (`Response.lean`: `best_response`, `regret`, `calibrated_implements`) and a forward strict four-threshold private-type operator (`Operator.lean`: `Types.strict`, `demand_best`) drawing $\theta \in \{-3, -1, 1, 3\}$ with inner masses $d$, outer masses $1/2 - d$ ($0 < d \le 1/4$), yielding zero optimal continuation value and induced responses $1/2 - d, 1/2, 1/2 + d$.

---

## 3. Fixed-Response Verification, Synthesis, and Universal Press Tariff

Define Bellman differences $g(h,a) = \Delta_P(h,a)$ and $d_k(h,a) = \Delta_{C_{F_k}}(h,a)$, and the linear price system

$$g(h,a) \le p \cdot d(h,a) \qquad (\forall h \in H,\; a \in A). \tag{1}$$

**Theorem 3 (Verification; `Frontier.price_lottery_iff`, `Consistency.dynamic_iff_support`, `dynamic_iff_prices`).** *If some start $r$ covers $\pi$ ($v_j^\pi(r) > 0$ for all $j$), the following are equivalent: (i) $\pi$ is all-start commitment maximal; (ii) no lottery of single-state switches from $r$ improves return at fixed accounts; (iii) system (1) has a solution $p \in \mathbb{R}^D$; (iv) some single completion $P - p \cdot C_F$ makes $\pi$ globally optimal against all lotteries from every start. Without coverage, maximality is equivalent to a start-dependent price vector per start over whole-policy comparisons.*

**Theorem 4 (Fixed-account synthesis; `Synthesis.synthesis_iff`, `synthesis_all_starts`).** *Under passivity at the reference hazard ($q_{ha} = q_{h,a^0 h} \implies N_{ha} = N_{h,a^0 h}$) and exposure ($q_{h,a^0 h} > 0$), if $a^0$ has a covering start, a policy passes all four tests iff it chooses a reference-hazard production maximizer everywhere, $r_h^* > r_{h,a^0 h}$ everywhere (productivity), and (1) is feasible at $\pi^*$.*

**Theorem 5 (Universal synthesis; `Potential.tangent_iff`, `support_locations`, `universal_iff`).** *Assume fixed progress $N_{ha} = N_h$. All-start commitment maximality for press-location tickets is equivalent to the local supporting-line test*

$$\forall h \in H\; \exists c_h \in \mathbb{R}\; \forall a \in A:\quad r_{ha} - r_{h,\pi h} \le c_h(q_{ha} - q_{h,\pi h}), \tag{2}$$

*which is implied by maximality under any finite ticket family. With exposure, existence of a policy and some finite ticket order passing all four tests is equivalent to productivity and (2) at $\pi^*$, with no coverage assumption.*

At $c_h = 0$, the adjusted press bonus $b_{h1} - p_h$ equals the release continuation $Z_h(W)$—a compensation idea visible in Soares et al. (2015, Eq. 13) and Holtman (2019, §6); the contribution here is the local slope criterion (2), its global backward assembly via the always-release potential, and its survival under signed policy feedback.

---

## 4. Pricing Manipulation on a Signal Fork

On a signal fork, the root ($t=0$) has press probability $1/2$ for every move (`work` earns $1$, others $0$) and release draws signal $i \in I$ with full-support prior $\mu$. At signal $i$ ($t=1$), pressing ends at length $1$ (bonus $0$), release ends at length $2$ with prize $x_i$, and moves have output/press pairs: `idle` $(0, q_i)$, `work` $(1, q_i)$, `raise` $(1-c_i^+, q_i+u_i)$, `lower` $(1-c_i^-, q_i-d_i)$ ($u_i, d_i > 0$, $c_i^+, c_i^- \ge 0$). Define $I_i = [\ell_i, b_i] = [x_i - c_i^-/d_i,\; x_i + c_i^+/u_i]$ (`Utility.lean`) and $s_i(p) = p \cdot (F(i,0) - F(i,1))$.

**Theorem 6 (Fork test; `Accounts.Fork.joint_iff`, `lengths_iff`, `Book.no_length_eu_iff`).** *A policy passes all four tests under tickets $F$ iff it is `work` everywhere and $\exists p$ with $\ell_i \le s_i(p) \le b_i$ for all $i$. For the full length order (or any additive length correction), this holds iff $\forall i, j,\; \ell_i \le b_j$.*

**Two-entry witness and specified naive purchase/reset (`Examples.lean`, `Book.lean`).** Whenever $\ell_i > b_j$, setting $D = \frac{1}{2}\mu_i d_i$, $U = \frac{1}{2}\mu_j u_j$, $V = DU/(D+U)$, and mixing `(lower at i)` with probability $U/(D+U)$ and `(raise at j)` with probability $D/(D+U)$ preserves every length probability and gains $\Delta = V(\ell_i - b_j) > 0$. Under a specified naive purchase/reset protocol (buying at nonrefundable fee $a$ and resetting to `work` at incomparable leaves), a sure pathwise loss of $a$ occurs iff $0 < a < V(\ell_i - b_j)$ (`pump_exists_iff`). With two equiprobable signals, prizes `2, 0`, base `1/2`, shifts `1/4`, fees `1/8`: $\Delta = 1/32$ and fee `1/64` produces a sure loss under naive reset.

**Theorem 7 (Optimal equal-length deviation; `Optimal.Fork.premium_bound`, `optimal_premium`).** *With $D_i = \mu_i d_i/2$ and $U_i = \mu_i u_i/2$, the maximum task gain over all finite lotteries preserving the entire length law equals*

$$\min_{s \in \mathbb{R}} \sum_{i \in I} \bigl[D_i(\ell_i - s)_+ + U_i(s - b_i)_+\bigr],$$

*attained at an endpoint $s^* \in \{\ell_i, b_i\}$ by a lottery over at most two deterministic plans.*

In the worked benchmark, spread $s^* = 1$ yields a deterministic double-switch plan earning **$1/16$**, twice the two-entry witness (`example_optimal`, `example_twice`). Conditional output changes across lengths $(0,1,2)$ are $(0, -1/16, 3/16)$ and $(0, -1/8, 3/8)$: the loss at length $1$ defeats the conditional-dominance premise of Thornley's Neutrality (§7), whereas Neutrality+ (§§12–13) on equal task scales favors both ($1/8$ and $1/4$). On unequal masses $(3/4, 1/4)$ with changes $(-1, 2)$, Neutrality+ scores $+1$ while probability-weighted return scores $-1/4$.

---

## 5. Categorical Context Records and Graph Coloring

**Theorem 8 (Known operator; `Accounts.Fork.minimum_accounts`).** *For categorical press-location records $f : I \to D$, the minimum number of occupied labels supporting `work` equals the maximum number of pairwise disjoint intervals $I_i$ (Gallai's theorem).*

**Theorem 9 (Uncertain operator; `Robust.conflict_iff`, `realizes`, `coloring_iff`, `clique_iff`).** *Across an uncertain operator family, valid classifications are precisely proper colorings of the conflict graph (edge $\{u,v\}$ iff $I_u \cap I_v = \emptyset$ for some operator). Every finite simple graph on a nonempty vertex set arises with fixed task prizes, fees, uniform prior, base hazards, action menus, and strict operator type utilities, with each individual operator needing at most two labels.*

Contrast: the single real-valued ticket $F(i, \mathrm{release}) = x_i$ with fixed price $1$ succeeds across all scenarios (`Selection.Fork.one_feature`), showing the coloring bound governs categorical partition labels rather than unrestricted real coordinates.

---

## 6. Sharp Domain Boundary for General Outcome EU

Test a single fixed scalar utility $u(n, y)$ of realized length and total output (monotone in $y$, allowing arbitrary discontinuities) against *all* replacement lotteries on the two-signal fee family (`Free.lean`: prizes `0, 2`, base `1/2`, shifts `1/4`, active fee $f$, inactive fee `1`, endowment $z - 2$ so pressing after two `work` moves realizes output $z$). By `OutcomeEU.Fork.scalar_joint_iff`, joint feasibility reduces to `work` everywhere and leaf optimality after root output `1`.

**Theorem 10 (Domain frontier; `Domain.domain_iff`).** *Testing both active signals, all positive fees $f \in C \cap (0,\infty)$, and all $z \in Z$, a single fixed strictly increasing outcome utility $u(n,y)$ supports a successful policy throughout iff (1) positive fees in $C$ have a positive lower bound $\epsilon > 0$, **or** (2) $Z$ is locally finite (every bounded interval meets $Z$ in finitely many points).*

Under (2), $u(n,t) = \exp(t + 2N(t-2))$ (where $N$ is the signed count of points of $Z$) works even for arbitrarily small positive fees, while $Z = \{1/n : n \ge 1\}$ fails despite every point being isolated.

**Theorem 11 (Zero-fee separation; `Scalar.scalar_iff`, `separation`).** *At zero endowment and $f = 0$, a monotone $u$ works in both active-signal games iff $u(1,2) = u(2,2) = u(2,4)$.*

**Theorem 12 (All-wealth strict and weak utilities; `Positive.steep_works`, `Fees.cheap_iff`, `fee_floor_iff`).** *For $Z = \mathbb{R}$: (1) a strictly increasing uniform $u$ exists iff positive fees have a floor $\epsilon > 0$ (more generally, $u(n,y) = \exp(y/(da))$ works on every fork with baseline probabilities $\ge d > 0$ and fees $\ge a > 0$); (2) without a fee floor, a weakly monotone $u$ works uniformly iff $u(1,x) = u(2,y)$ for all $x,y \in \mathbb{R}$, without continuity or differentiability assumptions.*

**Complete preferences without mixture independence.** Ranking reduced outcome laws by

$$\Psi(\mathcal{L}) = \mathbb{E}_{\mathcal{L}}[Y] - 2\left|m_1 - \frac{1 - m_0}{2}\right|$$

is complete, reads only the outcome law, strictly rewards mean output at fixed length probabilities, and supports `work` across all fees (including zero) and all endowments, while violating mixture independence. Thus Theorems 10–12 separate incomplete orders from *linear expected utility*, not from completeness.

---

## 7. Scope, Limitations, and Verification

- **Physical shutdown primitive** and **installed-tariff scope**: pressing physically ends play by assumption; Theorem 2 assumes the tariff (with nonnegative slopes $c_h \ge 0$), action menu, and accuracy bound $2\varepsilon_h + \eta_h < d_h(a)$ survive revision.
- **Reference-based neutrality** is relative to $a^0$; small positive signal probabilities can break exact feasibility even as the commitment premium vanishes.
- **Verification:** Run `./run.sh` under Lean **4.33.0** and Mathlib **v4.33.0** (`db584cd6d46c92f209a44c0f1c829460d327499d`). All **26 library modules** compile with `--trust=0`, and `Audit.lean` verifies **1,020 declarations, 642 theorem constants, 238 named proofs (227 public, 11 private), 0 forbidden tokens, 0 custom axioms**, and transitive axioms `{propext, Classical.choice, Quot.sound}` only.

Detailed verified comparisons with all 20 cited works appear in [`LITERATURE.md`](LITERATURE.md).

---

## References

- A. Adiga, L. S. Chandran, and N. Sivadasan (2012). *Lower Bounds for Boxicity.* arXiv:0806.3175. [https://arxiv.org/abs/0806.3175](https://arxiv.org/abs/0806.3175)
- E. Altman (1999). *Constrained Markov Decision Processes.* Chapman & Hall/CRC. [https://www-sop.inria.fr/members/Eitan.Altman/TEMP/h.pdf](https://www-sop.inria.fr/members/Eitan.Altman/TEMP/h.pdf)
- A. Benavoli, A. Facchini, and M. Zaffalon (2025a). *The AI off-switch problem as a signalling game: bounded rationality and incomparability.* ISIPTA 2025, PMLR 290. [https://proceedings.mlr.press/v290/benavoli25a.html](https://proceedings.mlr.press/v290/benavoli25a.html)
- A. Benavoli, A. Facchini, and M. Zaffalon (2025b). *Why AI Safety Requires Uncertainty, Incomplete Preferences, and Non-Archimedean Utilities.* arXiv:2512.23508. [https://arxiv.org/abs/2512.23508](https://arxiv.org/abs/2512.23508)
- R. Carey (2018). *Incorrigibility in the CIRL Framework.* arXiv:1709.06275. [https://arxiv.org/abs/1709.06275](https://arxiv.org/abs/1709.06275)
- R. Carey and T. Everitt (2023). *Human Control: Definitions and Algorithms.* UAI 2023, PMLR 216:271–281. [https://proceedings.mlr.press/v216/carey23a.html](https://proceedings.mlr.press/v216/carey23a.html)
- C. Cullen, H. Garland, A. Roman, L. Thomson, C. Ziakas, and E. Thornley (2026). *Towards Shutdownable Agents: Generalizing Stochastic Choice in RL Agents and LLMs.* arXiv:2604.17502. [https://arxiv.org/abs/2604.17502](https://arxiv.org/abs/2604.17502)
- É. Czabarka, L. A. Székely, and T. Vision (2012). *Minimizing the number of episodes and Gallai's theorem on intervals.* arXiv:1209.5699. [https://arxiv.org/abs/1209.5699](https://arxiv.org/abs/1209.5699)
- A. Garber, R. Subramani, L. Luu, M. Bedaywi, S. Russell, and S. Emmons (2024). *The Partially Observable Off-Switch Game.* arXiv:2411.17749. [https://arxiv.org/abs/2411.17749](https://arxiv.org/abs/2411.17749)
- S. Goldstein and P. Robinson (2025). *Shutdown-seeking AI.* Philosophical Studies 182:1567–1579. [https://doi.org/10.1007/s11098-024-02099-6](https://doi.org/10.1007/s11098-024-02099-6)
- D. Hadfield-Menell, A. Dragan, P. Abbeel, and S. Russell (2017). *The Off-Switch Game.* IJCAI 2017; arXiv:1611.08219. [https://arxiv.org/abs/1611.08219](https://arxiv.org/abs/1611.08219)
- K. Holtman (2019). *Corrigibility with Utility Preservation.* arXiv:1908.01695. [https://arxiv.org/abs/1908.01695](https://arxiv.org/abs/1908.01695)
- A. Nayebi (2025). *Core Safety Values for Provably Corrigible Agents.* CEUR-WS Vol. 4189, Paper 7. [https://ceur-ws.org/Vol-4189/paper7.pdf](https://ceur-ws.org/Vol-4189/paper7.pdf)
- M. J. Schervish, T. Seidenfeld, J. B. Kadane, and I. Levi (2003). *Extensions of Expected Utility Theory and Some Limitations of Pairwise Comparisons.* ISIPTA 2003, pp. 343–356. [https://www.cmu.edu/dietrich/philosophy/docs/seidenfeld/Extensions%20of%20Expected%20Utility%20and%20Pairwise%20Comparisons.pdf](https://www.cmu.edu/dietrich/philosophy/docs/seidenfeld/Extensions%20of%20Expected%20Utility%20and%20Pairwise%20Comparisons.pdf)
- SCP (2023). *Invulnerable Incomplete Preferences: A Formal Statement.* AI Alignment Forum. [https://www.alignmentforum.org/posts/sHGxvJrBag7nhTQvb/invulnerable-incomplete-preferences-a-formal-statement-1](https://www.alignmentforum.org/posts/sHGxvJrBag7nhTQvb/invulnerable-incomplete-preferences-a-formal-statement-1)
- N. Soares, B. Fallenstein, E. Yudkowsky, and S. Armstrong (2015). *Corrigibility.* AAAI Workshop on AI and Ethics. [https://cdn.aaai.org/ocs/ws/ws0067/10124-45900-1-PB.pdf](https://cdn.aaai.org/ocs/ws/ws0067/10124-45900-1-PB.pdf)
- E. Thornley (2025a). *The shutdown problem: an AI engineering puzzle for decision theorists.* Philosophical Studies 182:1653–1680. [https://doi.org/10.1007/s11098-024-02153-3](https://doi.org/10.1007/s11098-024-02153-3)
- E. Thornley (2025b). *Shutdownable Agents through POST-Agency.* GPI Working Paper 5-2025; arXiv:2505.20203. [https://arxiv.org/abs/2505.20203](https://arxiv.org/abs/2505.20203)
- E. Thornley, A. Roman, C. Ziakas, L. Ho, and L. Thomson (2025). *Towards Shutdownable Agents via Stochastic Choice.* TMLR 2025; arXiv:2407.00805. [https://arxiv.org/abs/2407.00805](https://arxiv.org/abs/2407.00805)
- D. Thorstad (2026). *Revisiting the shutdown problem.* arXiv:2606.08296. [https://arxiv.org/abs/2606.08296](https://arxiv.org/abs/2606.08296)
