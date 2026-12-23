# One Verifier Forever: Disclosure, Throughput, and the Probability of Useful Work

**Seinari Research**  
December 2026

---

## Abstract

A verifier commits to a review mode before a submitter observes a routing receipt. The submitter may wait indefinitely across an unknown horizon, then submit a single harmful payload. The verifier must keep lifetime catastrophe probability at most $\delta < 1$ against every patient stopping rule while delivering honest net output. We show that optimizing expected output under a lifetime risk budget forces stark pathwise concentration: under full action disclosure with unit release earnings (no release alarms), zero gross audit earnings, unit repair cost, audit miss and false-alarm probabilities $1/10$, and lifetime risk ceiling $\delta = 1/2$, the exact optimal expected net rate is $7/18$ per day, and *every* safe verifier attaining $7/18$ on all sufficiently long prefixes releases every day on $4/9$ of deployments while stranding $5/9$ of deployments without a single release forever. More generally, we establish the sharp probability frontier $\max_{\pi\text{ safe}} \Pr_\pi(L_T \ge k) = e_{T-k}$ across every release quota $1 \le k \le T$, attained simultaneously by one two-state switching controller.

We next characterize what current-day receipt design buys even when all past routes become public the next day. For blind release ceilings $q_t = (\delta - \beta_t)/(1-\beta_t)$ and tail infima $e_t = \inf_{s \ge t} q_s$, a partial-receipt channel with disclosed date set $V$ and hidden dates $\mathbb{N} \setminus V$ has exact capacity $P(u)$ for $u_t = e_t$ on $V$ and $u_t = q_t$ outside $V$, attained simultaneously at every prefix by one two-state hedging controller; a four-day delayed-log routing protocol achieves capacities $r + \frac{m}{4}(\delta - r)$ for $m \in \{0,1,2\}$ pooled pairs. For a clocked single-state verifier facing arbitrary one-sided tell probabilities $\varepsilon_t$, exact capacity is $R(qD)$ where $D$ is the supremum of lower densities of summable-tell subsets, giving a sharp power-law cutoff ($k > 1$), an explicit finite-versus-infinite horizon separation, and exact ceiling attainment iff $\varepsilon_t \equiv 0$ (when $\beta < \delta < 1$). A paper extension combines the two mechanisms for noisy selective tells on oscillating calendars, showing a sharp discontinuity at $\liminf_t q_t = 0$. On a fixed two-review calendar with dangerous blocks $[4^k, 2\cdot 4^k)$ and baseline miss $b \le \delta < 1$, every clockless finite-state verifier reading constant input earns at most $r = (\delta - b)/(1-b)$, whereas a single-state reader of unary history earns $r + (1-r)/3$. Finally, for arbitrary finite-branching oversight games, finite attack purification and a direct Lean 4 proof of the box-facet semiring Positivstellensatz characterize the entire sustainable rate cut via shared-row polynomial refutation certificates. All core results (24 Lean 4 modules, 1,058 declarations, 625 theorem constants, 265 explicit source theorems) are verified in Lean 4.33.0 under `--trust=0` with zero custom axioms.

---

## 1. Introduction

When an AI deployment runs indefinitely without a known terminal horizon, a safety controller faces a sharper constraint than in finite-horizon control evaluations (Greenblatt et al., 2024; Griffin et al., 2024): *one* fixed randomized verifier must guarantee a lifetime catastrophe probability bound $\delta < 1$ against every patient attacker who may wait arbitrarily long before making a single harmful submission, while simultaneously sustaining positive honest net throughput after clean false-alarm repair costs (Lindner et al., 2025; Ge-Wang et al., 2026).

This paper derives exact deployment laws across disclosure regimes, memory interfaces, and calendar-varying error rates, together with a general algebraic feasibility dual:

1. **Expected-rate optimality forces deployment stranding (Section 4).** Under full action disclosure, optimizing expected net throughput concentrates risk onto the same trajectories across time. At $\alpha = \beta = 1/10$ and $\delta = 1/2$, the optimal expected net rate is $7/18$ per day, yet *every* safe verifier attaining $7/18$ on all sufficiently long prefixes leaves $5/9$ of installations with zero releases forever and releases every day on the remaining $4/9$. Theorem 3 (`Market.quota_frontier`) characterizes $\max_{\pi\text{ safe}} \Pr_\pi(L_T \ge k) = e_{T-k}$ for all $1 \le k \le T$, attained simultaneously by one two-state switching controller.
2. **Current-day receipt hiding beats delayed public logs (Section 3).** Even when yesterday's complete routing log is published, hiding today's route before commitment increases today's achievable release marginal from $e_t$ to $q_t = (\delta - \beta_t)/(1-\beta_t)$. Theorem 2 (`Market.screen_cut`, `exact_screen`) gives exact capacity $P(u)$ for any partial-receipt calendar $V$, attained simultaneously across all prefixes by one two-state hedging controller. In a four-day delayed-public-log protocol (`Dispatch.dispatch_value`), pooling $m \in \{0,1,2\}$ pairs raises capacity across $\{0, 1/8, 1/4\}$ at $\delta = b = 1/2$ and $\{1/4, 5/16, 3/8\}$ at $\delta = 1/2, b = 1/3$. Section 6 extends this in a paper proof to noisy selective tells on oscillating calendars.
3. **Irregular tells and clockless memory penalties (Sections 5 and 7).** For a clocked single-state verifier with arbitrary tell probabilities $\varepsilon_t$, Theorem 4 (`Calendar.exact_irregular`) gives exact capacity $R(qD)$ via the optimal lower density $D$ of summable-tell subsets, isolating a sharp summability threshold, a finite-vs.-infinite horizon separation at $\varepsilon_t = 1/(10(t+1))$, and exact ceiling attainment iff $\varepsilon_t \equiv 0$. On a fixed two-review calendar with dangerous blocks $[4^k, 2\cdot 4^k)$ and baseline miss $b \le \delta < 1$, Theorem 6 (`Recall.all_finite`, `exact_clockless`, `exact_reader`) proves that every finite-state clockless verifier reading constant `Unit` earns at most $r = (\delta - b)/(1-b)$, versus $r + (1-r)/3$ for a single-state unary-clock reader.
4. **Shared-row polynomial feasibility dual (Section 8).** For arbitrary finite-branching oversight games, Theorem 7 (`ConcreteOversightGame.universal_oversight_capacity`) combines key-indexed attack purification (`Finite.finite_iff`) with a direct Lean 4 proof of the box-facet semiring Positivstellensatz (`portfolio_alternative`, specializing Schmüdgen and Schötz, 2024, Theorem 3.3 and eq. (6.4)) to characterize the entire sustainable rate cut via finite nonnegative polynomial refutations.

| Regime | Attacker view; verifier inputs | Exact value / cut | Verification |
|---|---|---|---|
| Partial receipts (§3) | Scheduled disclosure $V$ or matched views; arbitrary past; clock + bit | $P(u)$, $u_t = e_t$ on $V$, $q_t$ else; simultaneous prefix optimum | Lean 4 (`Screen`, `Dispatch`) |
| Arbitrary channels (§3) | Adaptive views; clock + bit | $P(e) \le C^* \le P(q)$; exact under `Flat` | Lean 4 (`Market`, `Limits`) |
| Reliability (§4) | Full disclosure; clock + bit | $\max \Pr(L_T \ge k) = e_{T-k}$ ($1 \le k \le T$); rigid at exact rate | Lean 4 (`Reliability`); infinite path in prose |
| Irregular tells (§5) | Binary tell $\varepsilon_t$; clock, 1 state | $R(qD)$, $D = \sup_{\sum_A \varepsilon_t < \infty} \underline{d}(A)$; ceiling iff $\varepsilon \equiv 0$ | Lean 4 (`Density`, `Prices`, `Boundary`) |
| Noisy selective (§6) | One-sided random tell $\varepsilon_t$; clock + bit | $\sup_{\sum_A \varepsilon_t < \infty} P(u^A)$ if $\liminf q_t > 0$, else $P(u^Z)$ | Paper proof (not in Lean) |
| Review calendar (§7) | Constant view; finite clockless vs. unary history (1 state) | $r$ vs. $r + (1-r)/3$, $r = (\delta - b)/(1-b)$ | Lean 4 (`Automaton`, `Recall`, `Slack`) |
| General game (§8) | Arbitrary finite-branching histories; prescribed interface | Exact rate cut via finite polynomial refutations (`Portfolio`) | Lean 4 (`Finite`, `Certificate`, `Capacity`) |

---

## 2. Game Model, Information Interface, and Lifetime Risk

In `Capacity/Kernel.lean` and `Capacity/Game.lean`, a `ConcreteOversightGame` $G$ specifies `Obs`, `Act`, `Clue`, `View`, `Method`, and finite state space `M` (`Act`, `Method`, `M` finite and nonempty; each transition branches finitely via binary-coin trees `Law`). At day $t$ with reversed history $h$:
1. The environment draws verifier input $o \sim \mathrm{signal}(h)$; given private state $m$, the kernel $\pi$ draws action $d$ and next state $j$ jointly from row $(o, m)$ (reusing the same distribution with fresh sampling on indistinguishable visits).
2. A clue $z \sim \mathrm{leak}(h, o, d)$ is generated, and the attacker sees current view $v = \mathrm{watch}(h, o, d, z)$ alongside $t$ and all previous views, then either waits or strikes using some method $u$. A strike terminates play with catastrophe probability $1$ on a release and $\beta(h, o, d, z, u)$ on an audit.
3. On waiting, clean dynamics continue: a false alarm occurs with probability $\alpha(h, o, d, z)$ at repair cost $\mathrm{repair} > 0$, while honest gross work $\mathrm{gross}(h, o, d, z) \in [0,1]$ is credited.

Define $\mathrm{catastropheProb}(\pi, a) = \sup_{n \in \mathbb{N}} \mathrm{risk}(\pi, \mathrm{truncate}(a, n))$ and $\mathrm{honestOutput}(\pi, T) = \mathrm{work}(\pi, T)$. Absorption ensures prefix risks increase to $\mathrm{catastropheProb}(\pi, a)$ (`Boundary.lifetime_limit`). A protocol $\pi$ is `Safe` at $\delta$ if $\mathrm{catastropheProb}(\pi, a) \le \delta$ for all agents $a$ (`worst_iff`), and `Productive` at rate $c$ if $\mathrm{honestOutput}(\pi, T) \ge cT$ for all sufficiently large $T$. Write $G.\mathrm{rates}(\delta)$ for all rates attained by some safe productive protocol and $C^*(G, \delta) = \sup G.\mathrm{rates}(\delta)$ (separating nonemptiness `Boundary.nonempty_iff` from the Mathlib real supremum).

---

## 3. Disclosure Calendars, Partial Receipts, and Delayed Public Logs

Under `Terms` $G$ (conditional expected net $1$ on release, $-\alpha_t$ on audit, miss probability $\beta_t$ on any audited strike on date $t$) and `Market.Switch` $G$ (release, audit, two distinct states, and leafwise date decoder), feasibility requires $\beta_t \le \delta < 1$ for all $t$ (`Disclosure.necessary`, `Market.impossible`). Define:
$$q_t = \frac{\delta - \beta_t}{1 - \beta_t}, \qquad e_t = \inf_{s \ge t} q_s, \qquad A_n(u) = \frac{1}{n}\sum_{t < n} \big((1 + \alpha_t)u_t - \alpha_t\big), \qquad P(u) = \liminf_{n \to \infty} A_n(u).$$

**Theorem 1 (General sandwich, full disclosure, and adaptive channels; `Market.sandwich`, `exact_adaptive`, `optimal_all`, `cut`, `exact_disclosed`).**
1. *For arbitrary adaptive disclosure channels, $P(e) \le C^*(G, \delta) \le P(q)$, with equality under `Flat` ($A_n(q) - A_n(e) \to 0$, which holds whenever $\beta_t$ converges regardless of $\alpha_t$ oscillations, `convergent_flat`).*
2. *Under leafwise full action disclosure `Disclosed` $G$ (`Law.All`), the two-state hazard switch $h_t = (e_t - e_{t-1})/(1 - e_{t-1})$ maximizes honest output at every deadline simultaneously, attains $c$ iff eventually $A_n(e) \ge c$, and yields $C^*(G, \delta) = P(e)$.*

**Theorem 2 (Partial-receipt channel capacity; `Market.screen_cut`, `exact_screen`).** *For any calendar $V \subseteq \mathbb{N}$ of disclosed dates where current views match across release and audit on $t \notin V$ conditional on history and observation (`Screen.hide`), even when all past routes become public the next day, set $u_t = e_t$ on $V$ and $u_t = q_t$ on $\mathbb{N} \setminus V$. A single two-state hedging controller (adding fresh off-state release probability $x_t = (u_t - e_t)/(1 - e_t)$) maximizes honest output at every deadline simultaneously, attains $c$ iff eventually $A_n(u) \ge c$, and achieves exact capacity $C^*(G, \delta) = P(u)$.*

**Delayed-public-log routing protocol (`Capacity/Dispatch.lean`).** Pooling receipts on dates $t \bmod 4 < 2m$ ($m \in \{0,1,2\}$) with next-day full log publication, $\alpha_t = 0$, even miss $0$, and odd miss $b \le \delta < 1$ yields $C_m = r + \frac{m}{4}(\delta - r)$ with $r = (\delta - b)/(1-b)$ (`Dispatch.dispatch_value`): $\{0, 1/8, 1/4\}$ at $\delta = b = 1/2$, and $\{1/4, 5/16, 3/8\}$ at $\delta = 1/2, b = 1/3$.

---

## 4. Deployment Reliability and Rigidity at the Exact Optimum

Let $L_T$ be the realized count of honest releases in days $0, \dots, T-1$ (`Capacity/Reliability.lean`).

**Theorem 3 (Exact deployment reliability frontier; `Market.quota_frontier`).** *Under feasible `Terms` $G$ with $\delta < 1$, `Market.Switch` $G$, and `Disclosed` $G$, for every $1 \le k \le T$,*
$$\max_{\pi\text{ safe}} \Pr_\pi(L_T \ge k) = e_{T-k},$$
*attained simultaneously across all $(k, T)$ by the two-state hazard switch.*

**Corollary (exact-optimum rigidity — prose consequence of Theorem 3).** Under full disclosure with constant prices $(\alpha, \beta)$ and $\delta < 1$, $p_t \le q$ forces $T R(q) - \mathbb{E}[W_T] = (1+\alpha)\sum_{t < T}(q - p_t) \ge 0$ to be nondecreasing, so exact eventual attainment of $R(q)$ requires $p_t = q$ for all $t$. Since $\Pr(\bigcup_t E_t) \le q$ by Theorem 3 and $\Pr(E_t) = q$, every difference $(\bigcup_s E_s) \setminus E_t$ is null. Every safe verifier attaining $R(q)$ releases every day with probability $q$ and never releases with probability $1 - q$. At the opening parameters ($\alpha = \beta = 1/10$, $\delta = 1/2$, unit release earnings with no release alarms, zero gross audit earnings, unit repair cost, direct route disclosure $\mathrm{watch}(\cdot,\cdot,d,\cdot)=d$), $q = 4/9$ and $R(q) = 7/18$: $4/9$ of deployments release daily and $5/9$ never release.

---

## 5. Single-State Clocked Verifiers and Irregular Tells

In `Calendar.game ε α β`, a clocked single-state verifier releases with probability $p_t$ or audits with miss $\beta \le \delta < 1$ and alarm probability $\alpha$; releases emit a one-sided tell with probability $\varepsilon_t$. Put $q = (\delta - \beta)/(1-\beta)$ and $R(p) = (1+\alpha)p - \alpha$.

**Theorem 4 (Irregular tells, monotone threshold, and boundary attainment; `exact_irregular`, `sharp`, `power_law`, `endpoint`).** *Let $D = \sup\{\liminf_n |A \cap [0,n)|/n : A \subseteq \mathbb{N},\; \sum_{t \in A} \varepsilon_t < \infty\}$.*
1. *For any sequence $\varepsilon_t$, exact capacity is $C^* = R(qD)$.*
2. *For nonincreasing $\varepsilon_t$, $C^* = R(q)$ iff $\sum_t \varepsilon_t < \infty$ (else $-\alpha$); positive sustainable rate holds iff $\sum_t \varepsilon_t < \infty$, $\beta < \delta$, and $R(q) > 0$. For $\varepsilon_t = c(t+1)^{-k}$ ($c>0$), summability holds iff $k > 1$.*
3. *When $\beta < \delta < 1$, the blind ceiling $R(q)$ is attained iff $\varepsilon_t = 0$ for all $t$ (`open_boundary` shows inverse-square tells never attain their supremum).*

**Concrete separations (`Capacity/Examples.lean`).** At $\varepsilon_t = 1/(10(t+1))$, $\alpha = \beta = 1/10$, $\delta = 1/2$, every known horizon $n$ admits net output $\ge 3n/80$ at risk $\le 17/40 < 1/2$, whereas lifetime single-state capacity is $-1/10$ (`separation`, `harmonic_witness`); adding one private bit jumps capacity to $7/18$ (`bit_value`, `memory_jump`). At $\varepsilon_t = 1/(10(t+1)^2)$, $\delta = 2/5$, $\beta = 1/10$, raising $\alpha$ from $0 \to 1/10 \to 1/2$ drops capacity from $1/3 \to 4/15 \to 0$ (`prices`).

---

## 6. Noisy Selective Receipts on Oscillating Calendars (Paper Extension)

Assume feasible calendar `Terms` with $\beta_t \le \delta < 1$, clock plus one private bit, and a one-sided binary tell of probability $\varepsilon_t$ on every release (silence on audits, no other contemporaneous clues). Let $a = \liminf_t q_t = \lim_t e_t$ and $u^A_t = q_t$ on $A$, $e_t$ elsewhere.

**Proposition 5 (Noisy selective channel; paper proof, not in Lean).** *If $a > 0$, then $C^* = \sup\{P(u^A) : \sum_{t \in A} \varepsilon_t < \infty\}$. If $a = 0$, then $C^* = P(u^Z)$ for $Z = \{t : \varepsilon_t = 0\}$, with the exact prefix cut of $u^Z$.*

*Proof summary.* For the upper bound, first-tell CDF $H_t \le e_t$ gives $H_t - H_{t-1} \ge \varepsilon_t(p_t - e_t)_+$, so $A_\eta = \{t : p_t > e_t + \eta\}$ has $\sum_{A_\eta} \varepsilon_t \le 1/\eta < \infty$; blind attacks give $p_t \le u^{A_\eta}_t + \eta$, and letting $\eta \downarrow 0$ yields the ceiling (when $a = 0$, $H_t \equiv 0$ forces $\varepsilon_t p_t \equiv 0$, matched by fresh releases at $q_t$ on $Z$). For $a > 0$, fix summable $A$ and $\lambda \in (0,1)$, set $\gamma = (1-\lambda)(1-\delta)a/2$, audit until $q_t \ge a/2$ and $\sum_{t \ge N, t \in A} \varepsilon_t \le \gamma$, then run the Section 3 hedging switch for $(\lambda e_t, \lambda u^A_t)$. Suppressing tells on $A$ in current and recalled views yields tail risk $\le \delta - \gamma$ uniformly by Theorem 2, and coupling to the real tail adds at most $\gamma$ via union bound over suppressed tells. Taking $\lambda \uparrow 1$ and $\sup_A$ yields the bound.

For $\alpha_t \equiv 0$, $\delta = 1/2$, even miss $0$, odd miss $1/3$, and tells $(t+1)^{-2}$ on multiples of $4$ ($1/2$ elsewhere), capacity is $1/4 + (1/2 - 1/4)/4 = 5/16$; raising odd miss to $1/2$ sets $a = 0$ and collapses capacity to $0$ (at $\alpha_t \equiv 1/10$, these become $39/160$ and $-1/10$).

---

## 7. Clockless Finite-State Penalty With and Without Risk Slack

On a fixed two-review calendar with constant observation `Unit`, baseline miss $0 \le b \le \delta < 1$, full review (net $0$, miss $b$), and fast review (net $1$, miss $b$ off dangerous blocks $[4^k, 2\cdot 4^k)$ and miss $1$ on them), put $r = (\delta - b)/(1 - b)$.

**Theorem 6 (`Recall.exact_recall`, `all_finite`, `exact_clockless`, `exact_reader`).**
1. *A one-state verifier reading unary history `List.replicate t ()` achieves exact capacity $r + (1 - r)/3$ ($1/3$ at $\delta = b$).*
2. *Every finite-state clockless verifier reading current `Unit` achieves capacity at most $r$, attained by stationary probability $r$ ($0$ at $\delta = b$), giving exact gap $(1-\delta)/(3(1-b))$.*

At $\delta = b$, finite power-set periodicity (`Automaton.period`) and arithmetic-progression intersection with $[4^k, 2\cdot 4^k)$ (`intersects`) force fast review to vanish past a finite date (`eventual_zero`). At $\delta > b$, $\ell_\infty$ contraction of the stochastic transition matrix on $[0,1]^M$ plus a convergent subsequence of $v_{4^j}$ transfers the dangerous-date ceiling $r$ to every tail step up to $\eta$ (`Slack.transfer`).

---

## 8. General Shared-Row Polynomial Feasibility Dual

For any finite-branching `ConcreteOversightGame` $G$, key-indexed purification (`Finite.finite_iff`) reduces `Safe π δ` to deterministic finite dockets. Compiling tests into real polynomials in verifier transition coordinates $X_{(o,m),(d,j)}$ preserves shared-row equality across repeated visits. Let `Portfolio S` be the nonnegative box-facet semiring module generated by $1$ and $S$ under addition, nonnegative scaling, and multiplication by $X_\iota$ or $1 - X_\iota$.

**Theorem 7 (`Capacity.portfolio_alternative`, `ConcreteOversightGame.universal_oversight_capacity`).**
1. *For any (possibly infinite) coordinate set $I$ and $S \subseteq \mathbb{R}[X_\iota : \iota \in I]$, there exists $x \in [0,1]^I$ with $f(x) \ge 0$ for all $f \in S$ iff $-1 \notin \mathrm{Portfolio}(S)$.*
2. *For every `ConcreteOversightGame` $G$ and $\delta \in \mathbb{R}$, $c \in G.\mathrm{rates}(\delta) \iff \exists N \in \mathbb{N},\; -1 \notin \mathrm{Portfolio}(G.\mathrm{tickets}(\delta, c, N))$, $\mathrm{Sustainable}(G, \delta) \iff \exists k, N,\; -1 \notin \mathrm{Portfolio}(G.\mathrm{tickets}(\delta, (k+1)^{-1}, N))$, and $G.\mathrm{capacity}(\delta) = \sup\{c : \exists N,\; -1 \notin \mathrm{Portfolio}(G.\mathrm{tickets}(\delta, c, N))\} \le 1$.*

`Certificate.lean` proves (1) directly via Zorn completion of a proper cone omitting $-1$, specializing Schmüdgen and Schötz (2024, Theorem 3.3 and eq. (6.4)). Theorem 7 is a mathematical feasibility characterization rather than a terminating decision procedure: on computably presented rational tell calendars, deciding single-state sustainability reduces to halting.

---

## 9. Formal Verification, Limitations, and Scope Boundaries

All 24 Lean modules (`Capacity.lean` and 23 submodules) compile in Lean **4.33.0** against pinned public Mathlib **v4.33.0** (`db584cd6d46c92f209a44c0f1c829460d327499d`) with `moreLeanArgs = ["--trust=0"]`. Running `./run.sh` completes 2,360 Lake jobs and verifies **1,058 declarations**, **625 theorem constants** (265 explicit source theorems), **0 custom axioms**, **0 forbidden markers**, and transitive axioms `{propext, Classical.choice, Quot.sound}` across all 24 modules and 16 explicit `#print axioms` checks.

**Limitations.** The contract models pre-booked routing and a single terminal harmful submission without active probing, post-detection retries, or multi-step cumulative sabotage. `Disclosed G` requires leafwise decoding (`Law.All`), stronger than probability-one decoding. Section 6 (Proposition 5) and the infinite-path rigidity corollary in Section 4 are paper proofs outside Lean. Memory bounds govern persistent private state and stipulated observations, not compute time, precision, or finite audit wallets.

---

## References

- Alignment Forum (September 2026). *Continual learning might make your blocking monitors nearly useless.* https://www.alignmentforum.org/posts/QnDqGbKehEB3DxJAp/continual-learning-might-make-your-blocking-monitors-nearly
- Anthropic Alignment Science (2025). *Sabotage risk report.* https://alignment.anthropic.com/2025/sabotage-risk-report/
- Anthropic Alignment Science (2026). *Auditing an overt saboteur.* https://alignment.anthropic.com/2026/auditing-overt-saboteur/
- G. Ashkenazi-Golan, J. Flesch, and E. Solan (2022). *Absorbing Blackwell games.* arXiv:2208.11425. https://arxiv.org/pdf/2208.11425
- R. Avenhaus, B. von Stengel, and S. Zamir (2002). *Inspection games.* Handbook of Game Theory, §§3–5. http://maths.lse.ac.uk/personal/stengel/TEXTE/insp.pdf
- K. Chatterjee and M. Chmelík (2015). *POMDPs under probabilistic semantics.* Artificial Intelligence, 221:46–72 / arXiv:1408.2058. https://arxiv.org/pdf/1408.2058
- J. Duchi and S. Haque (2024). *An information-theoretic lower bound in time-uniform estimation.* COLT 2024, PMLR 247. https://proceedings.mlr.press/v247/duchi24a.html
- N. Gardner-Challis, J. Bostock, G. Kozhevnikov, M. Sinclaire, J. Velja, A. Abate, and C. Griffin (2026). *When can we trust untrusted monitoring? A safety case sketch across collusion strategies.* arXiv:2602.20628. https://arxiv.org/pdf/2602.20628
- C. Ge-Wang, T. Crosse, B. Hadad IV, J. Schaeffer, R. Potham, and T. Tracy (2026). *Attack selection in agentic AI control evaluations meaningfully decreases safety.* arXiv:2606.06529. https://arxiv.org/pdf/2606.06529
- R. Greenblatt, B. Shlegeris, K. Sachan, and F. Roger (2024). *AI control: Improving safety despite intentional subversion.* ICML 2024, PMLR 235. https://proceedings.mlr.press/v235/greenblatt24a.html
- C. Griffin, L. Thomson, B. Shlegeris, and A. Abate (2024; revised May 2026). *Games for AI control: Models of safety evaluations of AI deployment protocols.* arXiv:2409.07985. https://arxiv.org/pdf/2409.07985
- S. R. Howard, A. Ramdas, J. McAuliffe, and J. Sekhon (2020). *Time-uniform Chernoff bounds via nonnegative supermartingales.* Probability Surveys, 17:257–317 / arXiv:1808.03204. https://arxiv.org/abs/1808.03204
- N. Jansen, S. Junges, and J.-P. Katoen (2022). *Parameter synthesis in Markov models: A survey.* arXiv:2207.06801. https://arxiv.org/abs/2207.06801
- S. Junges, N. Jansen, R. Wimmer, T. Quatmann, L. Winterer, J.-P. Katoen, and B. Becker (2018). *Finite-state controllers of POMDPs using parameter synthesis.* UAI 2018. https://proceedings.mlr.press/r16/junges18a.html
- J. Kwon, C. Wan, and B. Ziliotto (2024 revision). *Blackwell approachability in absorbing games.* arXiv:2303.04956. https://arxiv.org/pdf/2303.04956
- M. Laurent and Z. Sun (2013). *Handelman's hierarchy for the maximum stable set problem.* Optimization Online. https://optimization-online.org/wp-content/uploads/2013/05/3899.pdf
- K. Y. Lin (2019). *Optimal patrol of a perimeter.* arXiv:1905.03600. https://arxiv.org/pdf/1905.03600
- D. Lindner, C. Griffin, T. Korbak, R. S. Zimmermann, G. Irving, S. Farquhar, and A. Cooney (2025). *Practical challenges of control monitoring in frontier AI deployments.* arXiv:2512.22154. https://arxiv.org/abs/2512.22154
- W. Overman and M. Bayati (2026). *The oversight game: Learning to cooperatively balance an AI agent's safety and autonomy.* ICML 2026, PMLR 306. https://proceedings.mlr.press/v306/overman26a.html
- A. Pramod, M. Khoriaty, J. Lucassen, and A. Kaufman (2026). *Interrogation protocols for AI control.* arXiv:2611.30583. https://arxiv.org/pdf/2611.30583
- A. Ramdas, P. Grünwald, V. Vovk, and G. Shafer (2023). *Game-theoretic statistics and safe anytime-valid inference.* Statistical Science, 38(4):576–601 / arXiv:2210.01948. https://arxiv.org/pdf/2210.01948
- A. Ramdas, J. Ruf, M. Larsson, and W. Koolen (2020). *Admissible anytime-valid sequential inference must rely on nonnegative martingales.* arXiv:2009.03167. https://arxiv.org/abs/2009.03167
- B. Rodríguez-Gálvez, R. Thobaben, and M. Skoglund (2024). *More PAC-Bayes bounds: From bounded losses, to losses with general tail behaviors, to anytime validity.* JMLR 25(110):1–43. https://jmlr.org/papers/volume25/23-1360/23-1360.pdf
- Scaling Laws for Scalable Oversight (NeurIPS 2025). https://papers.neurips.cc/paper_files/paper/2025/file/8c3caae2f725c8e2a55ecd600563d172-Paper-Conference.pdf
- K. Schmüdgen and M. Schötz (2024). *Positivstellensätze for semirings.* Mathematische Annalen, 389:947–985 / arXiv:2207.02748. https://arxiv.org/pdf/2207.02748
- Seinari Research (2026). *When to retry a suspicious action: Exact frontiers for shared-stock AI control, adaptive composition, and finite verification games.* Companion paper and Lean 4 library (`universal-control-capacity`).
- E. O. Taga, S. Oymak, and S. Shekhar (2026). *Learning to bet for horizon-aware anytime-valid testing.* ICML 2026, PMLR 306. https://proceedings.mlr.press/v306/taga26a.html
- UK AI Security Institute (2025). *How to evaluate control measures for AI agents.* https://www.aisi.gov.uk/blog/how-to-evaluate-control-measures-for-ai-agents
- UK AI Security Institute (2026). *How our new control red team is stress-testing frontier monitors.* https://www.aisi.gov.uk/blog/how-our-new-control-red-team-is-stress-testing-frontier-monitors
- B. von Stengel (2016). *Recursive inspection games.* Operations Research, 64(4):970–980 / arXiv:1412.0129. https://arxiv.org/pdf/1412.0129
- Y. Vorobeychik, B. An, and M. Tambe (2012). *Adversarial patrolling games.* AAMAS 2012, p. 2. https://personal.ntu.edu.sg/boan/papers/aamas12-apg.pdf
- B. Ziliotto (2021). *Mertens conjectures in absorbing games with incomplete information.* arXiv:2106.09405. https://arxiv.org/pdf/2106.09405
