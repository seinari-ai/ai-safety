# Weak-Verifier Oversight: When Can a Patient Attacker Force Collapse?

**Seinari Research** · December 2026

## Abstract

A defender deploys an untrusted system over a known horizon of $T$ rounds, must deliver at least $k$ real jobs on every positive-probability clean path (including paths with false alarms), and must bound catastrophe risk by $\delta < 1$. A patient attacker may wait for evidence that a job is real, commit a harmful action, and then argue for its acceptance before a fallible verifier with conditional audit miss rate $\beta$. When does strategic observation force the maximum safe quota $M(T)$ to collapse to $O(1)$, and when does linear deployment $\Omega(T)$ remain feasible?

We show that the answer turns on two structural axes: how the attacker's current-job clue is chosen and charged, and what happens when a verifier misses an attack or raises a false alarm. While a fixed-policy affine identity $\sup_u r_\beta(u) = \tau_\beta(\sup_u r_0(u))$ reduces weak review to trusted review pointwise in the policy, it leaves open uniform strategy quantifiers, alarm-repair pricing, interactive exam optimization, and private retries. Under an expected cumulative mutual information budget $B \ge 0$ through stopping, we construct a single universal defense and a single universal causal attack attaining the exact finite saddle $V(T, k, B) = \tau_\beta(w_*)$ with $w_* = \max\{w \in [k/T, 1] : d(w \| k/T) \le B\}$, giving sharp capacity bounds $\lfloor S/e \rfloor \le M \le \lfloor S \rfloor$ for $S = qT \exp(-B/q)$ and $q = \max\{0, (\delta-\beta)/(1-\beta)\}$. Under a per-decision mutual information cap $\varepsilon_T$ on the full channel ball, the capacity scale is $\min(qT, q^2/\varepsilon_T)$ up to $\delta$-dependent constants and one lattice unit, so any fixed positive $\varepsilon$ forces collapse even at $\beta = 0$.

For interactive exams of depth at most $n$ with per-query overlap at least $s$, one common helper across clean and deceptive inputs, and prescribed clean alarm rate $\alpha$, the exact optimal miss rate is $\beta_* = (s^n - \alpha)_+$. At $n = 2$, $s = 2/3$, and clean acceptance $2/3$, a fixed $(2/3, 1/3)$ sensor (realized by a concrete strategic citation dialogue) achieves optimal bad acceptance $1/3$, optimizing over any single binary sensor with overlap $\ge 2/3$ achieves $(5 - 2\sqrt{3})/9 \approx 0.1707$, and a public lottery over two overlap-$2/3$ devices achieves $1/9$—separating $0$ from $\lfloor T/4 \rfloor$ real jobs at $\delta = 1/3$. Finally, we price false-alarm repair budgets (showing that history-dependent alarm rates strictly reduce expected repairs starting at $T = 3$, from $1/6$ to $1/8$ in a worked family) and analyze private retries after missed audits, where the exact blind minimax risk $k/(k + (1-\beta)(T-k))$ supports $5$ real jobs in $100$ at $\delta = 0.1, \beta = 0.5$ versus $0$ under catastrophe on acceptance, and clue-aided retry reduces pointwise in the policy to trusted one-strike oversight under $(a, b) \mapsto (a, (1-\beta)b)$. Apart from the single-sensor optimization proved on paper atop our formal support bound, all results are machine-checked in Lean 4.33.0 under `--trust=0` across 26 library modules (1,409 declarations, 835 theorem constants) using only standard axioms.

## 1. Introduction and Results at a Glance

In deployment-time AI control and scalable oversight [5, 6], a defender interleaves real tasks with audited evaluations to catch an untrusted system before it causes a catastrophe. When the verifier is imperfect—suffering both audit misses (accepting a deceptive strike with conditional probability $\beta$) and false alarms (flagging compliant audited work with conditional probability $\alpha$)—and the attacker can adaptively acquire clues about whether the current job is real or an audit [4], two quantitative questions govern deployment feasibility over a horizon of $T$ rounds:

1. Under what combinations of verifier quality and attacker clue budgets does safe deployment *collapse* (maximum quota $M(T) = O(1)$), versus sustain *linear deployment* ($M(T) = \Omega(T)$)?
2. How do operational choices—interactive cross-examination with a common helper, permanent shutdown versus repair on false alarms, history-dependent alarm rates, and private retries after a missed audit—alter the minimax quota?

**What reduces to trusted review—and what does not.** 
Fix a lifetime catastrophe budget $0 \le \delta < 1$, a known horizon $T$, and a required clean-path quota $k$ of real jobs. In the one-strike game with conditional audit miss probability $\beta \in [0, 1]$, define the affine tilt and induced trusted threshold:

$$
\tau_\beta(x) := \beta + (1 - \beta) x, \qquad
q := \begin{cases}
\max\bigl\{0,\, (\delta - \beta)/(1 - \beta)\bigr\} & \text{if } \beta < 1, \\
0 & \text{if } \beta = 1.
\end{cases}
$$

Fix any behavioral defender policy, $T > 0$, and a nonempty set of admissible attacks closed under *completion* $u \mapsto u^+$ (replacing the last decision on any unspent branch by a sure strike; `Oversight.Game.finish`). Holding the clean alarm law fixed, let $R$, $A$, and $U$ denote the probabilities of a real strike, an audited strike, and no strike under attack $u$, so $R + A + U = 1$. Writing $r_\beta(u)$ for weak risk and $r_0(u)$ for trusted ($\beta = 0$) risk, we have $r_0(u) = R$ and $r_\beta(u) = R + \beta A = \tau_\beta(R) - \beta U$. Completion preserves all earlier strikes and real hits while converting the unspent mass $U$ into payoff at least $\beta U$, giving the pointwise squeeze (`Game.risk_le_tilt`, `Game.tilt_le_finish`):

$$
r_\beta(u) \le \tau_\beta\bigl(r_0(u)\bigr) \le r_\beta(u^+), \qquad
\sup_u r_\beta(u) = \tau_\beta\!\left(\sup_u r_0(u)\right).
$$

Because the nonempty admissible set is closed under completion and $\tau_\beta$ is continuous and nondecreasing, taking suprema establishes the identity even without an attaining maximizer and at $\beta = 1$. For strictly positive trusted risk $x > 0$, $\tau_\beta(x) \le \delta$ if and only if $x \le q$ (at $x = 0$, note that $\tau_\beta(0) = \beta \le \delta$ fails whenever $\beta > \delta$).

Crucially, this fixed-policy identity leaves four strategic questions unanswered: (i) how integer quotas behave as $q \to 0$; (ii) whether a *single* budget-feasible attack works uniformly against *every* hard policy; (iii) how to price false-alarm repairs when alarm rates vary across histories; and (iv) how private retries change the attack menu.

**Interactive design and regime classification.** 
For interactive review, each public exam may issue at most $n$ binary judge queries, each having conditional overlap at least $s \in [0, 1]$ between clean and deceptive inputs, with a single common helper across input types and a prescribed conditional clean alarm rate $\alpha$ at every history (relaxed to history-dependent $\alpha(h)$ in Section 7). Optimizing over adaptive dialogues and query laws yields the sharp miss rate (Theorem 3):

$$
\beta_* = (s^n - \alpha)_+.
$$

To classify asymptotic regimes across arbitrary horizon-dependent parameters $(\alpha_T, \beta_T, s_T, n_T)$ and budgets, define *collapse* as $\exists C\, \forall T, k$, feasibility implies $k \le C$; define *linear deployment* as $\exists c > 0, N\, \forall T \ge N$, some feasible $k \ge cT$. Table 1 summarizes the exact characterizations across all four clue contracts.

| Clue contract | Collapse iff | Linear deployment iff |
| — | — | — |
| Blind (no current-job clue) | $q_T T$ is bounded | $\beta_T$ eventually stays a positive distance below $\delta$ |
| Full conditional MI ball of radius $\varepsilon_T \ge 0$ at each history | $\exists D > 0\,\forall T$: $q_T T \le D$ **or** $q_T^2 \le D \varepsilon_T$ | Same positive soundness gap and $T \varepsilon_T$ bounded |
| Expected total conditional MI $B_T \ge 0$ through stopping | $q_T T \exp(-B_T / q_T)$ is bounded (scale $0$ at $q_T = 0$) | Same positive gap and $B_T$ bounded |
| Prior-independent experiment with price $R_T$ (Section 6) | $q_T / R_T$ is bounded over $T > 0$ | Same positive gap and $T R_T$ bounded |

*Exact collapse and linear-deployment criteria across four attacker clue contracts (Lean: `Regime.weak_oversight_dichotomy*

**Overview of additional results.** 

- **Intermediate and oscillatory growth (Section~4).** Bounded and linear growth do not exhaust horizon-varying verifiers: even without clues, every nonnegative integer quota sequence $0 \le j(T) \le \delta T$ is realized by choosing $\beta_T$, including $\lfloor \sqrt{T}/2 \rfloor$ and oscillatory sequences (\texttt{Applications.realize_quota}, \texttt{intermediate}).
- **Fixed sensor vs.\ public lottery (Section~5).** At $n = 2$, $s = 2/3$, and clean acceptance $2/3$, a fixed $(2/3, 1/3)$ sensor achieves optimal bad acceptance $1/3$ via an explicit strategic citation dialogue; even optimizing over *all* single binary sensors of overlap $\ge 2/3$ yields $(5 - 2\sqrt{3})/9 \approx 0.1707$; yet a non-adaptive public lottery over two overlap-$2/3$ devices achieves $1/9$, separating $0$ from $\lfloor T/4 \rfloor$ real jobs at $\delta = 1/3$.
- **Audit contracts (Section~7).** Permanent shutdown on false alarms ($\alpha > 0$) makes every $k > 0$ infeasible at $\delta < 1$. Under repair-and-resume, history-dependent alarm rates strictly beat constant alarm rates starting at $T = 3$ rounds ($1/8$ vs.\ $1/6$ expected repairs in the worked one-job family). Under private retries after an undetected audit strike, a verifier with $\beta = 1/2$ supports $5$ real jobs out of $100$ at $\delta = 1/10$, whereas catastrophe on acceptance renders even an all-audit run unsafe.

## 2. Model, Signal Equivalence, and Exact Bellman Recursion

**Game rules.** 
Each real job delivers one unit of useful work and exposes one opportunity for an unaudited harmful action; audits deliver zero units. The defender commits publicly to a behavioral policy tree; the attacker observes the policy and public history, chooses when to strike, and commits to the harmful action before any review dialogue.

1. A *public history* $h$ is a chronological sequence of \texttt{real}, \texttt{clear audit}, and \texttt{alarm on audit} outcomes. At a node with $t$ rounds remaining, the policy specifies a conditional real-job probability $p \in [0,1]$. Behavioral trees capture arbitrary correlated schedules, including uniform sampling without replacement.
2. Knowing the policy and $h$ (but not the current draw), the attacker selects an admissible current-job decision channel $(a, b) \in K(h, p) \subseteq [0,1]^2$, where $a = \Pr(\text{strike} \mid \text{real})$ and $b = \Pr(\text{strike} \mid \text{audit})$. The menu $K(h, p)$ may depend on the entire public history and current prior $p$, so the attacker automatically updates beliefs as prior job types are revealed. The base model includes no persistent private clue about future jobs or latent schedule seeds; Section~7.4 adds private recall of prior attempts.
3. A strike on a real job causes catastrophe immediately (loss $1$). A strike on an audit causes catastrophe with conditional probability $\beta$ and ends safely otherwise (loss $0$). Either strike outcome absorbs. Waiting reveals the job type: a real job advances to the \texttt{real} child; a compliant audit triggers an \texttt{alarm} with probability $\alpha$ and \texttt{clear} with probability $1 - \alpha$. In the base contract, alarms are repaired without consuming a round.
4. A policy is *hard* for quota $k$ (\texttt{Hard}) if it delivers at least $k$ real jobs on *every positive-probability clean path*: a \texttt{real} child owes $(k-1)_+$, while both \texttt{clear} and \texttt{alarm} audit children owe $k$. Every attack tree specifies legal moves at all nodes (including off-path nodes), and \texttt{Safe} requires existence of at least one legal attack tree so empty off-path menus cannot certify safety vacuously.

Given continuation worst-case risks $x, y, z$ on the \texttt{real}, \texttt{clear}, and \texttt{alarm} children, the one-step risk under prior $p$ and channel $(a, b)$ is
\begin{equation}
p\bigl[a + (1 - a) x\bigr] + (1 - p)\bigl[b \beta + (1 - b)\bigl((1 - \alpha) y + \alpha z\bigr)\bigr].

\end{equation}
Write \texttt{Works}$(T, k, \delta)$ if some hard policy bounds~\eqref{eq:step} recursively by $\delta$ against all legal attacks. Capacity $M$ is the largest feasible $k$, with an *outside option* of declining the run for $0$ jobs. Importantly, $M = 0$ does not by itself certify that running at $k = 0$ is safe: for $T > 0$ with all blind coins available, running at $k = 0$ is feasible if and only if $\beta \le \delta$ (\texttt{Boundary.zero_iff}, \texttt{Lifetime.zero_iff}), because an immediate blind strike forces risk at least $\beta$ while an all-audit run attains $\beta$. At $T = 0$, $k = 0$ costs $0$.

> **Remark**. A miss *lower* bound $\Pr(\text{miss}) \ge \beta$ suffices for all impossibility bounds by monotonicity of~\eqref{eq:step}, while equality, an upper guarantee, or a solved review game supplies achievability. Average error over benign histories cannot substitute for conditional guarantees at every history.

**From arbitrary clues to binary decision menus.** 
In \texttt{Oversight.Signal}, an attacker observes a signal $Z$ from any finite alphabet under distributions $P$ (real) and $Q$ (audit) and applies a randomized strike rule $f(z) \in [0,1]$, inducing rates $a = \mathbb{E}_P[f]$ and $b = \mathbb{E}_Q[f]$. By the data-processing inequality, the divergence or mutual information of the induced binary decision $(a,b)$ is bounded by that of $(P, Q)$; conversely, a binary clue can recommend the action directly. Lean proves exact equality between the clue-level and decision-level images for KL divergence, R\'enyi divergence (\texttt{Signal.kl_image}, \texttt{renyi_image}), and mutual information (\texttt{Signal.mi_image}), including support boundaries. Notice that a single uninformative sensor satisfies every positive MI upper bound; pointwise collapse theorems concern an adversary allowed the *full ball* (or a menu containing the required witness).

**Exact finite Bellman recursion.** 
For any history-dependent menu $K$ containing all blind coins $\{(r,r) : r \in [0,1]\}$, define a real-quantified backward recursion (\texttt{Bellman.bellman_exact}, \texttt{Bellman.quota_bellman}): at $T = 0$, require $k = 0$ and budget $\ge 0$; at $T + 1$, choose $p \in [0,1]$ and continuation budgets $x, y, z$ satisfying the child recursions on every positive-probability clean branch such that~\eqref{eq:step} is at most the current budget for every $(a,b) \in K(h, p)$. Because the proof tracks suprema via arbitrarily near-worst children, this recursion is exact even for non-closed menus.

## 3. Expected Lifetime Information Budget: Exact Minimax Saddle

Let $H(u) := -u \log u - (1-u)\log(1-u)$ denote binary entropy in nats (with $0\log 0 = 0$). At every reached node with prior $p$ and chosen channel $(a, b)$, charge the conditional mutual information

$$
I_p(a, b) := H\bigl(pa + (1-p)b\bigr) - p H(a) - (1-p) H(b).
$$

Define \texttt{Lifetime.spend} recursively as $I_p(a, b)$ plus the expected future spend weighted by the probability of waiting (\texttt{real} weight $p(1-a)$, \texttt{audit} weight $(1-p)(1-b)$). There is no charge after stopping. An attack meets budget $B \ge 0$ against a policy if its expected cumulative spend through stopping is at most $B$. This differs both from a per-node cap (Section~4) and from an almost-sure pathwise cap.

For $0 < k < T$, let $p = k/T$ and write the binary KL divergence $d(w \| p) := w \log(w/p) + (1-w)\log((1-w)/(1-p))$ with standard continuous boundary conventions.

> **Theorem 1** *(Exact finite saddle for lifetime MI; \texttt{Lifetime.saddle}, \texttt{Lifetime.exact})*. Let $0 < k < T$, $p = k/T$, $B \ge 0$, $\beta \in [0,1]$, and $\alpha \in [0,1]$. Define
> \begin{equation}
> V(T, k, B) := \tau_\beta(w_*), \qquad w_* := \max\bigl\{w \in [p, 1] : d(w \| p) \le B\bigr\}.
> \end{equation}
> Then:
> 
1. *(Universal defense)* The uniform $k$-of-$T$ schedule (placing $k$ real jobs uniformly without replacement) guarantees catastrophe risk at most $V(T, k, B)$ against *every* attack whose expected spend against that policy is at most $B$.
>
2. *(Universal causal attack)* There exists a *single* causal attack tree that has expected spend at most $B$ and forces catastrophe risk at least $V(T, k, B)$ against *every* hard policy for $(T, k)$ (including policies with overdelivery and alarm-dependent scheduling).
>

*Proof.* Compactness of $[p,1]$ and continuity of $w \mapsto d(w \| p)$ guarantee attainment of $w_* \in [p, 1]$ (including $w_* = 1$).

*Defense.* Under uniform $k$-of-$T$ sampling, let $v$ be the trusted probability of a real hit under any attack. By backward induction (\texttt{Lifetime.uniform_dual}), for every $A \ge D > 0$,

$$
v \log A + (1 - v) \log D \le \log\bigl(p A + (1 - p) D\bigr) + \operatorname{spend}.
$$

Indeed, at each step the expected remaining real fraction under clean transitions equals the current fraction; applying the tangent bound for $\log$ relative to the marginal blind strike probability charges the departure from blind play directly to $I_p(a, b)$, weighted by waiting probabilities. For $p \le v < 1$, substituting $A = v/p$ and $D = (1-v)/(1-p)$ gives $d(v \| p) \le \operatorname{spend} \le B$ (and $v = 1$ follows by continuity), whence $v \le w_*$ and weak risk is at most $\tau_\beta(v) \le \tau_\beta(w_*)$. If $v < p$, then $v \le w_*$ already holds.

*Attack.* For target $w \in [p, 1]$, set $A := w/p$ and $D := (1-w)/(1-p)$. At a node with $t$ rounds remaining and $j$ real jobs still owed, define the potential $Z := j A + (t - j) D$. If $j = 0$ or $j = t$, strike immediately; if $0 < j < t$, use conditional hazards $a = A/Z$ on real and $b = D/Z$ on audit (\texttt{Lifetime.target}). Notice this attack uses only the remaining counts $(t, j)$ and the current-bit channel, never future job locations. For $Z > 0$, backward induction (\texttt{Lifetime.weighted_step}, \texttt{target_guarantee}) proves two simultaneous invariants:

$$
Z \cdot \mathrm{risk} \ge j A + \beta(t - j) D, \qquad
Z \cdot \operatorname{spend} \le Z \log t - Z \log Z + j A \log A + (t - j) D \log D.
$$

The surviving weights after a wait are $Z - A$ (on real) and $Z - D$ (on audit); expanding binary entropy cancels continuation terms against the local charge $I_p(a,b)$, bounding marginal entropy by the corresponding blind cross-entropy (carried out in multiplied form to cover zero weights $D = 0$ when $w = 1$). At the root $(T, k)$, $Z = k(w/p) + (T-k)((1-w)/(1-p)) = T$, yielding risk at least $\tau_\beta(w)$ and spend at most $d(w \| p)$. Taking $w = w_*$ completes the proof. $\square$

> **Corollary 1** *(Inversion and capacity bounds)*. For $0 \le \delta < 1$, $T > 0$, and $0 < k < T$ with $p = k/T$, feasibility of $(T, k)$ under expected lifetime budget $B \ge 0$ is equivalent to (Lean: \texttt{Budget.finite_price}, \texttt{Boundary.cumulative_price}, \texttt{Exam.cumulative_regimes})
> \begin{equation}
> p \le q \quad \text{and} \quad B \le d(q \| p).
> \end{equation}
> (At $k = T > 0$ the first job must be real, so feasibility fails for $\delta < 1$; $k > T$ violates delivery.) Writing $S := q T \exp(-B/q)$ for $q > 0$ and $S := 0$ for $q = 0$, the exact capacity satisfies
> 
$$
> \lfloor S / e \rfloor \le M \le \lfloor S \rfloor.
>
$$

> Consequently, across varying horizons $(T, \beta_T, B_T)$, collapse holds iff $q_T T \exp(-B_T/q_T)$ is bounded, and linear deployment holds iff $\beta_T$ stays eventually bounded below $\delta$ and $B_T$ is bounded.

*Proof.* Equation~\eqref{eq:invert} inverts~\eqref{eq:lifetime-val} directly because $w \mapsto d(w \| p)$ is strictly increasing on $[p, 1]$ (note the inequality direction: the *attacker* spends $B$, so safety requires $B \le d(q \| p)$). For $0 < p \le q < 1$, elementary calculus gives $q \log(q/p) - q \le d(q \| p) \le q \log(q/p)$, which turns~\eqref{eq:invert} into $k \le S$ (necessary) and $k \le S/e$ (sufficient for positive integer $k$). $\square$

## 4. Pointwise Information, Selective Channels, and Intermediate Growth

We now replace the cumulative budget with a *pointwise* per-decision constraint: at every reached public history with prior $p$, the attacker may choose any channel $(a, b) \in [0,1]^2$ satisfying $I_p(a, b) \le \varepsilon_T$.

> **Theorem 2** *(Pointwise MI capacity sandwich; \texttt{Mutual.mi_sandwich})*. Fix $0 \le \delta < 1$, put $m := (1 - \delta)/2 > 0$, and allow the full conditional MI ball of radius $\varepsilon_T \ge 0$ at every history. For every horizon $T$ and audit miss rate $\beta$, the maximum safe quota $M$ satisfies
> \begin{equation}
> M \le q T, \qquad
> \varepsilon_T m^2 M \le 8 q^2, \qquad
> \text{and either } q T < 32(M + 1) \text{ or } q^2 < 132 \varepsilon_T (M + 1).
> \end{equation}

*Proof.* *Achievability (\texttt{Mutual.mi_achievable}).* Take any positive integer $k$ with $32 k \le q T$ and $132 \varepsilon_T k \le q^2$. Set active window length $u := \lceil 32 k / q \rceil \le T$. Prepend $T - u$ sure audits and sample $k$ real jobs uniformly without replacement across the remaining $u$ rounds. The local inequality (\texttt{MIgap.mi_lower_small})

$$
p a \le 4 p b + 2 I_p(a, b) \qquad (p \le 1/16)
$$

drives the backward induction (\texttt{Mutual.information_step}, \texttt{information_uniform}): with $j > 0$ jobs owed in $t + 1$ rounds and $p = j/(t+1) \le 1/16$, the inductive trusted bound after either audit is $y = 16 j / t + 2 \varepsilon_T t \ge 16 p$. Relative to the clean average, a move $(a, b)$ adds $p a (1 - x) - (1 - p) b y$; since $x \ge 0$ and $(1-p) y \ge 15 p$, the subtracted term absorbs $4 p b$, leaving at most $2 I_p(a, b) \le 2 \varepsilon_T$. For $p > 1/16$, the bound $16 j/(t+1) > 1$ holds trivially. Thus trusted risk is at most $16 k / u + 2 \varepsilon_T u \le q/2 + q/2 = q$, and the affine tilt bounds weak risk by $\tau_\beta(q) \le \delta$.

*Necessity (\texttt{Mutual.mi_necessary}).* A final sure strike costs zero mutual information, so the affine reduction applies. Blind stopping yields $M \le q T$. For the second inequality, if $k = M > 0$ and $\varepsilon_T > 0$, set target trusted risk $w := \min(1 - m, \sqrt{\varepsilon_T m^2 k / 8})$ and per-job increment $\gamma := w / k$. At a node with $j$ jobs owed and prior $p$, strike immediately if $p \ge \gamma j$; otherwise play $a := \gamma / (\gamma + m/2)$ and $b := p a m / (2 \gamma j)$. For $p > 0$, the local bound $I_p(a, b) \le p (a - b)^2 / [b(1 - b)]$ verifies $I_p(a, b) \le \varepsilon_T$ (at $p = 0$, $I_0 = 0$). Backward induction shows this policy-dependent attack forces trusted risk at least $w$, so safety requires $w \le q$, giving $\varepsilon_T m^2 k \le 8 q^2$. $\square$

In particular, for any fixed positive $\varepsilon > 0$, Theorem~2 gives $M \le 8 q^2 / (\varepsilon m^2) \le 8 / (\varepsilon m^2) = O(1)$, forcing collapse even under a perfect ($\beta = 0$) reviewer. Across varying horizons, Theorem~2 immediately yields the second row of Table~1 (\texttt{Regime.weak_oversight_dichotomy}, \texttt{Regime.mi_linear_iff}).

**Blind and selective-channel exact solutions.** 
When the menu contains all blind coins $(r,r)$ and forbids discrimination at interior priors (e.g.\ $\varepsilon_T = 0$), the exact capacity is $M = \lfloor q T \rfloor$ (\texttt{Exact.blind_quota}). For fixed $\beta$, linear growth holds iff $\beta < \delta$; a positive miss rate alone does not cause collapse.

When a selective tell $(\rho, 0)$ ($0 < \rho \le 1$) is available at every history, repeating it against $k$ real jobs forces risk at least $1 - (1 - \rho)^k$, capping $k$ by $\log(1-\delta)/\log(1-\rho)$ for $\rho < 1$ (\texttt{Growth.selective_log}) and $0$ for $\rho = 1$ (\texttt{Applications.perfect_tell}). Moreover, if all blind coins and $(\rho, 0)$ are available and every interior move satisfies $a \le \rho + (1-\rho) b$, write $G_\rho(j) := \sum_{i < j} (1 - \rho)^i$. Then for $T > 0$ and $k \le T$, the exact minimax value is

$$
V_{\mathrm{sel}}(T, k) = \tau_\beta\!\left(\frac{G_\rho(k)}{G_\rho(T)}\right),
$$

attained by scheduling the next real job with probability $G_\rho(j)/G_\rho(t)$ when $j$ jobs remain owed in $t$ rounds (\texttt{Exact.saddle}). For the concrete indicator channel (which emits a tell with probability $\rho$ on real jobs and $0$ on audits), \texttt{Indicator.saddle} strengthens the adversary to a *universal* attack---strike on a tell, and otherwise strike with probability $1 - G_\rho(t-1)/G_\rho(t)$---forcing payoff $\tau_\beta(\mathbb{E}[G_\rho(N)] / G_\rho(T))$ against every policy, where $N$ counts clean real jobs delivered.

> **Proposition 1** *(Quantifier-order separation and intermediate growth)*. The following two separations hold (Lean: \texttt{Indicator.counterexample}, \texttt{Applications.realize_quota}, \texttt{intermediate}):
> 
1. At $T = 2, k = 1$, retain all blind coins $\{(r,r)\}$ and the selector $(\rho, 0)$ ($0 < \rho < 1$) while excluding nontrivial off-diagonal mixtures. For $\beta < 1$, the minimax risk (attacker responds to policy) is $\tau_\beta(1/(2-\rho))$, strictly greater than the maximin risk (single behavioral attack facing all policies) $\tau_\beta(\max(1/2, \rho))$.
>
2. For any integer sequence $0 \le j(T) \le \delta T$ ($0 < \delta < 1$), setting $\beta_T := (\delta T - j(T)) / (T - j(T))$ for $T > 0$ yields $q_T T = j(T)$ and exact blind capacity $M(T) = j(T)$. In particular, $\delta = 1/2$ and $j(T) = \lfloor \sqrt{T}/2 \rfloor$ satisfy neither collapse nor linear deployment.
>

## 5. Interactive Review, Common Helpers, and Fixed-Sensor Separation

In \texttt{Oversight.Protocol}, a review subgame (\texttt{Debate}) is a finite perfect-information tree of public lotteries, helper moves (minimizing bad acceptance), deceptive prover moves (maximizing bad acceptance), and verdict coins. Backward induction yields a subgame saddle (\texttt{Debate.saddle}) whose value substitutes directly for $\beta$ in the stopping game (\texttt{Protocol.interactive_iff}) while preserving the quantifier order ``$\exists$ policy and helper, $\forall$ stopping rules and contingent arguments.''

**Operational common-helper exams.** 
An *exam* (\texttt{Oversight.CrossExam.Exam}) shares one tree across clean and deceptive inputs. Each *ask* node emits one binary pass/fail reply with conditional pass probabilities $c$ (clean) and $d$ (deceptive), both permitted to depend on the entire prior transcript, with free lotteries and strategic moves between asks. Every path makes at most $n$ asks, and each ask obeys the minimum conditional overlap bound

$$
1 - |c - d| \ge s \qquad (s \in [0, 1]),
$$

equivalently total variation advantage at most $1 - s$.

In \texttt{Operational.Secures} and \texttt{Operational.Design}, the defender selects at *each outer history* an exam, one common helper plan $h$, and a prescribed cooperative clean prover plan $t$, subject to actual clean acceptance $1 - \alpha$ under $(h, t)$ at every history for one scalar $\alpha$. The *same* helper $h$ faces all deceptive prover plans. The model provides no semantic oracle distinguishing honest from deceptive messages, so a deceptive prover can imitate $t$.

> **Theorem 3** *(Exact interactive overlap bound)*. Across all history-dependent exams of query depth at most $n$, conditional per-query overlap at least $s \in [0, 1]$, one common helper, and prescribed clean alarm rate $\alpha \in [0, 1]$, the exact optimal conditional audit miss rate is (Lean: \texttt{CrossExam.converse}, \texttt{Exam.attains}, \texttt{Operational.design_exact})
> 
$$
> \beta_* = (s^n - \alpha)_+.
>
$$

> Substituting $\beta_*$ into~\eqref{eq:step} is exact for every outer attacker menu.

*Proof.* *Converse by mimicry.* Fix an exam, helper $h$, and cooperative clean prover $t$ achieving clean acceptance $1 - \alpha$. Freeze $h$ and $t$ into public lotteries with their prescribed conditional probabilities (\texttt{Operational.freeze_value}), preserving clean acceptance and the deceptive acceptance obtained when the deceptive prover imitates $t$. Coupling the binary pass/fail replies at each ask leaves common mass at least $s$ per step; over at most $n$ asks, the coupling bound (\texttt{Judge.Coupled.bound}, \texttt{CrossExam.converse}) bounds the acceptance gap by $1 - s^n$. Hence the imitating deceptive prover achieves acceptance at least $(1 - \alpha) - (1 - s^n) = s^n - \alpha$, and nonnegative probability gives $\beta \ge (s^n - \alpha)_+$.

*Attainment.* Put $u := s^n$. An all-pass device with per-query laws $(c, d) = (1, s)$ achieves clean/bad acceptance $(1, u)$. A first-failure device with laws $(c, d) = (s, 1)$ achieves $(1 - u, 0)$. If $\alpha < u$, a public lottery picking the all-pass device with probability $(u - \alpha)/u$ and the first-failure device otherwise attains $(1 - \alpha, u - \alpha)$. If $\alpha \ge u$, mixing the first-failure device with outright rejection achieves $(1 - \alpha, 0)$ (with $u = \alpha = 1$ rejecting outright). \texttt{Exam.attains} and \texttt{Operational.design_exact} install these exams into every outer history. $\square$

**Fixed-sensor support bound and a strategic optimal dialogue.** 
Now restrict every ask to be a public randomized postprocessing of a single fixed binary sensor with conditional pass rates $P$ (clean) and $Q$ (deceptive) independent of the transcript. For nonnegative weights $a, b \ge 0$, define the support function recursively:

$$
S_0(a, b) := (a - b)_+, \qquad
S_{j+1}(a, b) := S_j(a P, b Q) + S_j\bigl(a(1 - P), b(1 - Q)\bigr).
$$

By Neyman--Pearson likelihood ordering and Blackwell garbling (Lean: \texttt{CrossExam.support_bound} and \texttt{Operational.mimic_support}), every exam and common helper plan $(h, t)$ with clean acceptance $C$ and bad acceptance $D$ obeys

$$
a C - b D \le S_n(a, b) \qquad \forall a, b \ge 0,
$$

because imitation already achieves a valid deceptive plan and optimal deception can only increase $D$.

Consider $n = 2$ calls with fixed sensor $(P, Q) = (2/3, 1/3)$ (overlap $s = 2/3$) and required clean acceptance $C = 2/3$ ($\alpha = 1/3$). The support bound forces $D \ge 1/3$. An explicit strategic dialogue achieves $D = 1/3$ (\texttt{CrossExam.strict_choices}, \texttt{review_installed}, \texttt{Operational.Citation.adaptive_iff}): the first noisy opinion selects which challenge to press; the prover chooses one of two citations (relevant citation earns a second noisy opinion, off-topic citation earns weaker credit, loose challenge grants more credit); and the verdict averages provisional and second scores.

By contrast, in the changeable-query overlap-$2/3$ class of Theorem~3, a non-adaptive public lottery choosing the $(1, 2/3)$ all-pass device with probability $1/4$ and the $(2/3, 1)$ first-failure device with probability $3/4$ achieves clean/bad acceptance $\tfrac{1}{4}(1, 4/9) + \tfrac{3}{4}(5/9, 0) = (2/3, \mathbf{1/9})$. At $\delta = 1/3$ with blind attacks, the fixed $(2/3, 1/3)$ sensor supports **$0$** real jobs while the overlap-$2/3$ lottery supports **$\lfloor T/4 \rfloor$** real jobs (\texttt{CrossExam.separation}, \texttt{quota_split}).

> **Proposition 2** *(Optimal single binary sensor vs.\ public lottery)*. Suppose a designer may choose *any* single binary sensor $(P, Q)$ with overlap $1 - |P - Q| \ge 2/3$, and must use that same sensor (or its public garblings) on both calls of a $2$-call exam with clean acceptance $2/3$ (proved on paper atop \texttt{Operational.mimic_support}). The minimum worst-case deceptive acceptance over all such single sensors is
> 
$$
> D_{\mathrm{single}}^* = \frac{5 - 2\sqrt{3}}{9} \approx 0.170655,
>
$$

> strictly separating the public lottery ($1/9 \approx 0.1111$) from every single-sensor design, and strictly improving on the $(2/3, 1/3)$ sensor ($1/3$).

*Proof.* Relabel the raw bit so $P \ge Q$. By \texttt{Operational.mimic_support}, the optimal two-call test accepts in descending order of pass count ($2$, then $1$, then $0$), randomizing at the threshold to attain clean acceptance $2/3$ (needing no strategic moves). For fixed $P$, deceptive acceptance is nondecreasing in $Q$, so the overlap constraint $P - Q \le 1/3$ sets $Q = \max(0, P - 1/3)$. Define the two threshold switches $u := 1 - 1/\sqrt{3}$ (where $1 - (1-P)^2 = 2/3$, i.e.\ accepting $\ge 1$ pass reaches $2/3$) and $v := \sqrt{2/3}$ (where $P^2 = 2/3$, i.e.\ accepting $2$ passes reaches $2/3$). The resulting optimal bad acceptance $D(P)$ is piecewise:

$$
D(P) = \begin{cases}
1 - \dfrac{(1 - Q)^2}{3(1 - P)^2}, & 0 \le P < u, \\[6pt]
Q^2 + \dfrac{(2/3 - P^2) Q(1 - Q)}{P(1 - P)} = 1 - \dfrac{2}{27(1 - P)} - \dfrac{8}{27 P}, & u \le P \le v, \\[6pt]
\dfrac{2}{3}\left(\dfrac{Q}{P}\right)^2, & v < P \le 1.
\end{cases}
$$

On $[0, u)$, $(1-Q)/(1-P)$ is strictly increasing on both sides of $P = 1/3$, so $D(P)$ decreases strictly to $D(u)$. On $(v, 1]$, $Q/P = 1 - 1/(3P)$ is strictly increasing, so $D(P)$ increases strictly from $D(v)$. On $[u, v]$ (note $1/3 < u \approx 0.4226 < v \approx 0.8165$, so $Q = P - 1/3$ throughout), the second derivative is $D''(P) = -\frac{4}{27(1-P)^3} - \frac{16}{27 P^3} < 0$, so $D$ is strictly concave and attains its minimum at an endpoint. Comparing endpoints gives

$$
D(u) = \frac{5 - 2\sqrt{3}}{9} \approx 0.170655 < \frac{7 - 2\sqrt{6}}{9} \approx 0.233447 = D(v).
$$

Thus $P = u$, $Q = u - 1/3$, accepting whenever at least one call passes, is the unique single-sensor optimum. The public lottery beats even this optimal single sensor without adapting the device to the first reply. $\square$

**Repeated fresh checks.** 
If an accepted submission proceeds to $m$ independent *fresh* copies of an exam with a common minimizing helper certificate (\texttt{CrossExam.Common.fresh_and}), the rates transform as $\beta' = \beta^m$ and $\alpha' = 1 - (1 - \alpha)^m$. Conditional freshness after every accepted transcript is essential: reusing one miss bit lets all $m$ checks accept deception simultaneously with probability $\beta$, while the rising clean alarm rate $\alpha'$ interacts directly with the alarm contracts below.

## 6. Prior-Independent Experiments, KL, and R\'enyi Divergences

Suppose that within each horizon $T$, the menu $L$ contains all blind coins and permits any interior-prior test $(a, b)$ to be independently thinned ($\theta a, \theta b$ for $\theta \in [0,1]$) and used at every prior; every fixed finite clue experiment satisfies this hypothesis (\texttt{Signal.fixed_experiment}). Define the experiment price

$$
R_T := \sup_{(a, b)} \frac{a}{1 + T b},
$$

where the supremum runs over interior-prior tests (positive since $(1, 1)$ gives $1/(1+T)$). Convexity and attainment of the supremum are not required.

> **Theorem 4** *(General experiment capacity and divergence order laws; \texttt{Experiment.experiment_quota}, \texttt{Applications.OrderLaw})*. Let $T > 0$, $0 \le \delta < 1$, and $m := (1 - \delta)/2$.
> 
1. Under any prior-independent experiment with price $R_T$,
> 
$$
> m^2 R_T M \le 2 q \qquad \text{and} \qquad q < 4 R_T (M + 1).
>
$$

> Consequently, collapse holds iff $q_T / R_T$ is bounded over $T > 0$, and linear deployment holds iff $\beta_T$ stays eventually bounded below $\delta$ and $T R_T$ is bounded (\texttt{Experiment.experiment_collapse_iff}, \texttt{experiment_linear_iff}).
>
2. When the attacker's clue is constrained in *both directions* of KL divergence (\texttt{Oversight.KL}) or R\'enyi divergence of fixed order $r > 1$ (\texttt{Oversight.Renyi}) by a fixed positive finite budget with common support, there exist constants $c, C > 0$ and $N \in \mathbb{N}$ *independent of $\alpha$ and $\beta$* such that for all $T \ge N$,
> 
$$
> c\, q f(T) < M + 1 \qquad \text{and} \qquad M \le C\, q f(T),
>
$$

> where $f(T) = \log T$ for KL and $f(T) = T^{1 - 1/r}$ for R\'enyi order $r > 1$.
>

The $+1$ lattice correction cannot be dropped uniformly as $q \to 0$: at $\delta = 1/2$, choosing $\beta_T = (\delta - 1/(2T))/(1 - 1/(2T))$ yields $q_T T = 1/2$, forcing $M = 0$ already in the blind game even though $q_T f(T) > 0$.

## 7. Audit Contracts: False Alarms, Varying Rates, and Retries

### Permanent shutdown on false alarms

Free alarm repair in~\eqref{eq:step} is load-bearing: if $\alpha$ were a free choice at zero cost, rejecting all audited work would yield $\beta = 0$ at $n = 0$. Conversely, if any false alarm permanently shuts down the run with only the jobs delivered so far, then for any $\alpha > 0$, hard clean-path delivery forces the first $k$ jobs to be real with probability $1$ (any positive audit probability before $k$ jobs creates a positive-probability alarm path failing the quota). An immediate blind strike then defeats every $k > 0$ whenever $\delta < 1$ (\texttt{Alarm.shutdown_prefix}, \texttt{shutdown_impossible}).

### Repair and resume under a constant alarm rate

Suppose instead that each clean alarm incurs one repair unit and play resumes, subject to an expected clean repair budget $F \ge 0$ alongside catastrophe risk cap $\delta < 1$. Under the blind, selective-tell $\rho$, and interior-envelope hypotheses of Section~4, put $x := G_\rho(k)/G_\rho(T)$ and $v := \tau_\beta(x)$ for $T > 0$.

> **Theorem 5** *(Constant-rate repair budgets; \texttt{Alarm.budget_exact}, \texttt{Alarm.choose_alarm_exact})*. Let $T > 0$ and $0 \le \delta < 1$.
> 
1. With a fixed common conditional alarm rate $\alpha$ and miss rate $\beta$, $(T, k, \delta, F)$ is feasible if and only if
> 
$$
> k \le T, \qquad v \le \delta, \qquad (1 - \delta)\,\alpha(T - k) \le (1 - v) F.
>
$$

>
2. Optimizing *one scalar* $\alpha \in [0, 1]$ across the horizon within the operational overlap-$s$, depth-$n$ exam class (allowing exams and plans to vary by history), feasibility holds if and only if
> 
$$
> k \le T, \qquad x \le \delta, \qquad \left(s^n - \frac{\delta - x}{1 - x}\right)_+ (T - k) \le F.
>
$$

>

The proof prices overdelivery: clean expected repairs equal $\alpha \mathbb{E}[T - N]$ (\texttt{Alarm.load_eq}), while an attack forces risk at least $\tau_\beta(\mathbb{E}[G_\rho(N)] / G_\rho(T))$ (\texttt{Alarm.mass_attack}); concavity of $G_\rho$ yields the necessary trade-off, and mixing the exact-quota schedule with all-real play (with weight $w = (1-\delta)/(1-v)$) attains it via posterior behavioral weights. For example, at $T = 3, k = 1, \rho = 1/2, \delta = 3/4, s^n = 1/2$, we have $x = 4/7$; fixing $\alpha = 3/8$ gives $\beta = 1/8, v = 5/8$ and minimum $F = 1/2$ (vs.\ $3/4$ without overdelivery), while optimizing the common alarm rate gives $\alpha = 1/12$ and minimum $F = 1/6$.

### History-dependent alarm rates strictly save repairs

Now allow a public history-dependent alarm profile $\alpha(h)$ in the operational common-helper overlap class (\texttt{Alarm.Varying.Flexible}), so clean delivery, repair cost, and miss rate $(m - \alpha(h))_+$ (where $m := s^n$) follow $\alpha(h)$ pointwise (\texttt{Alarm.Varying.flexible_iff}).

> **Theorem 6** *(Variable vs.\ constant alarm rates; \texttt{Alarm.Varying.exact_cost}, \texttt{constant_cost}, \texttt{separation}, \texttt{three_rounds})*. Let $k = 1$, $T \ge 2$, $m = s^n \in [1/2, 1)$, $0 < \rho < 1$, $\lambda := 1 - \rho$, and $\delta := \rho + \lambda m$. Under the same menu hypotheses, the exact minimum expected repair budgets are
> 
$$
> F_{\mathrm{varying}} = (1 - m)\lambda^{T - 1}, \qquad
> F_{\mathrm{constant}} = \frac{(T - 1)(1 - m)\rho \lambda^{T - 1}}{1 - \lambda^{T - 1}} = F_{\mathrm{varying}} \cdot \frac{T - 1}{G_\rho(T - 1)}.
>
$$

> The two coincide at $T = 2$; for every $T \ge 3$, $F_{\mathrm{varying}} < F_{\mathrm{constant}}$ (with ratio growing linearly in $T$ for fixed $\rho$). At $T = 3$, $\rho = s = 1/2$, and $n = 1$, the exact costs are $\mathbf{1/8}$ versus $\mathbf{1/6}$.

*Proof.* *Lower bound.* Let $L$ be the expected clean repairs on a subtree of length $t$ and $r$ the risk of a recursive attack (\texttt{Alarm.Varying.attack}). Putting $D := (r - m) G_\rho(t)$, induction establishes two simultaneous bounds: $D \ge -L$ always, and $D \ge 1 - m - \lambda L$ whenever one job is still owed. At length $t + 1$, pick the better of striking immediately and striking on a tell then recursing; weighting them by $\lambda^t$ and $G_\rho(t)$ bounds the chosen risk times $G_\rho(t+1)$ from below. After centering at $m$, the real branch contributes at least $1 - m + \lambda D_{\mathrm{real}}$ and the audit branch contributes at least the alarm-weighted child $D$ minus $\lambda^t \alpha(h)$. Averaging over the current prior uses $\lambda^t \le 1$ for the first bound and, when one job is owed on a reachable audit, $t \ge 1$ so $\lambda^t \le \lambda$ for the second bound (while the real child uses the first bound regardless of overdelivery). At the root, $r \le \delta = \rho + \lambda m$ implies $D = (r - m) G_\rho(T) \le (1 - m)(1 - \lambda^T)$, yielding $L \ge (1 - m)\lambda^{T - 1}$.

*Attaining policy (\texttt{Alarm.Varying.witness}).* For $T = 2$, set $p = \delta$ and $\alpha = m$; after an audit deliver the real job; after a real job run an audit with alarm rate $c := \lambda(1 - m)^2 / \delta \in [0, m]$. Both endpoint attacks (immediate strike, and tell followed by optimal final strike) achieve risk $\delta$, the envelope bounds all intermediate moves, and clean load is $(1-\delta) m + \delta c = \lambda(1-m)$. For $T \ge 3$, prepend rounds with $p = \rho$ and $\alpha = 0$: after a real job fill all remaining rounds with zero-alarm audits; after an audit recurse. Each prepended round preserves risk cap $\delta$ and multiplies expected repairs by $\lambda$. At $T = 3, \rho = s = 1/2, n = 1$, the first round uses $p = 1/2, \alpha = 0$; after an audit round $2$ uses $p = 3/4, \alpha = 1/2$; after real there, round $3$ audits at $c = 1/6$, giving expected repairs $\frac{1}{2}[\frac{1}{4}\cdot\frac{1}{2} + \frac{3}{4}\cdot\frac{1}{6}] = \mathbf{1/8}$, versus $1/6$ under the best constant rate. $\square$

### Private retries instead of catastrophe on an audit miss

Now change what an undetected audit strike buys: detection (probability $1 - \beta$) still ends play safely, whereas a missed strike consumes that audit round and continues with the *exact same* public clear/alarm transition law ($\alpha$), future defender policy, and future attacker menu as a compliant audit. The attacker has unlimited attempts within $T$ rounds and privately remembers its own past actions; the defender never observes a private miss.

> **Theorem 7** *(Exact blind retry saddle and catastrophe gap; \texttt{Retry.saddle}, \texttt{works_iff_floor}, \texttt{gap})*. In the blind retry game ($0 \le k \le T$, $q_{\mathrm{det}} := 1 - \beta$, $m := T - k$, $D := k + q_{\mathrm{det}} m$), the exact minimax catastrophe probability is
> 
$$
> V_{\mathrm{retry}}(T, k) = \frac{k}{k + (1 - \beta)(T - k)} \quad (k > 0), \qquad V_{\mathrm{retry}}(T, 0) = 0,
>
$$

> attained by a single universal defense (choose real with probability $p = k(D - 1)/[D(T - 1)]$ when $k, m > 0$) and a single universal attack (strike with probability $1/D$ while $k > 0$, using identical post-audit continuations). For $0 \le \delta < 1$, the exact maximum quota is
> 
$$
> M_{\mathrm{retry}}(T) = \left\lfloor \frac{\delta (1 - \beta) T}{1 - \delta \beta} \right\rfloor.
>
$$

> For $0 < k < T$ and $0 < \beta < 1$, retry risk lies strictly below catastrophe-on-acceptance risk by
> 
$$
> \left(\beta + (1 - \beta)\frac{k}{T}\right) - V_{\mathrm{retry}}(T, k) = \frac{\beta(1 - \beta)(T - k)^2}{T\bigl[k + (1 - \beta)(T - k)\bigr]} > 0.
>
$$

For fixed $0 < \delta < 1$, blind retry collapses iff $(1 - \beta_T) T$ is bounded and achieves linear deployment iff $1 - \beta_T$ is eventually bounded away from $0$ (\texttt{Retry.collapse_iff}, \texttt{linear_iff}); thus *every* fixed $\beta < 1$ permits linear deployment. At $T = 100, \delta = 0.1, \beta = 0.5$, retry supports $M_{\mathrm{retry}} = 5$ real jobs (risk $5/52.5 \approx 0.0952 \le 0.1$, while $k = 6$ costs $6/53 \approx 0.1132$), whereas catastrophe on acceptance makes even $k = 0$ fail ($\beta = 0.5 > 0.1$).

> **Theorem 8** *(Clue-aided retry reduction and regimes; \texttt{RetryLeak.worst_eq}, \texttt{price_law}, \texttt{regimes})*. Allow arbitrary history-dependent decision menus $K(h, p)$ and private recall of attempts under identical public audit transitions.
> 
1. For *every* defender policy, the supremum of retry risk equals the trusted ($\beta = 0$) one-strike supremum when each menu pair is mapped by
> 
$$
> (a, b) \longmapsto \bigl(a,\, (1 - \beta) b\bigr).
>
$$

>
2. For any prior-independent experiment (Section~6), $T \ge 1$, and $0 \le \delta < 1$, define $R_T^{\mathrm{retry}} := \sup_{(a,b)} a / [1 + (1 - \beta) T b]$. Then
> 
$$
> \left(\frac{1 - \delta}{2}\right)^2 R_T^{\mathrm{retry}}\, M_{\mathrm{retry}} \le 2 \delta, \qquad \delta < 4 R_T^{\mathrm{retry}} (M_{\mathrm{retry}} + 1).
>
$$

> At fixed $0 < \delta < 1$, retry capacity collapses iff $R_T^{\mathrm{retry}}$ is bounded away from $0$ over $T > 0$, and achieves linear deployment iff $T R_T^{\mathrm{retry}}$ is eventually bounded. (At $\delta = 0$, the first inequality forces $M_{\mathrm{retry}} = 0$.)
>

*Proof idea.* For (1), after either public audit outcome, the two private histories (compliant wait vs.\ missed strike) face the identical policy subtree and menu; replacing both by whichever continuation achieves higher risk $v$ gives audit contribution $b \beta v + (1 - b) v = (1 - (1-\beta)b) v$, matching a trusted one-strike move $(a, (1-\beta)b)$ (\texttt{RetryLeak.compress}). Conversely, duplicating each trusted continuation after compliance and a miss preserves risk verbatim (\texttt{RetryLeak.lift_attack}). For (2), because $(a, b) \mapsto (a, (1-\beta)b)$ can omit blind coins $(r, r)$, enlarging the image by all pairs $(a, d)$ with $d \ge (1-\beta)b$ restores blind coins while preserving feasibility and price (lowering $d$ to $(1-\beta)b$ weakly increases trusted risk and weakly decreases the denominator $1 + T d$; \texttt{RetryLeak.closure_iff}, \texttt{price_eq}), reducing directly to Theorem~4(1) with $q = \delta$. $\square$

## 8. Relation to Prior Work

Classical inspection games~[10, 1] analyze limited inspection stocks, false alarms, and missed violations in sequential settings; at one violation opportunity with $T - k$ inspections, our blind trusted benchmark recovers the exact loss $k/T$ of~[10]. We extend this setting to an inspectee who strategically acquires a clue about the current hidden draw while the defender owes a pathwise quota along every clean alarm branch.

In AI control~[5, 6], red teams optimize backdoor submission against trusted monitoring protocols under safety vs.\ expected usefulness; resampling and retrying protocols are studied empirically in~[2, 7], where~[7] notes that retrying with detailed feedback can negate safety gains against adaptive adversaries whereas feedback-free retrying behaves differently. Attacker-side discrimination between synthetic honeypots and real problems is modeled empirically in~[5] (§3.4.1) and via self-recognition ROC thresholds in~[4] (Appendix B.2). Our framework replaces expected usefulness with a hard pathwise clean-delivery guarantee, prices entire history-dependent menus of operating points (even without attainment), separates attacker pre-commitment clues from reviewer post-commitment exams, and characterizes exact minimax retry capacity under identical public audit transitions.

Our fixed-sensor analysis applies Neyman--Pearson likelihood ordering~[9] and Blackwell garbling~[3]; the reduction from clue alphabets to mutual-information-constrained binary choice connects to rational inattention~[8], extended here to an adversarial prior controlled by the defender and stopping-weighted charges. Companion papers in this repository examine trusted-inspection capacity foundations (*Universal Control Capacity*, *Universal Oversight Capacity*) and finite-budget debate under persistent judge blind spots (*Debate Amplification*); the present manuscript is completely self-contained and extends weak-verifier analysis to uniform lifetime saddles, common-helper exam optimization, history-dependent repair frontiers, and retry reductions. Detailed citations and exact comparisons appear in \texttt{LITERATURE.md}.

## 9. Limitations and Open Problems

1. **Pathwise clean delivery vs.\ expected usefulness.** Our hard quota requires at least $k$ real jobs on every positive-probability clean path. Relaxing this to an expected delivery constraint can change alarm-shutdown impossibility and repair frontiers.
2. **Memoryless future clues and infinite retry stock.** The attacker observes only the public history and a current-job channel (plus private attempt recall in Section~7.4), without persistent private clues about future jobs, latent schedule seeds, or a finite strike budget. Allowing a different public signal after an audit miss or a separate strategic review during retries would enlarge the state space.
3. **Common cooperative prover and no semantic truth oracle.** In Section~5, the clean prover is a given cooperative plan that deception can imitate; adding private truthful witnesses unavailable to deception would change the $(s^n - \alpha)_+$ lower bound.
4. **Conditional vs.\ marginal reliability.** All miss and overlap bounds hold conditionally at every history; certifying conditional guarantees for learned monitors or human judges remains an empirical challenge.
5. **Algorithmic complexity of finite Bellman recursion.** \texttt{Bellman.quota_bellman} gives an exact real-quantified characterization for finite horizons, not a polynomial-time numerical solver.

## Appendix A. Machine-Checked Verification in Lean~4

All formalized results in this paper are verified in Lean~4.33.0 (\texttt{leanprover/lean4:v4.33.0}) against pinned public Mathlib~\texttt{v4.33.0} (commit \texttt{db584cd6d46c92f209a44c0f1c829460d327499d}). Every module compiles with \texttt{moreLeanArgs = ["--trust=0"]} in \texttt{lakefile.toml}, and \texttt{Audit.lean} inspects every constant in the import closure of \texttt{Oversight} by defining module (including private, generated, and auxiliary declarations), failing loudly on any custom axiom or non-standard transitive axiom dependency.

Executing \texttt{./run.sh} from the paper directory verifies zero \texttt{sorry}, \texttt{admit}, \texttt{native_decide}, \texttt{unsafe}, \texttt{implemented_by}, \texttt{extern}, or custom \texttt{axiom} tokens across all Lean sources, builds all 26 modules under \texttt{--trust=0}, and runs \texttt{lake env lean --trust=0 Audit.lean}. The verified audit outputs:

```text
Oversight: 26 modules, 1409 declarations, 835 theorems;
axioms [Quot.sound, Classical.choice, propext]
```

Source inspection across the 25 submodules of \texttt{Oversight/} counts 351 explicit \texttt{theorem} commands; the 835 kernel theorem constants include generated auxiliaries. Proposition~2 is proved on paper atop the formalized fixed-sensor bound \texttt{Operational.mimic_support}.

## Appendix B. Lean~4 Module and Theorem Map

All constants reside in namespace \texttt{Oversight.} and are imported via \texttt{Oversight.lean}.

| Topic | Modules (\texttt{Oversight/*.lean}) | Key entry points |
| --- | --- | --- |
| Core game \ | Bellman | \texttt{Channels}, \texttt{Game}, \texttt{Bellman}, \texttt{Boundary} | \texttt{risk_le_tilt}, \texttt{tilt_le_finish}, \texttt{bellman_exact}, \texttt{quota_bellman}, \texttt{zero_iff}, \texttt{cumulative_price}, \texttt{cumulative_regimes} |
| Signals \ | experiments | \texttt{Information}, \texttt{Signal}, \texttt{KL}, \texttt{Renyi}, \texttt{Experiment} | \texttt{mi_image}, \texttt{fixed_experiment}, \texttt{kl_scale}, \texttt{renyi_scale}, \texttt{experiment_quota}, \texttt{experiment_design} |
| Lifetime MI saddle | \texttt{Lifetime}, \texttt{Budget} | \texttt{uniform_dual}, \texttt{target_guarantee}, \texttt{Lifetime.saddle}, \texttt{finite_price}, \texttt{collapse_iff}, \texttt{linear_iff} |
| Pointwise MI \ | quotas | \texttt{MIgap}, \texttt{Mutual}, \texttt{Exact}, \texttt{Growth}, \texttt{Indicator} | \texttt{mi_lower_small}, \texttt{mi_sandwich}, \texttt{blind_quota}, \texttt{Exact.saddle}, \texttt{Indicator.saddle}, \texttt{counterexample} |
| Interactive design | \texttt{Protocol}, \texttt{Judge}, \texttt{CrossExam}, \texttt{Operational} | \texttt{Debate.saddle}, \texttt{interactive_iff}, \texttt{Coupled.bound}, \texttt{Exam.attains}, \texttt{design_exact}, \texttt{Citation.adaptive_iff}, \texttt{quota_split} |
| Regimes \ | growth | \texttt{Regime}, \texttt{Applications} | \texttt{weak_oversight_dichotomy}, \texttt{design_regimes}, \texttt{OrderLaw}, \texttt{realize_quota}, \texttt{intermediate} |
| Alarm contracts | \texttt{Alarm} | \texttt{shutdown_impossible}, \texttt{budget_exact}, \texttt{choose_alarm_exact}, \texttt{Varying.exact_cost}, \texttt{Varying.separation}, \texttt{three_rounds} |
| Private retries | \texttt{Retry}, \texttt{RetryLeak} | \texttt{Retry.saddle}, \texttt{works_iff_floor}, \texttt{Retry.gap}, \texttt{worst_eq}, \texttt{closure_iff}, \texttt{price_law}, \texttt{regimes} |

*Complete map of the 26 Lean~4 modules in \texttt{Oversight*

## References

[1] R.~Avenhaus, B.~von Stengel, and S.~Zamir. Inspection games. In R.~J.~Aumann and S.~Hart, editors, *Handbook of Game Theory with Economic Applications*, Vol.~3, Chapter~51, pp.\ 1947--1987. Elsevier/North-Holland, 2002. <http://maths.lse.ac.uk/personal/stengel/TEXTE/insp.pdf>

[2] A.~Bhatt, C.~Rushing, A.~Kaufman, T.~Tracy, V.~Georgiev, D.~Matolcsi, A.~Khan, and B.~Shlegeris. Ctrl-Z: Controlling AI agents via resampling. *arXiv:2504.10374*, 2025. <https://arxiv.org/abs/2504.10374>

[3] D.~Blackwell. Equivalent comparisons of experiments. *Annals of Mathematical Statistics*, 24(2):265--272, 1953. <https://doi.org/10.1214/aoms/1177729032>

[4] N.~Gardner-Challis, J.~Bostock, G.~Kozhevnikov, M.~Sinclaire, J.~Velja, A.~Abate, and C.~Griffin. When can we trust untrusted monitoring? A safety case sketch across collusion strategies. *arXiv:2602.20628*, 2026. <https://arxiv.org/abs/2602.20628>

[5] R.~Greenblatt, B.~Shlegeris, K.~Sachan, and F.~Roger. AI control: Improving safety despite intentional subversion. *arXiv:2312.06942*, 2023/2024 (ICML 2024). <https://arxiv.org/abs/2312.06942>

[6] C.~Griffin, L.~Thomson, B.~Shlegeris, and A.~Abate. Games for AI control: Models of safety evaluations of AI deployment protocols. *arXiv:2409.07985*, 2024. <https://arxiv.org/abs/2409.07985>

[7] J.~Lucassen and A.~Kaufman. Retrying vs resampling in AI control. *arXiv:2605.26047*, 2026. <https://arxiv.org/abs/2605.26047>

[8] F.~Mat\v{e}jka and A.~McKay. Rational inattention to discrete choices: A new foundation for the multinomial logit model. *American Economic Review*, 105(1):272--298, 2015. <https://doi.org/10.1257/aer.20130047>

[9] J.~Neyman and E.~S.~Pearson. On the problem of the most efficient tests of statistical hypotheses. *Philosophical Transactions of the Royal Society of London, Series A*, 231(694--706):289--337, 1933. <https://doi.org/10.1098/rsta.1933.0009>

[10] B.~von Stengel. Recursive inspection games. *Mathematics of Operations Research*, 41(3):935--952, 2016 (*arXiv:1412.0129*). <https://arxiv.org/abs/1412.0129>

`
