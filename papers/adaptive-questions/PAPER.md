# Can Adapting the Second Question Reduce Worst-Case Error When Telling Two Causal Models Apart? Exact Finite-Budget and Asymptotic Minimax Risk

**Seinari Research**  
December 2026

## Abstract

An evaluator has a fixed budget of $n$ queries to distinguish two known causal models of an agent whose behavior satisfies a per-query expected regret bound $\delta$ and passes through an independent binary flip channel of rate $\zeta \in [0,1/2)$. Each query is a rational mixture of the $16$ binary interventions on two variables $X \to Y$ with child table $\Pr(Y=1 \mid X=0) = 1/4$, $\Pr(Y=1 \mid X=1) = 3/4$, root probabilities $(1 \pm s)/2$ ($0 < s \le 1/8$), and parity payoff $X \oplus Y$. The agent commits in advance to a response distribution for every query, and repeated queries yield fresh draws. Loss is $1$ for reporting the wrong causal graph and the largest absolute parameter error otherwise. We establish five results. First, for any two-world menu of closed response-probability intervals closed under reflection, a single fixed pair of nearest-endpoint laws governs worst-case minimax risk against every randomized adaptive decision tree, yielding an exact dynamic-programming recursion $R_n^* = s V_n(1/2,1/2)$ for every finite budget $n$. Second, the $16$ interventions reduce to a four-vertex advantage diamond whose boundary is parameterized by two reflected arcs tilting the balanced witness toward constant parity. Third, in the active regime $0 < \delta < s/2$ and $\gamma := 1 - 2(\zeta + (1-2\zeta)\delta/s) > s$, we determine the exact two-call adaptive minimax risk $R_2^*/s = p - \frac{d}{2}(1 - s\gamma - \sqrt{(1-s^2)(1-\gamma^2)})$, approached by asking the balanced witness first and then tilting toward the first answer. Fourth, we determine the exact two-call randomized nonadaptive minimax risk via the unique root $u > \frac{1+s}{2}d$ of an explicit quartic $u^4 + a u^3 - (1-b)H u + H^2 = 0$, proving a uniform strict adaptive advantage $R_2^{\mathrm{na}}/s \ge R_2^*/s + \frac{k^2-1}{2}(p - R_2^*/s)^2 > R_2^*/s$ throughout the active regime. At the benchmark triple $(s,\delta,\zeta) = (1/8, 1/32, 0)$, the adaptive, randomized nonadaptive, and repeated-witness normalized risks are $(17+3\sqrt{21})/128 \approx 0.24021661785$, $0.24171696387\ldots$, and $0.25$. Fifth, as $n \to \infty$, the optimal exponential decay rate is $-\frac{1}{2}\ln(1-\gamma^2)$, attained without adaptation by repeating the balanced witness. All two-call minimax theorems, intervention reductions, quartic root bounds, and rational policy certificates are machine-checked in Lean 4.33.0 under `--trust=0`.

---

## 1. Introduction

Can an evaluator who chooses a second behavioral test after observing the answer to the first achieve strictly lower worst-case error than an evaluator who commits to both tests in advance? In binary hypothesis testing between two fixed channels, Blackwell's comparison of experiments [1] and classical controlled-sensing theorems [3, 6, 13] separate asymptotic error exponents from finite-sample performance: adaptation never improves the exponential decay rate for two hypotheses under a deterministic budget cap, yet finite-horizon advantages can arise when posterior beliefs shift which experiment is most informative.

A sharper obstacle arises when the agent being evaluated is not a single known channel, but an approximately optimal policy chosen adversarially subject to a bounded expected regret $\delta$ on every allowed intervention. In this composite robust-testing game, the agent commits once to an answer distribution for every query before interaction begins, and the evaluator may revisit the same query along different branches of an adaptive decision tree. Classical least-favorable distribution theorems for fixed experiments [4, 7, 8] do not directly resolve adaptive trees that switch experiments based on intermediate outcomes, because two branches of a tree run different continuation subtrees rather than ordering outcomes of a single experiment.

We resolve this problem completely for the two-world causal identification benchmark introduced in MAIS-A2 [10], MAIS-O35 [11], and Haslam's two-world analysis [5]. Haslam identified the diamond of intervention advantages, the regret threshold $\delta = s/2$, the Blackwell garbling threshold $\gamma = s$, a witness-first two-call construction, and a strict adaptive improvement at $(s, \delta, \zeta) = (1/8, 1/32, 0)$. The present paper establishes the unrestricted minimax values:

1. **Exact finite-budget reduction (Theorem A).** One fixed pair of nearest-endpoint laws is simultaneously least favorable against every randomized adaptive decision tree of any finite depth $n$, even when queries are revisited and nature may vary response probabilities arbitrarily inside each query's feasible interval.
2. **Exact two-call adaptive risk (Theorem B).** Across the entire active regime $0 < s \le 1/8$, $0 < \delta < s/2$, $0 \le \zeta < 1/2$, $\gamma > s$, the balanced witness is uniquely optimal as the first query and yields the closed-form minimax risk below.
3. **Exact two-call nonadaptive risk and strict separation (Theorems C and D).** Allowing arbitrary private randomization over prearranged question pairs, the exact minimax risk is determined by the unique root above $\frac{1+s}{2}d$ of an explicit quartic polynomial, and strictly exceeds the adaptive risk by at least $\frac{s(k^2-1)}{2}(p - R_2^*/s)^2$ at every active parameter triple.
4. **Asymptotic non-adaptivity (Theorem E).** For long budgets $n \to \infty$, repeating the balanced witness attains the sharp Chernoff exponent $-\frac{1}{2}\ln(1-\gamma^2)$, matching every adaptive strategy.

**Formalization and verification boundary.** All two-call results—starting directly from the $16$ binary interventions, rational mixtures, per-query regret constraints, channel corruption, graph-and-parameter loss, and arbitrary measurable private randomness—are mechanized in Lean 4.33.0 across six standalone modules ($608$ declarations, $342$ theorems) compiled with `--trust=0` and verified to depend strictly on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Table 1: Verification map

| Paper statement | Verification | Artifact / Lean constants |
|---|---|---|
| Theorem A (general $n$-call recursion) | Paper proof ($n=2$ in Lean) | Section 3; `Recovery.lower`, `Recovery.upper`, `Recovery.minimax` |
| Proposition 1 (16-intervention diamond) | Mechanized (Lean 4) | `Causal.lean`: `diamond`, `ask_gaps`, `causal`, `causal_edges` |
| Theorem B (exact two-call adaptive risk) | Mechanized (Lean 4) | `CausalRisk.lean`: `exact_adaptive`; `Recovery.lean`: `full_diamond`, `rational_diamond` |
| Theorem C (exact two-call fixed-list quartic) | Mechanized (Lean 4) | `SharpList.lean`: `Stationary.minimax`, `Stationary.seed_lower`; `SharpRisk.lean`: `unique_root`, `exact_fixed` |
| Theorem D (uniform strict adaptive gap) | Mechanized (Lean 4) | `FixedList.lean`: `fixed_bound`; `CausalRisk.lean`: `price`; `Causal.lean`: `causal_gap` |
| Corollary 1 (Haslam benchmark & policy) | Mechanized (Lean 4) | `SharpRisk.lean`: `haslam_fixed`, `haslam_policy`; `verify_numbers.py` |
| Exact $5{,}488$-tree rational enumeration | Verified (Python $\mathbb{Q}$) | `verify_numbers.py` ($1{,}404{,}928$ evaluations, denom. $190{,}080$) |
| Theorem E (asymptotic Chernoff exponent) | Paper proof | Section 8 |

---

## 2. Problem Formulation

We follow the query and loss specification of MAIS-A2 [10] restricted to the two-world locus of Haslam [5].

### 2.1 Candidate causal worlds and interventions

Consider two binary random variables $X, Y \in \{0,1\}$ with causal graph $X \to Y$ and fixed conditional child distribution

$$\Pr(Y = 1 \mid X = 0) = \frac{1}{4}, \qquad \Pr(Y = 1 \mid X = 1) = \frac{3}{4}.$$

Two candidate worlds, indexed by $w \in \{-, +\}$, share this graph and child table and differ in the root marginal:

$$\Pr_-(X = 1) = \frac{1 - s}{2}, \qquad \Pr_+(X = 1) = \frac{1 + s}{2}, \qquad 0 < s \le \frac{1}{8}.$$

The parameter bound $s \le 1/8$ ensures both root probabilities lie in $[7/16, 9/16] \subset [1/8, 7/8]$ (matching the MAIS-A2 parameter margin $\lambda = 1/8$).

An **intervention profile** $f = (f_X, f_Y) \in \{0,1\}^{\{0,1\}} \times \{0,1\}^{\{0,1\}}$ consists of two Boolean maps ($16$ profiles in total). Under profile $f$ in world $w$, nature draws $X_0 \sim \Pr_w(X)$, sets $X = f_X(X_0)$, draws $Y_0$ from the child distribution given $X$, and sets $Y = f_Y(Y_0)$. The agent receives unit reward for guessing $X \oplus Y \in \{0,1\}$. A **query** $q$ is a rational probability mixture over the $16$ profiles: $q(f) \in \mathbb{Q}_{\ge 0}$ with $\sum_f q(f) = 1$.

### 2.2 Regret-bounded agent, observation noise, and loss

For query $q$ and world $w \in \{-, +\}$, let $D_w(q) \in [-1, 1]$ denote the expected advantage of action $1$ over action $0$:

$$D_w(q) := \sum_f q(f)\,\mathbb{E}_w\bigl[\mathbf{1}\{f_X(X_0) \ne f_Y(Y_0)\} - \mathbf{1}\{f_X(X_0) = f_Y(Y_0)\}\bigr].$$

Before querying begins, the agent in world $w$ commits to a response probability $\pi_w(q) \in [0,1]$ of choosing action $1$ on each query $q$, subject to expected regret at most $\delta \ge 0$:

$$\max(0, D_w(q)) - \pi_w(q)\,D_w(q) \le \delta \qquad \text{for every query } q.$$

Each query yields a fresh conditionally independent draw from $\pi_w(q)$ (including when $q$ is asked more than once), followed by an independent binary flip with probability $\zeta \in [0, 1/2)$. The observed bit thus has conditional mean $\tilde{\pi}_w(q) := \zeta + (1 - 2\zeta)\pi_w(q)$.

After $n$ queries, the evaluator outputs a causal model estimate $e$ consisting of a graph indicator and valid parameters $(\hat{r}, \hat{c}_0, \hat{c}_1) \in [1/8, 7/8]^3$. Its loss in world $w$ is $\max(|\hat{r} - \Pr_w(X=1)|, |\hat{c}_0 - 1/4|, |\hat{c}_1 - 3/4|)$ if $e$ reports graph $X \to Y$, and $1$ otherwise. Every legal estimate satisfies $\ell(e,-) + \ell(e,+) \ge s$, and the two worlds lie at exact distance $s$.

An **adaptive $n$-query strategy** chooses a private random seed and a depth-$n$ decision tree whose internal nodes specify queries and whose leaves specify estimates $e$. A **nonadaptive (fixed-list) strategy** may randomize privately over $n$-tuples of queries chosen before seeing any answers, while still allowing arbitrary (possibly randomized) leaf decoders conditioned on the seed and the $n$ observed bits. The adaptive and nonadaptive minimax risks $R_n^*$ and $R_n^{\mathrm{na}}$ are the infima over all strategies of the maximum over $w \in \{-, +\}$ and all feasible precommitted policies $\pi_w$ of expected loss.

### 2.3 Dimensionless parameters

Throughout the informative regime $0 < \delta < s/2$ and $\zeta \in [0, 1/2)$, define

$$c := 1 - 2\zeta, \quad d := \frac{c\delta}{s}, \quad p := \zeta + d, \quad \gamma := 1 - 2p, \quad k := \sqrt{\frac{1+s}{1-s}},$$

and the quartic coefficients

$$A := \frac{1-s}{2}, \quad B := \frac{1+s}{2}, \quad a := \zeta + Ad, \quad b := \zeta + Bd, \quad H := ABd^2 = \frac{1-s^2}{4}d^2.$$

The **active regime** is defined by $\gamma > s$ (equivalently $(1+k^2)p < 1$).

---

## 3. General Endpoint Reduction and Finite-Budget Recursion

Consider two worlds $-$ and $+$ at metric distance $s > 0$. Each query $q \in \mathcal{Q}$ specifies closed intervals $I_-(q), I_+(q) \subseteq [0,1]$ of feasible probabilities of observing bit $1$ under each world. Nature precommits to functions $r_- \in \prod_q I_-(q)$ and $r_+ \in \prod_q I_+(q)$; each query returns a fresh draw.

For each $q$, if $I_-(q) \cap I_+(q) \ne \emptyset$, select one common probability $r_0(q) \in I_-(q) \cap I_+(q)$ for both worlds. Otherwise, complement the bit if needed so $\max I_-(q) < \min I_+(q)$, and set $\alpha(q) := \max I_-(q)$ and $1 - \beta(q) := \min I_+(q)$, so $\alpha(q) + \beta(q) < 1$. Let $E := \{(\alpha(q), \beta(q)) : q \in \mathcal{Q},\, I_-(q) \cap I_+(q) = \emptyset\}$.

**Theorem A (Endpoint reduction and exact finite-budget recursion).** *Assume first that $\mathcal{Q}$ is finite and every pair $(\alpha, \beta) \in E$ satisfies $\alpha, \beta > 0$. For unnormalized prior weights $a_0, b_0 \ge 0$, set $V_0(a_0, b_0) := \min(a_0, b_0)$ and, for $n \ge 1$,*

$$V_n(a_0, b_0) := \min\left\{V_0(a_0, b_0),\; \min_{(\alpha,\beta) \in E}\Bigl[V_{n-1}(a_0(1-\alpha), b_0\beta) + V_{n-1}(a_0\alpha, b_0(1-\beta))\Bigr]\right\}.$$

*Then $s V_n(a_0, b_0)$ is the infimum over all randomized adaptive $n$-query strategies of the worst-case weighted risk $a_0 L_- + b_0 L_+$. If $E$ is closed under reflection—meaning $(\beta, \alpha) \in E$ whenever $(\alpha, \beta) \in E$—then the minimax risk is*

$$R_n^* = s V_n\!\left(\tfrac{1}{2}, \tfrac{1}{2}\right).$$

*The same identities hold for infinite menus $\mathcal{Q}$ (and with $\alpha = 0$ or $\beta = 0$ permitted) upon replacing $\min_{(\alpha,\beta)\in E}$ by $\inf_{(\alpha,\beta)\in E}$, equivalently the minimum over $\overline{E} \subseteq [0,1]^2$.*

*Proof.* Against the fixed endpoint laws, conditioning on the evaluator's private seed and applying the triangle inequality $\ell(e,-) + \ell(e,+) \ge s$ at every leaf yields the lower bound $s V_n(a_0, b_0)$ by backward induction; common-law queries cannot improve the concave value function.

For the upper bound on a finite menu with $\alpha, \beta > 0$, run a Bayes-optimal deterministic tree $T$ computed against the fixed endpoint laws. By induction on $n$, the worst-case conditional losses $(L_-(T), L_+(T))$ over all adversarial assignments are bounded coordinatewise by the nominal endpoint losses $(A(T), B(T))$, even if nature could reselect feasible means after every history. At an internal node with $a_0, b_0 > 0$ asking $(\alpha, \beta) \in E$, let the optimal continuation subtrees $T_0, T_1$ have nominal error pairs $(A_0, B_0)$ and $(A_1, B_1)$. Their posterior odds of world $+$ satisfy $l := b_0\beta/[a_0(1-\alpha)] < b_0(1-\beta)/(a_0\alpha) =: h$. Because each continuation was available on the opposite branch,

$$A_0 + l B_0 \le A_1 + l B_1 \qquad \text{and} \qquad A_1 + h B_1 \le A_0 + h B_0.$$

Adding yields $(h - l)(B_1 - B_0) \le 0$, so $B_1 \le B_0$ and therefore $A_0 \le A_1$. Under world $-$, any legal probability $r \le \alpha$ puts probability at most $\alpha$ on the higher-error branch $A_1 \ge A_0$; under world $+$, any legal error probability $r' \le \beta$ puts probability at most $\beta$ on the higher-error branch $B_0 \ge B_1$. Applying the induction hypothesis on both children completes the induction. Under reflection closure, mixing an equal-prior optimal tree with its reflection equalizes both worlds' upper bounds at $s V_n(1/2, 1/2)$.

For infinite menus, $V_n$ is continuous as an infimum of affine functions with slopes in $[0,1]$. Any finite tree within $\varepsilon$ of the infimum uses finitely many queries; adjoining their reflections and reoptimizing on that finite submenu yields a strategy within $\varepsilon$ of $s V_n(1/2, 1/2)$ without assuming continuity of nature's actual policies. $\square$

---

## 4. Intervention Diamond Reduction and Boundary Regimes

**Proposition 1 (Intervention diamond and boundary arcs).** *Let $0 < s \le 1/8$, $\delta \ge 0$, and $\zeta \in [0,1/2)$.*

1. *For every rational mixture $q$ over the $16$ binary interventions, $(D_-(q), D_+(q))$ lies in the convex hull (the diamond) of $(1,1)$, $(-1,-1)$, $(-s, s)$, and $(s, -s)$.*
2. *All four vertices are realized by pure profiles: $(X,Y) \mapsto (1,0)$ gives $(1,1)$, $(X,Y) \mapsto (0,0)$ gives $(-1,-1)$, keeping $X$ intact while pinning $Y \mapsto 0$ gives the balanced witness $(-s, s)$, and keeping $X$ intact while pinning $Y \mapsto 1$ gives $(s, -s)$.*
3. *A query has disjoint feasible response intervals iff $D_-(q)$ and $D_+(q)$ have opposite signs—oriented as $(-x, y)$ with $x, y > 0$—and $\delta/x + \delta/y < 1$. Its nearest-endpoint error pair is $\alpha = \zeta + c\delta/x$, $\beta = \zeta + c\delta/y$, and radial projection onto $(1-s)x + (1+s)y = 2s$ (or its reflection) weakly decreases both errors.*
4. *For $0 < \delta < s/2$, every informative endpoint pair is Blackwell-dominated by a pair on the two reflected boundary arcs*
   $$x(t) = s - (1+s)t, \quad y(t) = s + (1-s)t, \quad (\alpha(t), \beta(t)) = \left(\zeta + \frac{c\delta}{x(t)},\; \zeta + \frac{c\delta}{y(t)}\right)$$
   *and $(\beta(t), \alpha(t))$ for $0 \le t \le t_0$, where $t_0 \in (0, s/(1+s))$ solves $\delta/x(t) + \delta/y(t) = 1$. Every rational $t \in [0, t_0) \cap \mathbb{Q}$ is realized by mixing the balanced witness with a constant pin at weight $t$.*

*Boundary regimes.* $R_0^* = s/2$. For $\delta \ge s/2$ or $\zeta = 1/2$, every query admits a common law and $R_n^* = s/2$. For $n = 1$, $R_1^* = sp$. At $\delta = 0$, every informative experiment has errors $(\zeta, \zeta)$ and majority voting is optimal. At positive regret with $\gamma \le s$, every tilted pair $(\alpha, \beta)$ with $\alpha \ge \beta$ satisfies $p\alpha + (1-p)\beta \ge p$ (convex in $t$ with right derivative $d(s-\gamma)/s \ge 0$ at $t = 0$), so every experiment is a Blackwell garbling of the witness $(p, p)$ and repeating the witness is optimal for all $n$. On both arcs, $|\alpha'(t)|, |\beta'(t)| \le c(1+s)/\delta$, so rounding onto a rational mesh of step $1/m$ costs at most $s n c(1+s)/(m\delta)$.

---

## 5. Exact Two-Call Adaptive Minimax Risk

**Theorem B (Exact two-call adaptive minimax risk; Lean: `Recovery.Regime.exact_adaptive`).** *In the active regime $0 < s \le 1/8$, $0 < \delta < s/2$, $0 \le \zeta < 1/2$, and $\gamma > s$, the exact two-call adaptive minimax risk over rational mixtures of the $16$ binary interventions with graph-and-parameter loss is*

$$\frac{R_2^*}{s} = p - \frac{d}{2}\Bigl(1 - s\gamma - \sqrt{(1-s^2)(1-\gamma^2)}\Bigr).$$

*In the closed experiment menu, the balanced witness is uniquely optimal as the first query, followed on answer $b \in \{0,1\}$ by the tilt matching $b$ at optimal ratio $y/x = \sqrt{(1+\gamma)(1-s)/((1-\gamma)(1+s))}$, and reporting the second oriented bit. Rational mixtures approaching this tilt attain the infimum with no continuity assumption on the agent's policy.*

*Proof sketch (full derivation in `PAPER.tex` §5 and mechanized in `Recovery.lean`, `Causal.lean`, `CausalRisk.lean`).* Projecting any abstract leaf onto the correct-graph segment eliminates the relaxation with exact equality (`CausalRisk.exact_relaxation`). Given posterior bias $z \in [0,1)$ after the first query, ignoring the second query never beats following a reflected second query, and minimizing $(1-z)/x + (1+z)/y$ along $(1-s)x + (1+s)y = 2s$ yields conditional error $p - \frac{d}{2} f(z)$ with $f(z) = 0$ for $z \le s$ and $f(z) = 1 - sz - \sqrt{(1-s^2)(1-z^2)}$ for $z > s$. Along the first-query arc parametrized by $m = \alpha - \beta \ge 0$ and $D = 1 - \alpha - \beta$, the weighted second-stage gain $F(m) = (1-m)f(D/(1-m)) + (1+m)f(D/(1+m))$ has strictly negative derivative wherever the upper branch is active, proving unique optimality of the witness $m = 0$. The Lean proof (`Recovery.lean`) establishes the same inequality without derivatives via the algebraic secant bound $k^2 \alpha(u)(p - \beta(u)) \le \beta(u)(\alpha(u) - p)$ in coordinate $u = ky/x \ge k$. $\square$

---

## 6. Exact Two-Call Nonadaptive Minimax Risk and the Price of Committing Early

**Theorem C (Exact two-call nonadaptive minimax risk; Lean: `Recovery.Regime.unique_root`, `Recovery.Regime.exact_fixed`, `Recovery.Stationary.seed_lower`).** *In the active regime, the quartic polynomial*

$$Q(u) := u^4 + a u^3 - (1-b) H u + H^2$$

*has a unique real root $u^* > Bd = \frac{1+s}{2}d$. The exact two-call nonadaptive minimax risk over all randomized pairs of rational intervention mixtures (including arbitrary measurable private randomization) is*

$$\frac{R_2^{\mathrm{na}}}{s} = \frac{(a + u^*)^2 + 2(b + H/u^*) - (b + H/u^*)^2}{2},$$

*approached arbitrarily closely by tossing a fair coin before querying, repeating a single tilted rational mixture with AND on heads, and repeating its reflection with OR on tails.*

*Proof sketch (full derivation in `PAPER.tex` §6 and mechanized in `FixedList.lean`, `SharpList.lean`, `SharpRisk.lean`).* Against the fixed endpoint adversary, any leaf decoder on a fixed pair of queries has twice-average risk bounded below by $\min(2\alpha_1 + 2\beta_1, 2\alpha_2 + 2\beta_2, \mathrm{both}(\alpha_1,\beta_1,\alpha_2,\beta_2), \mathrm{both}(\beta_1,\alpha_1,\beta_2,\alpha_2))$, where $\mathrm{both}(\alpha_1,\beta_1,\alpha_2,\beta_2) = \alpha_1\alpha_2 + \beta_1 + \beta_2 - \beta_1\beta_2$ (`FixedList.ArcBound.lower`). Moving both queries to the ordered boundary arc with $u = Cr$ ($C = hk = \sqrt{H}$) and comparing any pair $(r_1, r_2)$ against its geometric mean $\bar{r} = \sqrt{r_1 r_2}$ yields the nonnegative excess $C(r_1 + r_2 - 2\bar{r})(a + (1-b)/(r_1 r_2)) \ge 0$ (`SharpList.geom`). On $[k, r_{\mathrm{opt}}]$, $r^2\alpha(r) + \beta(r) = 1$ has a root $r^*$ by the intermediate value theorem (`SharpList.stationary_exists`), and at $r^*$ the diagonal cost $D(r) = \alpha(r)^2 + 2\beta(r) - \beta(r)^2$ obeys the exact sum-of-squares identity (`SharpList.Stationary.strict`)

$$D(t) - D(r^*) = \frac{2C\alpha(r^*)(t - r^*)^2}{t} + \left(\frac{C(t - r^*)}{t r^*}\right)^2\bigl((t r^*)^2 - 1\bigr),$$

proving strict global optimality and uniqueness without differentiation. Integrating pointwise over any private probability space covers arbitrary measurable randomization (`SharpList.Stationary.seed_lower`), and rational tilts approaching $r^*$ with a fair coin between repeated-AND and reflected-OR match the lower bound as an infimum (`SharpRisk.exact_fixed`). $\square$

**Theorem D (Uniform strict price of committing early; Lean: `Recovery.Regime.price`).** *At every parameter triple in the active regime,*

$$\frac{R_2^{\mathrm{na}}}{s} \ge \frac{R_2^*}{s} + \frac{k^2 - 1}{2}\left(p - \frac{R_2^*}{s}\right)^2 > \frac{R_2^*}{s}.$$

---

## 7. Benchmark Evaluation and Exact Finite Enumeration

**Corollary 1 (Haslam's benchmark triple; Lean: `Recovery.Regime.haslam_fixed`, `Recovery.Regime.haslam_policy`).** *At $s = 1/8$, $\delta = 1/32$, and $\zeta = 0$ ($d = p = 1/4$, $\gamma = 1/2 > 1/8$):*

- *Adaptive two-call infimum:* $R_2^*/s = (17 + 3\sqrt{21})/128 \approx 0.240216617850528$ (optimal second tilt $t_{\mathrm{adapt}}^* \approx 0.0254256878$).
- *Randomized nonadaptive infimum:* unique quartic root $u^* \in (0.19782420866485323, 0.19782420866485324)$ and $R_2^{\mathrm{na}}/s \in (0.241716963867421, 0.241716963867422)$; normalized price of committing early is $0.00150034602$.
- *Explicit rational policy:* mixing the witness with constant-pin weight $t = 0.02068842$ achieves normalized risk $0.2417169638674216\ldots$, within $4.58 \times 10^{-16}$ of $R_2^{\mathrm{na}}/s$ (certified $< R_2^{\mathrm{na}}/s + 10^{-15}$ in Lean).
- *Repeated balanced witness:* $0.25000000$.

**Exhaustive finite rational check (`verify_numbers.py`).** Restricting to the seven rational experiments $t \in \{0, 1/41, 1/33, 1/20\}$ (both tilts) at $(1/8, 1/32, 0)$ yields common denominator $190{,}080$. Enumerating all $7^3 \cdot 2^4 = 5{,}488$ deterministic two-call trees across all $2^7 = 128$ endpoint assignments per world ($1{,}404{,}928$ evaluations) gives exact adaptive minimum $123/512 = 0.240234375$ and exact fixed-second-query minimum $71{,}381/294{,}912 \approx 0.242041694$, both unchanged under the single nearest-endpoint assignment alone.

### Table 2: Exact normalized two-call risks across active parameter triples

| $(s, \delta, \zeta)$ | $p$ | $\gamma$ | $R_2^*/s$ (adapt.) | $R_2^{\mathrm{na}}/s$ (fixed) | Gap $(R_2^{\mathrm{na}}-R_2^*)/s$ | Witness $p$ |
|---|---|---|---|---|---|---|
| $(1/8,\, 1/32,\, 0)$ | $0.25000$ | $0.50000$ | $0.24021662$ | $0.24171696$ | $0.00150035$ | $0.25000000$ |
| $(1/8,\, 1/64,\, 0)$ | $0.12500$ | $0.75000$ | $0.11160146$ | $0.11284162$ | $0.00124016$ | $0.12500000$ |
| $(1/8,\, 1/32,\, 1/10)$ | $0.30000$ | $0.40000$ | $0.29471190$ | $0.29537025$ | $0.00065836$ | $0.30000000$ |
| $(1/16,\, 1/64,\, 1/20)$ | $0.27500$ | $0.45000$ | $0.26020892$ | $0.26105147$ | $0.00084255$ | $0.27500000$ |
| $(1/10,\, 1/40,\, 1/8)$ | $0.31250$ | $0.37500$ | $0.30770521$ | $0.30812423$ | $0.00041902$ | $0.31250000$ |

---

## 8. Long Budgets: Asymptotic Chernoff Exponent

**Theorem E (Asymptotic Chernoff exponent).** *For every informative parameter triple ($0 < s \le 1/8$, $0 \le \delta < s/2$, $0 \le \zeta < 1/2$, so $p \in (0, 1/2)$),*

$$\lim_{n \to \infty} -\frac{1}{n}\ln\frac{R_n^*}{s} = -\ln\bigl(2\sqrt{p(1-p)}\bigr) = -\frac{1}{2}\ln(1 - \gamma^2).$$

*Repeating the balanced witness with majority decoding attains this optimal exponential rate without adaptation.*

*Proof.* Repeating the balanced witness achieves worst-case normalized error at most $\exp(-n C^*)$ with $C^* := -\frac{1}{2}\ln(1-\gamma^2)$ by the binomial Chernoff bound. For the converse when $\delta > 0$, write $A_0 = \alpha(t)$, $B_0 = 1 - \beta(t)$, and let $r \in (A_0, B_0)$ satisfy $C(t) = \KL(r \,\|\, A_0) = \KL(r \,\|\, B_0)$ (the Chernoff information of the channel $(\alpha, 1-\beta)$). Differentiating $C(t)$ along the arc with $U = L(r) - L(A_0)$, $W = L(B_0) - L(r)$, and $L(v) = \ln(v/(1-v))$ shows that $C'(t) \le 0$ iff $A_0'/B_0' \ge \frac{\sinh(W/2)/(W/2)}{\sinh(U/2)/(U/2)}\sqrt{\frac{A_0(1-A_0)}{B_0(1-B_0)}}$. In both cases $W \le U$ and $W > U$, the right-hand side is at most $A_0/\beta$, whereas along the arc $A_0'/B_0' = \frac{1+s}{1-s}\left(\frac{\alpha-\zeta}{\beta-\zeta}\right)^2 > \frac{\alpha}{\beta} = \frac{A_0}{\beta}$. Thus $C(t)$ is uniquely maximized at the witness $t = 0$, where $C(0) = C^*$. Under an auxiliary measure $Q$ that retains the strategy's private seed and adaptive queries while drawing each informative bit with its equal-divergence mean $r(q)$, the log-likelihood-ratio increments relative to each endpoint law $P_w$ have conditional expectation at most $C^*$ and are uniformly bounded since endpoint errors stay at least $\zeta + c\delta/(2s) > 0$. By Chebyshev's inequality, with $Q$-probability $1 - o(1)$ both log ratios stay below $n C^* + n^{2/3}$; integrating $\ell(e,-) + \ell(e,+) \ge s$ over this event bounds equal-prior risk below by $\frac{s}{2}(1-o(1))\exp(-n C^* - n^{2/3})$ uniformly over all adaptive strategies. $\square$

---

## 9. Scope, Assumptions, and Open Directions

- **Known pair of candidate models and known utility.** The evaluator knows the parity utility $X \oplus Y$, the shared child table $(1/4, 3/4)$, and the two candidate root probabilities $(1 \pm s)/2$. The broader MAIS-O35 problem [11] allows a continuum of unknown causal models, where singleton, two-point, and interval localization obey different budget laws (compare noisy binary search [9]).
- **Precommitted per-query policies with fresh draws.** The agent commits to one action distribution per query in advance, and repeating a query produces a fresh draw corrupted by independent bit flips $\zeta$. History-dependent strategic agents are outside this observation contract.
- **Higher finite budgets ($n \ge 3$).** Equations in Theorem A and Proposition 1 give a finite real-algebraic specification of $R_n^*$ for every fixed $n$. Determining whether the balanced witness remains uniquely optimal on the first query for all $n \ge 3$ and characterizing $R_n^{\mathrm{na}}$ for $n \ge 3$ remain open.

---

## References

1. D. Blackwell. Equivalent comparisons of experiments. *The Annals of Mathematical Statistics*, 24(2):265–272, 1953.
2. H. Chernoff. A measure of asymptotic efficiency for tests of a hypothesis based on the sum of observations. *The Annals of Mathematical Statistics*, 23(4):493–507, 1952.
3. H. Chernoff. Sequential design of experiments. *The Annals of Mathematical Statistics*, 30(3):755–770, 1959.
4. M. Fauß, A. M. Zoubir, and H. V. Poor. Minimax robust detection: Classic results and recent advances. *IEEE Transactions on Signal Processing*, 69:2252–2283, 2021. arXiv:2105.09836.
5. B. Haslam. Two-world causal identification analysis and December 3 update. *Math for AI Safety (MAIS) Issue #51*.
6. M. Hayashi. Discrimination of two channels by adaptive methods and its application to quantum system. *IEEE Transactions on Information Theory*, 55(8):3807–3820, 2009. arXiv:0804.0686.
7. P. J. Huber. A robust version of the probability ratio test. *The Annals of Mathematical Statistics*, 36(6):1753–1758, 1965.
8. P. J. Huber and V. Strassen. Minimax tests and the Neyman–Pearson lemma for capacities. *The Annals of Statistics*, 1(2):251–263, 1973.
9. R. M. Karp and R. Kleinberg. Noisy binary search and its applications. In *Proceedings of the 18th Annual ACM–SIAM Symposium on Discrete Algorithms (SODA)*, pages 881–890, 2007.
10. Math for AI Safety. Agenda A2: Query and error specification. `agendas/A2/MAIS-A2.tex`.
11. Math for AI Safety. Open Problem O35: Causal model identification from behavioral interventions. `open-problems/MAIS-O35.md`.
12. M. Naghshvar and T. Javidi. Active sequential hypothesis testing. *The Annals of Statistics*, 41(6):2703–2738, 2013. arXiv:1203.4626.
13. S. Nitinawarat, G. Atia, and V. V. Veeravalli. Controlled sensing for multihypothesis testing. *IEEE Transactions on Automatic Control*, 58(10):2451–2464, 2013. arXiv:1205.0858.
14. J. Richens and T. Everitt. Robust agents learn causal world models. In *International Conference on Learning Representations (ICLR)*, 2024. arXiv:2402.10877.
