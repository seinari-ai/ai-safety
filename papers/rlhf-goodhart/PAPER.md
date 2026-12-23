# When More Optimization Buys Less Reward: Sharp Shape Guarantees for Finite Gibbs and Best-of-$N$ Optimization, and a Finite-Sample Law for a Fixed-Gap, Forced Two-Orientation Proxy

**Seinari Research**  
December 2026

---

## Abstract

When does increasing optimization pressure against a proxy reward produce a single peak in true reward, and when does finite comparison data force true reward to turn down? We separate these two questions and give exact, machine-checked answers to both.

First, for *shape over references*, strict total positivity of order two ($\mathrm{TP}_2$) together with a strictly increasing log-probability score does not force expected true reward along a finite exponential-tilting (Gibbs) path to have at most one turning point: on four actions with proxy scores $(1,2,3,4)$ and true rewards $(0,1,0,1)$, both the Gibbs derivative and iid best-of-$N$ increments exhibit the strict sign pattern $+, -, +$, refuting Appendix Theorem 4 of Khalaf et al. (NeurIPS 2025). The missing invariant is the ordered profile of conditional mean true rewards $r_0,\ldots,r_m$ across strictly increasing proxy levels $s_0<\cdots<s_m$, with adjacent differences $d_i = r_{i+1}-r_i$. We prove that every strict alternating sign word observed in $G'(\beta)$ on $\mathbb{R}$ or in $(V_{N+1}-V_N)_{N\ge 1}$ appears in $d$, and conversely that for every fixed $(s,r)$ there exists a full-support reference realizing all such words of $d$ on positive temperatures $\beta>0$, and a full-support reference realizing all of them on positive integer draw counts $N\ge 1$. Single-peakedness is therefore guaranteed across all full-support references if and only if $d$ has no negative entry followed by a positive entry.

Second, for *finite-sample training*, we analyze a $d$-prompt ranking game with a fixed-gap, forced two-orientation proxy learned from $n$ paid random-pair comparisons with constant flip noise $\sigma \in [0,1/2]$, abstention paying $0$, correct bets paying $a>0$, and mistakes paying $-b$ ($b\ge a$). Let $e$ be the exact minimax per-prompt orientation error. For informative data, both the expected minimax hard-KL curve $W(K)$ and the expected minimax best-of-$N$ curve $W_N$ turn down if and only if $H = a - (a+b)e < 0$, equivalently $e > a/(a+b)$, with closed-form peak radius $K_*=k(z_*)$ and earliest optimal draw count $N_*=1+\lceil \log((-L)/(-H))/\log((1-r)/r)\rceil$. Holding the entire observation law, sample size, class size, noise, and accuracy fixed while changing stakes ($b=2 \mapsto b=1$) flips turnover into strict increase; for the $b=2$ five-prompt instance, executable kernel arithmetic proves that the exact first safe sample count is $n=12$. Allowing arbitrary policies inside the same per-transcript hard KL ball yields a nondecreasing minimax pessimistic frontier $U_K$ with an equivalent model-derived total-variation robustness certificate, exact plateau and strict-dominance characterizations, a uniform two-sided error bound $J_n/64 \le e \le 3J_n/2$ valid across both noise endpoints for coverage $c\le 2/3$, an exact factored active-oversight dynamic program with a certified $3/256$ adaptivity premium over every precommitted schedule, and an exact within-fiber lossless compression criterion for gap-dependent preference feedback. All formal theorems are verified in Lean 4.33.0 under `--trust=0` across 43 modules (1,431 declarations, 1,034 theorems) using only standard axioms.

---

## 1. Introduction

Empirical studies of reinforcement learning from human feedback (RLHF) and inference-time selection often exhibit a characteristic turnover: true utility rises at moderate optimization pressure against a learned proxy reward, then falls as optimization intensifies (Gao, Schulman, and Hilton, 2023; OpenAI, 2022). Turning empirical fits into mathematical guarantees requires separating two distinct questions:

1. **Shape over references.** Given a fixed proxy score and conditional true-reward profile on a finite action space, which sequences of rises and falls can finite exponential tilting (Gibbs / KL-constrained optimization) or iid best-of-$N$ selection produce across full-support reference distributions?
2. **Finite-sample induced law.** When the proxy is itself learned from a fixed budget of $n$ paid noisy pairwise comparisons across $d$ prompts, what is the exact minimax expected true reward as a function of deployment pressure, when does turnover occur, how much is lost by restricting the learner to a forced ordinal proxy rather than arbitrary policies inside the same KL ball, and when does choosing or adapting which comparisons are bought strictly help?

Conflating these two questions produces false universal claims. On the shape side, Khalaf et al. (NeurIPS 2025, Appendix Theorem 4, p. 20) assert that any discrete strictly $\mathrm{TP}_2$ policy family with a strictly increasing log-probability score produces at most one sign change in expected bounded nonnegative reward. We exhibit a four-action counterexample where both strict hypotheses hold on a finite Gibbs path yet the reward derivative changes sign twice ($+, -, +$), and prove that arbitrarily many reversals occur as support grows. Repairing the theorem requires tracking the ordered conditional mean rewards across proxy ranks: Section 2 proves an exact, oriented sign-word transfer theorem and sharp finite-reference converses for both Gibbs tilting and integer best-of-$N$.

On the statistical side, even when the shape theorem rules out a valley and caps the number of turns at one, whether a *specific* reference and sample count actually turn down depends on the induced error $e$ and the loss geometry $(a,b)$. Sections 3–5 solve a $d$-prompt cube experiment with a fixed-gap, forced two-orientation proxy exactly, with no asymptotic approximations and no substitution of expected prompt counts for realized dependent counts. KL tilting and best-of-$N$ share a single sharp sample-size boundary $e \le a/(a+b)$, whereas lifting the forced-proxy restriction yields a nondecreasing pessimistic frontier governed by Chow's leaf-level rejection rule rather than average error (Section 6). Section 7 proves uniform non-asymptotic error bounds valid through both noise endpoints $\sigma\downarrow 0$ and $\sigma\uparrow 1/2$, Section 8 solves active and adaptive oversight on the prompt cube with an exact pressure switch and certified adaptivity premium, and Section 9 gives executable integer arithmetic for the exact sample cutoff alongside a matched stakes-flip counterexample. Detailed theorem-by-theorem comparisons with prior work appear in [LITERATURE.md](LITERATURE.md).

---

## 2. The Shape Theorem: Counterexample, Transfer, and Sharpness

### 2.1 A Four-Action Counterexample to a Discrete Single-Turn Guarantee

In Khalaf et al. (NeurIPS 2025, Appendix Theorem 4, p. 20; same step in arXiv:2506.19248), a discrete family of PMFs $\{\pi_\theta\}$ on $\{1,\ldots,m\}$ is assumed to be strictly $\mathrm{TP}_2$ (every $2\times 2$ minor for $\theta_1<\theta_2$ and $i<j$ is strictly positive) and to have a strictly increasing log-probability score $i \mapsto \partial_\theta \log \pi_\theta(i)$, and the theorem asserts that for every bounded nonnegative reward $r$, the expected reward $f(\theta) = \sum_i r(i)\pi_\theta(i)$ is either monotone or has a unique interior extremum. The proof invokes variation diminution on the vector $r(i)\,\partial_\theta \log \pi_\theta(i)$, which itself varies with $\theta$.

Any finite Gibbs family $\pi_\beta(i) \propto q_i e^{\beta s_i}$ with full support ($q_i > 0$) and strictly increasing proxy scores $s_0 < \cdots < s_m$ satisfies both strict hypotheses: for $\beta < \gamma$ and $i < j$,
$$\pi_\beta(i)\pi_\gamma(j) - \pi_\beta(j)\pi_\gamma(i) = \frac{q_i q_j}{Z(\beta)Z(\gamma)} e^{\beta s_i + \gamma s_j}\bigl(1 - e^{-(\gamma-\beta)(s_j-s_i)}\bigr) > 0,$$
and $\partial_\beta \log \pi_\beta(i) = s_i - \mathbb{E}_{\pi_\beta}[s]$ is strictly increasing in $i$.

**Proposition 1 (Four-action double reversal).** Take four actions with proxy scores $s = (1,2,3,4)$ and bounded nonnegative true rewards $r = (0,1,0,1)$.
1. On the explicit full-support reference $q = (64,64,16,1)/145$, writing $x = e^\beta$, the Gibbs expected reward is
   $$G(\beta) = \frac{64x + x^3}{64 + 64x + 16x^2 + x^3},$$
   whose derivative $G'(\beta)$ has the sign of $256 - 52x^2 + x^4$, attaining $64 > 0$, $-320 < 0$, and $1024 > 0$ at $x = 2, 4, 8$ ($\beta = \log 2, \log 4, \log 8 > 0$). On the same reference, the iid best-of-$N$ increment is
   $$V_{N+1} - V_N = \frac{81 \cdot 64^N - 17 \cdot 128^N + 144^N}{145^{N+1}},$$
   which takes signs $+, -, +$ at $N = 1, 4, 32$.
2. More generally, for every $k \in \mathbb{N}$ there exists a finite full-support Gibbs family with strictly increasing scores and $\{0,1\}$-valued true rewards whose derivative exhibits at least $k$ strict sign alternations on $(0,\infty)$, with strictly increasing attained KL divergence along the path.

In Lean, `Reversals.four` formalizes the four-action counterexample (including differentiability, strict $\mathrm{TP}_2$ minors, strictly increasing score derivative, positive temperatures, and strict KL increase) using the general concentration construction below, and `Reversals.arbitrary_reversals` proves part (2).

### 2.2 Oriented Sign-Word Transfer and Sharp Converses

Group responses by strictly increasing proxy score levels $s_0 < \cdots < s_m$. Let $q_i > 0$ be the reference probability of score block $i$, $r_i \in \mathbb{R}$ its conditional mean true reward, and $d_i = r_{i+1} - r_i$ for $0 \le i < m$. Within-block conditional laws are preserved by both optimizers: exponential tilting rescales each block uniformly, and best-of-$N$ breaks ties among sampled maxima independently of true reward. Write
$$G(\beta) = \frac{\sum_{i=0}^m q_i r_i e^{\beta s_i}}{\sum_{i=0}^m q_i e^{\beta s_i}}, \qquad V_N = r_m - \sum_{i=0}^{m-1} d_i F_i^N, \qquad F_i = \sum_{j=0}^i q_j.$$

A *strict alternating sign word* of length $k+1$ starting with sign $\eta \in \{+1,-1\}$ is witnessed by $h$ on an ordered domain if there exist strictly increasing arguments $t_0 < t_1 < \cdots < t_k$ with $(-1)^j \eta\, h(t_j) > 0$ for all $j = 0,\ldots,k$. Zeros may be skipped; a constant curve witnesses no strict sign word. A path is *single-peaked* (nondecreasing then nonincreasing, permitting monotone and flat paths as well as an unattained endpoint supremum) if and only if its derivative or increment sequence does not witness $(-, +)$.

**Theorem 1 (Sharp shape characterization for finite Gibbs and best-of-$N$).** Fix strictly increasing proxy score levels $s_0 < \cdots < s_m$ and conditional mean rewards $r_0,\ldots,r_m$ with adjacent differences $d_i = r_{i+1}-r_i$.
1. *Forward transfer:* For every full-support reference $q > 0$, every strict alternating sign word witnessed by $G'(\beta)$ on $\mathbb{R}$, and every strict alternating sign word witnessed by $(V_{N+1}-V_N)_{N\ge 1}$, is witnessed by $d = (d_0,\ldots,d_{m-1})$.
2. *Sharp converses:* There exists a full-support reference $q_{\mathrm{G}} > 0$ whose Gibbs derivative $G'(\beta)$ witnesses on $(0,\infty)$ every strict alternating sign word of $d$. Independently, there exists a full-support reference $q_{\mathrm{B}} > 0$ whose best-of-$N$ increments $(V_{N+1}-V_N)_{N\ge 1}$ witness on $\mathbb{N}_{\ge 1}$ every strict alternating sign word of $d$.
3. *Uniform equivalences:* For either optimizer (Gibbs on $\mathbb{R}$ or $(0,\infty)$, or best-of-$N$ on $\mathbb{N}_{\ge 1}$):
   - Every full-support reference exhibits at most $k$ strict sign changes iff $d$ has at most $k$ strict sign changes.
   - Every full-support reference yields a single-peaked path iff $d$ contains no negative entry followed by a positive entry.

*Proof sketch.* **Endpoint peeling (`Shape.peel`):** If $\lim_{t\to -\infty} H(t) = w d_0$ ($w > 0$) and $H'(t) = v(t) G_1(t)$ ($v > 0$), applying the mean-value theorem between opposite-sign witnesses transfers every sign after the first; if the first witness disagrees with $d_0$ (including $d_0=0$), an earlier point $t_{-1} < t_0$ near the left limit transfers the first sign as well. **Gibbs transfer (`Shape.gibbs_transfer`):** Shifting $s_0 = 0$, writing $G = A/B$, $F = A'/B'$, and $H = BF - A$ yields $G' = (B'/B^2)H$, $H' = BF'$, and $H(-\infty) = q_0 d_0$, reducing rank count by one via induction. **Best-of-$N$ transfer (`Shape.bon_transfer`):** Summation by parts gives $V_{N+1} - V_N = \sum_{i<m} d_i(1-F_i)F_i^N$; extending to real $t$, dividing by $F_0^t$, and differentiating peels off the first term with positive score gaps $\log(F_i/F_0)$. **Gibbs converse (`Shape.gibbs_sharp`):** Shifting $s_0 > 0$ and setting $q_i(M) \propto \exp(-M s_i^2)$ yields $G(2 M s_j) \to r_j$ as $M \to \infty$, so one finite $M$ preserves all strict adjacent comparisons and realizes every nonzero sign on $(\beta_j,\beta_{j+1})$ by the mean-value theorem. **Best-of-$N$ converse (`Shape.bon_sharp`, `Shape.realize`):** Appending an interior CDF cut $x \uparrow 1$ preserves all earlier integer witnesses simultaneously, after which dividing by $x^N$ isolates $d_{\mathrm{last}}(1-x)$ at a strictly larger integer $N$.

---

## 3. Finite Experiments and the Prompt-Cube Ranking Game

### 3.1 General Finite Experiments and Minimax Dynamic Programming

Consider finite hidden worlds $\Theta$, queries $\mathcal{Q}$, answers $\mathcal{Y}$, kernels $P_q(y\mid\theta)$, and a nonempty compact convex terminal payoff menu $F \subseteq \mathbb{R}^\Theta$ of cross-world payoff vectors. A menu $M$ has *exact minimax value* $v$ (`Menu.Exact`) if
$$(\exists x \in M,\; \forall\theta,\; x_\theta \ge v) \;\land\; (\forall x \in M,\; \exists\theta,\; x_\theta \le v).$$

**Theorem 2 (General finite-experiment minimax recursion).** Let $h_F(w) = \max_{x \in F} w \cdot x$ and define recursively on $w \in \mathbb{R}_{\ge 0}^\Theta$:
$$T_0(w) = h_F(w), \qquad T_{k+1}(w) = \max_{q \in \mathcal{Q}} \sum_{y \in \mathcal{Y}} T_k\bigl(w \odot P_q(y \mid \cdot)\bigr), \qquad v_n = \min_{w \in \Delta(\Theta)} T_n(w).$$
Then the $n$-round active menu $M_n$ is compact and convex, its exact minimax value is $v_n$ (`Menu.saddle`, `active_value`, `adaptive_minimax`), and $M_n$ strictly beats a world-dependent comparator $b_0$ iff $T_n(w) > w \cdot b_0$ for every prior $w \in \Delta(\Theta)$ (`adaptive_strict_iff`).

### 3.2 The Prompt-Cube Experiment

Fix $d \ge 1$ prompts carrying unknown orientations $\theta \in \{0,1\}^d$ ($|\mathcal{R}| = 2^d$). Each prompt offers three responses in order **abstain, first risky, second risky**: abstention pays $0$, the $\theta_i$-indexed risky response pays $a > 0$, and its rival pays $-b$ ($b \ge a$). The reference is $\pi_0 = (s, r, r)$ with $0 < r < 1/2$, $s = 1 - 2r$, and baseline expected utility $B = r(a-b)$. Test prompts have arbitrary fixed weights $\mu \in \Delta([d])$.

Each of $n$ conditionally independent paid offline samples draws a uniform prompt and two independent responses $(A,B) \sim \pi_0 \otimes \pi_0$. A human labels the higher-reward response with probability $1-\sigma$ ($\sigma \in [0,1/2]$), and flips a fair coin on ties. The learner observes the full raw transcript $(\text{prompt}, (A,B), \text{label})$, knows $(r,a,b,\sigma,\mu)$, and is constrained *per transcript and prompt* to $D_{\mathrm{KL}}(p \,\|\, \pi_0) \le K$ (natural logs). Utility is unpenalized.

---

## 4. Sufficient Reduction, Exact Testing Error, and Gap-Dependent Feedback

### 4.1 Lossless Reduction from Raw Transcripts to a Three-Point Channel

At each prompt, distinct pairs reveal orientation through a $\sigma$-flip channel while duplicates are uninformative blanks, yielding
$$h = 1 - s^2 - 2r^2 = 4sr + 2r^2, \qquad c = \frac{h}{d},$$
and compressed probabilities $(1-c,\, c(1-\sigma),\, c\sigma)$ for $(\text{blank}, \text{correct}, \text{flipped})$.

**Theorem 3 (Fixed-$n$ sufficient reduction and exact testing error).**
1. *Lossless compression (`Source.raw_equivalent`):* An explicit world-independent kernel (`Source.expand`) regenerates raw pairs and labels from the compressed signal, preserving the exact attainable menu at every $n$.
2. *Exact decoupling across dependent prompt counts (`Survey.exact`, `Source.training_exact`):* For any exchange-invariant two-world menu $F$ (`Fair`), define
   $$V_0(x,y) = h_F(x,y), \qquad V_{k+1}(x,y) = (1-c)V_k(x,y) + c\bigl(V_k((1-\sigma)x,\sigma y) + V_k(\sigma x,(1-\sigma)y)\bigr),$$
   and $U_F(c,\sigma,n) = V_n(1/2,1/2)$. For arbitrary prompt frequencies $p_i$, coverages $h_i$, noises $\sigma_i$, and test weights $\mu_i$, the exact cube minimax value—even allowing prompt-$i$ decisions to use all tagged observations—is $\sum_i \mu_i U_{F_i}(p_i h_i, \sigma_i, n)$.
3. *Minimax orientation error and single optimal test (`Walk.error_eq`, `accuracy_strict`):* Let $u = U_{\mathrm{guess}}(c,\sigma,n)$ and $e = 1 - u$. Then $e = \frac{1}{2}\sum_w \min\{L_1(w), L_0(w)\}$, with $u > 1/2$ when $n>0, c>0, \sigma<1/2$. The likelihood-ratio test with an independent fair tie coin attains $u$ in both worlds simultaneously, and by affine monotonicity of utility in correctness (`Stakes.ranking_identity`), the *same* fitted guesses simultaneously attain the minimax optimum at every fixed deployment pressure.

### 4.2 Gap-Dependent Preference Links

For a single prompt with gap-dependent win probability $g(R_\theta(A) - R_\theta(B))$ and joint law $P_t(y)$ over $y = (A,B,\ell)$, exchanging risky response names in the pair exchanges $P_1$ and $P_0$, so the equalizer and affine ranking identity still hold (`Gap.equalizer`, `Gap.gap_exact`). With $\rho_g = \sum_y \sqrt{P_1(y)P_0(y)}$, $e_n \le \rho_g^n/2$, proving a finite turnover-free sample threshold whenever $\rho_g < 1$ (`Gap.sample_boundary`).

**Proposition 2 (Exact lossless compression criterion).** On reachable observations ($P_1(y)+P_0(y) > 0$), a tag $d$ admits world-independent regeneration within every fiber—preserving the attainable menu at every horizon—iff
$$d(i) = d(j) \;\Longrightarrow\; P_1(i)P_0(j) = P_0(i)P_1(j)$$
(`Gap.lossless_iff`, `Gap.same_menu`). Under logistic feedback, collapsing first-response wins on $(\text{first risky}, \text{abstain})$ and $(\text{abstain}, \text{second risky})$ requires $g(a)g(-a) = g(b)g(-b)$, which fails whenever $b > a$ (`Gap.loses`).

---

## 5. Minimax Curves and Turnover Threshold for the Forced Ordinal Proxy

The *fixed-gap, forced two-orientation proxy* assigns scores $(0, +1, -1)$ to abstention, guessed winner, and guessed loser. For any ordered deployed profile $(p_0, p_+, p_-)$ with $p_+ \ge p_-$, set
$$H = (a+b)u - b = a - (a+b)e, \qquad L = a - (a+b)u.$$
The exact minimax expected true reward is $H p_+ + L p_-$ (`Stakes.ranking_exact`, `Stakes.scaling`), corresponding to ascending population profile $(L, 0, H)$.

For hard KL-constrained optimization, put $z = e^{-\beta} \in [0,1]$ and $D(z) = r + sz + rz^2$:
$$p_z = \frac{(sz, r, rz^2)}{D(z)}, \qquad k(z) = D_{\mathrm{KL}}(p_z \,\|\, \pi_0), \qquad W(K) = \frac{r(H + Lz^2)}{D(z)}, \qquad k(z) = \min\{K, -\log r\}.$$
For iid best-of-$N$ ($N = m+1$),
$$W_N = H\bigl[1 - (1-r)^N\bigr] + L r^N, \qquad W_{N+1} - W_N = r(1-r)\bigl[H(1-r)^m - L r^m\bigr], \qquad \lim_{N\to\infty} W_N = H.$$

**Theorem 4 (Shared finite-sample turnover law for KL and best-of-$N$).** Assume informative data ($n>0, c>0, \sigma<1/2$), so $u > 1/2$ and $L < 0$.
1. *Rising regime ($H \ge 0 \iff e \le a/(a+b)$):* $W(K)$ strictly increases on $[0, -\log r]$ and is constant thereafter (`Stakes.no_collapse`); $W_N$ strictly increases at every $N \ge 1$ (`Stakes.search_rises`).
2. *Turnover regime ($H < 0 \iff e > a/(a+b)$):*
   - *KL peak:* $sH + 2r(H-L)z_* - sLz_*^2 = 0$ has a unique root $z_* \in (0,1)$, and $W(K)$ strictly increases on $[0, K_*]$ and strictly decreases on $[K_*, -\log r]$, where $K_* = k(z_*)$ (`Stakes.critical`, `Stakes.collapse`). If $H < B$, then $W(K) < B$ iff $K > k((B-H)/(B-L))$ (`Stakes.below_ref`, `Stakes.crossing`).
   - *Best-of-$N$ peak:* With $t = \log((-L)/(-H)) / \log((1-r)/r) > 0$, $W_{N+1} - W_N$ is positive for $N-1 < t$, zero for $N-1 = t$, and negative for $N-1 > t$. Thus $W_2 > W_1$, and the earliest optimal draw count is $N_* = 1 + \lceil t \rceil$ (with $N_*+1$ tied when $t \in \mathbb{N}$) (`Stakes.search_first`, `Stakes.search_turn`, `Stakes.search_peak`).
3. *Single sample boundary (`Stakes.data_boundary`, `Stakes.joint_turn`):* There exists a unique minimal $n_{\min} \ge 1$ such that $e_n \le a/(a+b)$ for all $n \ge n_{\min}$ and $e_n > a/(a+b)$ for $1 \le n < n_{\min}$. Both curves turn down below $n_{\min}$ and rise monotonically at and above $n_{\min}$.

---

## 6. The Minimax Pessimistic Learner and Dominance

Allowing *any* deployed policy in $D_{\mathrm{KL}}(p \,\|\, \pi_0) \le K$ per transcript yields terminal menu $F_K$ and exact minimax value $U_K = U_{F_K}(c,\sigma,n)$. At posterior likelihood weights $(x,y)$, maximizing the evidence-weighted posterior utility vector $f_{x,y} = (0, ax-by, ay-bx)$ over the KL ball (`Reference.solve`), ordering risky masses, and applying random pre-training relabeling attains $U_K$. At unrestricted deployment, the leaf rule is Chow's reject rule (Bartlett and Wegkamp, 2008), comparing *leaf* error—rather than average error—to $a/(a+b)$.

**Theorem 5 (Pessimistic frontier, robustness equivalence, plateau, and dominance).** Put $K_0 = -\log s$, $K_1 = -\log r$, and $E_n = [b\sigma^n < a(1-\sigma)^n]$.
1. *Monotonicity and robustness saddle (`Stakes.frontier_exact`, `Stakes.noncollapse`, `Stakes.robust_saddle`, `Stakes.robust_minimax`):* $U_K$ is attainable, nondecreasing in $K$, and satisfies $U_K \ge U_0 = B$. At each leaf with $x \ge y$, maximizing $p \cdot f_{x,y}$ is equivalent to maximin optimization over $\{(u',v') \ge 0 : u'+v' = x+y,\; v' \le y\}$ (a model-derived total-variation ball of radius $\min(x,y)/(x+y)$ around the hard prediction after normalization).
2. *Unrestricted positivity and baseline improvement (`Stakes.positive_iff`, `Stakes.beats_reference`, `Stakes.retained`):* $U_\infty > 0 \iff c > 0 \land E_n$; $U_K > B \iff K > 0 \land (b > a \lor (c > 0 \land E_n))$; and for $K > 0$, $U_K - B \ge \frac{K}{K + \max(K_0,K_1)}(U_\infty - B)$.
3. *Exact first plateau (`Stakes.plateau_iff`):* For $0 < c < 1$, $U_K = U_\infty \iff (b > a \Rightarrow K \ge K_0) \land (E_n \Rightarrow K \ge K_1)$.
4. *Dominance over the ordinal learner (`Stakes.robust_dominates`, `Stakes.dominance_iff`, `Stakes.strict_gap`, `Stakes.aligned`):* $U_K \ge W(K)$ for all $K \ge 0$. For $c < 1$, strict inequality holds iff $K > 0$ and $b > a$, with
   $$U_K - W(K) \ge (1-c)^n \frac{(b-a)rs(1-z)^2}{2 D(z)}, \qquad k(z) = \min\{K, -\log r\}.$$
   At $a = b$, $U_K = W(K)$ for every $K \ge 0$.

---

## 7. Uniform Finite-Sample Scaling Across Both Noise Endpoints

Set $\rho = 1 - c + 2c\sqrt{\sigma(1-\sigma)}$, $q = \sqrt{\sigma/(1-\sigma)}$, and
$$J_n = \frac{\rho^n}{1 + \sqrt{2q(1-\rho)n/\rho}}.$$

**Theorem 6 (Uniform two-sided testing error and constrained regret bounds).** For the raw experiment, $c \le 2/3$ (`Source.coverage_lazy`). Throughout $0 \le c \le 2/3$ and $0 \le \sigma \le 1/2$:
1. *Uniform testing error (`Walk.universal`, `Walk.noiseless`, `Walk.exponent`):*
   $$\frac{J_n}{64} \le e_n \le \frac{3 J_n}{2},$$
   with $e_n = (1-c)^n/2$ at $\sigma = 0$, $e_n = 1/2$ at $\sigma = 1/2$, and $\lim_{n\to\infty} n^{-1}\log e_n = \log\rho$ for every fixed $0 < \sigma < 1$.
2. *Constrained oracle regret (`Menu.sharp_loss`, `Stakes.regret_bounds`, `Stakes.regret_exponent`):* For any fair menu $F$ with oracle value $O$, blind value $C = h_F(1/2,1/2)$, and $A = O - x_0^*$,
   $$2(O-C)e_n \le O - U_F \le A e_n, \qquad \frac{(O-C)J_n}{32} \le O - U_F \le \frac{3 A J_n}{2}.$$
   For $F_\infty$, $2 a e_n \le a - U_\infty \le (a+b) e_n$ and $\lim_{n\to\infty} n^{-1}\log(a - U_\infty) = \log\rho$.

*Comparison with Zhou and Li (2018, Theorem 2.1):* In the tilted three-point channel, the third-moment-to-variance ratio is $|\log((1-\sigma)/\sigma)|$, unbounded as $\sigma \downarrow 0$, and their lower-bound variance scale condition can fail at small $c$ or near $\sigma = 1/2$. The lazy-walk proof (`Walk.transform`, `Heat.Step.uniform_upper`, `Heat.Step.uniform_lower`) attains fixed universal constants through both endpoints at the cost of $c \le 2/3$ and the constant-flip channel structure.

---

## 8. Active Oversight and the Price of Adapting

In the active game, each round selects a prompt and *any ordered pair*, observes one noisy vote, and pays one sample. The attainable menu equals choosing a prompt and receiving its $\sigma$-flipped bit (`active_simulation`, `Cube.pair_equivalence`), and the likelihood factors across prompts under adaptive policies (`Cube.update_joint`), yielding a factored dynamic program (`Cube.program_exact`).

**Theorem 7 (Active oversight laws, pressure switch, and adaptivity premium).** Let $T$ be the active minimax value and $U$ the offline minimax value for a common fair menu $F$ (or $U_K$ for $F_K$).
1. *General comparison (`Cube.bounds`, `Cube.gain`, `Cube.outperforms_iff`):* For arbitrary test weights $\mu$,
   $$U \le (1-h)^n C + \bigl[1-(1-h)^n\bigr]T, \qquad T \le U_F(1,\sigma,n), \qquad T > U \iff U_F(1,\sigma,n) > C.$$
2. *Exact pressure switch (`Stakes.information`, `Stakes.active_pressure`, `Cube.ready_iff`):*
   $$T > U_K \iff K > 0,\; n > 0,\; \sigma < \tfrac{1}{2},\; \text{and}\; (K < K_0 \lor E_n).$$
3. *Closed laws for uniform test weights (`Cube.noiseless_law`, `Cube.linear_upper`, `Cube.sparse`):* At $\sigma = 0$, $T = C + \frac{\min(n,d)}{d}(O-C)$ and $U = O - (1-h/d)^n(O-C)$. For general $\sigma \in [0,1/2]$, $T - C \le \frac{n}{d}(1-2\sigma)(O-C)$, with equality $T = \frac{n}{d}(1-2\sigma)O$ at $a = b$ for all $K \ge 0$ and $n \le d$.
4. *Certified strict adaptivity premium (`ExampleAdaptive.interactive_exact`, `ExampleAdaptive.committed_exact`, `ExampleAdaptive.premium`):* On $d = 2$ equally weighted prompts with $n = 4$, $\sigma = 1/4$, $(a,b) = (1,2)$, and unrestricted deployment, the adaptive value is $115/256$ versus at most $7/16 = 112/256$ for every randomized precommitted schedule, leaving a certified gap of $3/256$.

---

## 9. Matched Comparison, Executable Cutoff Arithmetic, and Numerical Contract

### 9.1 Worked Five-Prompt Instance and Stakes-Only Flip

Take $d=5$, $n=1$, $r=1/4$ ($s=1/2$), $\sigma=13/42$, $a=1$, $b=2$. Then $c=1/8$, $u=11/21$ ($e=10/21 > 1/3$), and $B = -1/4$ (`ExampleCollapse.{coverage,learned,peak,crash,raw}`):

| Decision Rule | Exact Worst-Case Expected Reward |
|---|---:|
| Reference baseline ($K=0$, $N=1$) | $-1/4$ |
| Ordinal KL at unique peak $K_* = k(3/4)$ | $-12/49$ |
| Ordinal KL at saturation ($K \ge \log 4$) | $-3/7$ |
| Ordinal Best-of-2 (unique peak) | $-25/112$ |
| Ordinal Best-of-3 | $-115/448$ |
| Pessimistic minimax at saturation | $+1/112$ |

The KL curve falls below baseline iff $K > k(5/9)$. Changing only $b=2$ to $b=1$ leaves every strict ordering, every raw-history probability, class size $32$, noise $\sigma=13/42$, and accuracy $u=11/21$ unchanged, yet flips $H$ from $-3/7 < 0$ to $+1/21 > 0$, making both curves strictly increasing (`ExampleCollapse.matched`).

### 9.2 Executable Natural-Number Recurrence and Exact Cutoff

For rational channel probabilities $(X/T, Y/T, Z/T)$ ($T=X+Y+Z>0$, $Y \ge Z$), the natural-number recurrence $M_0(k) = Z^k$, $M_{j+1}(0) = X M_j(0) + 2 M_j(1)$, $M_{j+1}(k) = X M_j(k) + M_j(k+1) + YZM_j(k-1)$ ($k>0$) satisfies $2 T^n e_n = M_n(0)$ (`Walk.margin_spec`, `Walk.margin_error`). For $(X,Y,Z) = (294, 29, 13)$ ($T=336$), `ExampleCollapse.cutoff` certifies by kernel reduction:
- $n = 11$: $2 \cdot 336^{11} e_{11} = 4{,}200{,}059{,}206{,}530{,}614{,}286{,}980{,}197{,}056$ ($e_{11} \approx 0.340795 > 1/3$),
- $n = 12$: $2 \cdot 336^{12} e_{12} = 1{,}376{,}763{,}185{,}724{,}117{,}589{,}985{,}761{,}270{,}656$ ($e_{12} \approx 0.332474 < 1/3$).

Thus $n = 12$ is the exact first turnover-free sample count.

### 9.3 Numerical Contract for the KL Inverse

In Lean, `Reference.inverse` is a classical real-valued existence proof. For rational scores $f$ and reference $q$, a certified numerical solver identifies $\argmax f$ exactly, returns $q$ at $K=0$ and $q(\cdot\mid\argmax f)$ at certified saturation, brackets $\beta$ in the interior by dovetailed doubling with interval-arithmetic KL enclosures, and refines with two parallel interior trisection probes (strict monotonicity resolves at least one probe even on exact equality). Keeping a feasible lower bracket of width $\le \varepsilon$ bounds $\ell_1$ policy error by $D\varepsilon$ (plus evaluation error), where $D = \max_i f_i - \min_i f_i$. Near an undecided saturation boundary, checking whether off-top mass is $\le \delta/2$ certifies $\ell_1$ distance $\le \delta$ to all later tilts. This contract is an algorithmic specification outside the Lean proof.

---

## 10. Limitations and Scope

1. **Model scope:** The statistical theorems govern the specified $d$-prompt cube with abstention, constant-flip noise, pre-collection fixed pressure, and known parameters $(r,a,b,\sigma)$. They do not validate a model of deployed frontier RLHF pipelines or analyze data-dependent choice of $K$ or $N$.
2. **Channel restrictions:** Theorem 6 requires $c \le 2/3$ and the three-point constant-flip channel (excluding fully observed active draws $c=1$ and general gap-dependent links). Section 4.2 is single-prompt.
3. **Robustness scope:** Theorem 5(1)'s total-variation ball is derived from the exact known likelihood law and gives neither frequentist coverage nor misspecification guarantees.
4. **Computability:** `Walk.margin` and the sample cutoff are executable in Lean, whereas `Reference.inverse` is classical and Section 9.3 is an unformalized numerical specification.

---

## 11. Machine-Checked Verification (Lean 4)

All formal theorems and certifications in Sections 2–9 (excluding the explicit hand-reference calculation in Proposition 1(1) and the numerical specification in Section 9.3) are machine-checked in Lean 4.33.0 under `--trust=0` with pinned public `mathlib` (`v4.33.0`). Running `./run.sh` builds all 43 project modules under `moreLeanArgs = ["--trust=0"]` and runs `Audit.lean` (`Seinari.auditProject`), verifying 1,431 declarations (1,034 theorems including auxiliaries) with zero `sorry`, `admit`, `native_decide`, `unsafe`, or custom axioms, depending only on `Quot.sound`, `Classical.choice`, and `propext`.

| Manuscript Result | Lean Module(s) | Exact Lean Declarations |
|---|---|---|
| Proposition 1 | `Reversals.lean` | `Reversals.four`, `Reversals.trace_limit`, `Reversals.arbitrary_reversals` |
| Theorem 1 | `Shape.lean`, `Transfer.lean`, `BestShape.lean`, `Joint.lean` | `Shape.peel`, `Shape.gibbs_transfer`, `Shape.bon_transfer`, `Shape.gibbs_sharp`, `Shape.bon_sharp`, `Shape.peak_iff`, `Shape.atMost_iff` |
| Theorem 2 | `Experiment.lean`, `Active.lean` | `Menu.Exact`, `Menu.saddle`, `active_value`, `adaptive_minimax`, `adaptive_strict_iff` |
| Theorem 3 | `Policy.lean`, `Feedback.lean`, `Testing.lean`, `Prompts.lean`, `Walk.lean` | `Source.raw_equivalent`, `test_exact`, `Survey.exact`, `Source.training_exact`, `Walk.error_eq`, `accuracy_strict`, `Stakes.ranking_identity` |
| Proposition 2 | `Gap.lean` | `Gap.equalizer`, `Gap.gap_exact`, `Gap.sample_boundary`, `Gap.lossless_iff`, `Gap.same_menu`, `Gap.loses` |
| Theorem 4 | `KL.lean`, `TiltSolver.lean`, `Ranking.lean`, `Pressure.lean`, `Turn.lean`, `BestOf.lean`, `Transition.lean` | `Reference.solution`, `Stakes.collapse`, `Stakes.no_collapse`, `Stakes.below_ref`, `Stakes.search_turn`, `Stakes.search_peak`, `Stakes.search_rises`, `Stakes.joint_turn` |
| Theorem 5 | `Robust.lean`, `Threshold.lean`, `Plateau.lean`, `Dominance.lean` | `Stakes.robust_saddle`, `Stakes.robust_minimax`, `Stakes.positive_iff`, `Stakes.beats_reference`, `Stakes.plateau_iff`, `Stakes.dominance_iff`, `Stakes.strict_gap` |
| Theorem 6 | `LazyWalk.lean`, `Affinity.lean`, `Scale.lean`, `Information.lean`, `Exponent.lean`, `Oracle.lean` | `Source.coverage_lazy`, `Walk.universal`, `Walk.exponent`, `Menu.sharp_loss`, `Stakes.regret_bounds`, `Stakes.regret_exponent` |
| Theorem 7 | `Chosen.lean`, `AdaptiveCube.lean`, `Allocation.lean`, `QueryBudget.lean`, `Confidence.lean`, `Comparison.lean`, `PressureGain.lean`, `ActiveLaw.lean`, `ExampleAdaptive.lean` | `Cube.pair_equivalence`, `Cube.program_exact`, `Cube.bounds`, `Cube.outperforms_iff`, `Stakes.active_pressure`, `Cube.noiseless_law`, `Cube.sparse`, `ExampleAdaptive.premium` |
| Section 9 | `ExampleCollapse.lean`, `Boundary.lean` | `ExampleCollapse.{coverage,learned,peak,crash,raw,matched,cutoff}`, `Walk.margin_error` |

---

## References

See [LITERATURE.md](LITERATURE.md) for annotated links and theorem-level comparisons against all 39 cited primary sources: Aminian et al. (ICLR 2026); Aouad, El Gadarri, and Farias (arXiv:2609.38526, 2026); Bartlett and Wegkamp (JMLR 2008); Beirami et al. (ICML 2025); Chen, Lin, and Zhou (JMLR 2015); Coste et al. (ICLR 2024); Eisenstein et al. (COLM 2024); Fluri et al. (ICML 2025); Franc, Prusa, and Voracek (JMLR 2023); Gao, Schulman, and Hilton (ICML 2023); Garcia-Puente, Sottile, and Zhu (MEGA 2011); Gui et al. (arXiv:2610.34375, 2026); Hahami et al. (arXiv:2606.09073, 2026); Hanneke, Wang, and Xu (arXiv:2608.15402, 2026); Huan and Marzouk (arXiv:1604.08320, 2016); Huang et al. (ICML 2025); Karp, Vishnyakova, and Zhang (arXiv:2408.01755v2, 2025); Karwowski et al. (ICLR 2024); Khalaf et al. (NeurIPS 2025); Kim et al. (ICML 2026); Kwa, Thomas, and Garriga-Alonso (NeurIPS 2024); Li et al. (arXiv:2612.26595, 2026); Mao and Tian (arXiv:2306.04659, 2023; arXiv:2404.18168, 2024); Monteiro Paes et al. (arXiv:2605.07105v2, 2026); OpenAI (2022); Rafailov et al. (NeurIPS 2023); Skalse et al. (NeurIPS 2022); Sriraman and Block (COLT 2026); Tamuz (Caltech lecture notes, 2020); Xie et al. (ICLR 2025); Xiong et al. (ICML 2024); Yang et al. (ISIT 2024); Yu, Wu, and Block (ICLR 2026); H. Zhao et al. (NeurIPS 2025); Q. Zhao et al. (ICLR 2026); Zhou and Li (arXiv:1812.11269, 2018); Zhu, Jiao, and Jordan (ICML 2023); Zhuang and Hadfield-Menell (NeurIPS 2020).
