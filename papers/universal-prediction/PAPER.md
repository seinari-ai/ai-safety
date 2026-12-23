# Can a Universal Predictor Learn Fair-Coin Odds on Every Random Sequence? Non-Convergence on Martin-Löf and Weakly 2-Random Sequences

**Seinari Research**  
December 2026

## Abstract

Solomonoff's convergence theorem guarantees that any universal lower semicomputable semimeasure $M$ predicts a fair coin with probability one. Lattimore and Hutter (2011, 2014) proved that no universal *mixture* converges on every Martin-Löf random sequence, observed that universal mixtures form a strict subclass of all universal (multiplicatively dominant) lower semicomputable semimeasures (Wood, Sunehag, and Hutter, 2011), and posed two open questions: (1) whether *any* universal lower semicomputable semimeasure converges on every Martin-Löf random fair-coin sequence, and (2) whether convergence holds on intermediate randomness classes below $2$-randomness, specifically weak $2$-randomness. We answer both questions negatively for every universal lower semicomputable semimeasure—simultaneously for the raw forecast $M(xb)/M(x)$ and the locally normalized forecast $M(xb)/(M(x0)+M(x1))$ of the observed next bit $b$—and locate the exact randomness threshold. For Question 1, we construct for every universal $M$ a left-c.e. Martin-Löf random sequence $\alpha$ and $\varepsilon > 0$ on which both forecasts exceed $\frac{1}{2}+\varepsilon$ at the same positions with strictly positive lower density. For Question 2, we construct for every universal $M$ and every $\delta > 0$ a sequence $\alpha$ that is simultaneously weakly $2$-random, Schnorr random relative to $0'$, and passes every limit test, on which both forecasts drop below $\delta$ at infinitely many common positions; each individual witness retains a strictly positive lower limit, so the infimum over witnesses is $0$ and unattained. The construction extends verbatim to every computable nondegenerate Bernoulli law $\mu_p$, yielding an unattained supremum $\max(p, 1-p)$ for the common undershoot. On the positive side, we formalize an exact $0'$-computable Hellinger martingale completion proving that every sequence computably random relative to $0'$ forces finite cumulative Hellinger and squared error and convergence of both forecasts to $\frac{1}{2}$. All four main theorems are machine-checked in Lean 4.33.0 across $113$ standalone modules ($1{,}880$ declarations, $1{,}345$ theorems) under `--trust=0`.

---

## 1. Introduction

A central guarantee of algorithmic probability [4, 17, 18] is that any universal lower semicomputable binary semimeasure $M$ converges to the true next-bit probabilities of any computable source with probability one. A natural question for safety and individual-history guarantees is whether this almost-sure guarantee upgrades to *every* individually admissible random sequence, namely every sequence passing Martin-Löf's universal randomness test [10].

Hutter and Muchnik [5] constructed a particular universal semimeasure that fails to converge on a Martin-Löf random fair-coin sequence. Lattimore and Hutter [8, 9] ruled out every universal *mixture* (both raw and normalized) with positive upper density of errors, while showing that every universal semimeasure converges on every $2$-random sequence (Martin-Löf random relative to $0'$). However, Wood, Sunehag, and Hutter [20] proved that universal mixtures form a strict subclass of all universal lower semicomputable semimeasures (defined by pointwise multiplicative domination). Accordingly, Lattimore and Hutter [9, §7, p. 18] left open two questions:

1. **Question 1.** Does there exist *any* universal lower semicomputable semimeasure $M$ whose next-bit conditional probability $M(\alpha{\upharpoonright}(n+1))/M(\alpha{\upharpoonright}n)$ converges to $1/2$ on every fair-coin Martin-Löf random sequence $\alpha$?
2. **Question 2.** For intermediate algorithmic randomness classes between Martin-Löf randomness and $2$-randomness—in particular *weak $2$-randomness*—does some (or every) universal lower semicomputable semimeasure converge on every sequence in the class?

We resolve both questions negatively for every universal lower semicomputable semimeasure, for raw and locally normalized forecasts simultaneously, and establish the sharp positive counterpart at $0'$-computable randomness:

- **Theorem A (Question 1, left-c.e. positive lower density).** For every universal $M$, a local-quota depth-first search produces a left-c.e. fair-coin Martin-Löf random sequence $\alpha$ and $\varepsilon > 0$ such that both the raw and normalized forecasts of the observed bit exceed $\frac{1}{2}+\varepsilon$ simultaneously on a set of positions of strictly positive *lower* density.
- **Theorem B (Question 2, weak $2$-randomness and $0'$-Schnorr randomness).** For every universal $M$ and every $\delta > 0$, a paid-cut round construction with proactive child reservations and true-stage oracle approximation produces a fair-coin sequence $\alpha$ that is simultaneously weakly $2$-random, Schnorr random relative to $0'$, and passes every limit test, on which both forecasts fall below $\delta$ at infinitely many common positions. Along every individual random sequence both lower limits remain strictly positive, so the infimum over witnesses is $0$ and unattained.
- **Theorem C (Computable Bernoulli sources).** The same paid-cut replay extends to every computable nondegenerate Bernoulli law $\mu_p$ ($0 < p < 1$) and either prescribed observed bit $x \in \{0,1\}$, giving an unattained supremum $\max(p, 1-p)$ for the limsup of the smaller simultaneous undershoot.
- **Theorem D (Sharp positive boundary).** Every sequence computably random relative to $0'$ forces summable Hellinger loss, summable joint squared error, and convergence of both raw and normalized forecasts to $1/2$ for every universal $M$, matching [7, Prop. 6.1.3] with an explicit exact martingale completion carrying ancestral slack.

### Table 1: Exact convergence boundary on fair-coin sequences

| Randomness class | Convergence? | Exact behavior (for every universal $M$) |
|---|---|---|
| Martin-Löf random | **No** (Thm. A) | Left-c.e. witness with both forecasts $> \frac{1}{2}+\varepsilon$ at positive lower density |
| Weakly $2$-random | **No** (Thm. B) | For every $\delta > 0$, witness with both forecasts $< \delta$ i.o.; $\inf \liminf = 0$ unattained |
| Demuth / limit-test passing | **No** (Thm. B) | Same joint witness passes all limit/Demuth tests (`PassLimits`) |
| $0'$-Schnorr random | **No** (Thm. B) | Same joint witness passes every $0'$-Schnorr test (`Schnorr`) |
| $0'$-Computably random | **Yes** (Thm. D) | Finite Hellinger & squared-error sum; both forecasts $\to \frac{1}{2}$ |
| $2$-Random ($0'$-ML random) | **Yes** ([9], Thm. D) | Implied by $0'$-computable randomness |

### Table 2: Verification map (Lean 4.33.0, `--trust=0`, 113 modules, 1,880 declarations, 1,345 theorems)

| Paper statement | Primary Lean modules | Audited Lean constants |
|---|---|---|
| Theorem A (Question 1, left-c.e., positive lower density) | `Published`, `LeftCE`, `Theorem`, `EffectiveTest` | `UniversalPrior.published`, `question_one`, `nonconvergence_leftCE` |
| Theorem B (Question 2, weak 2-random & $0'$-Schnorr) | `WeakFinal`, `SchnorrFinal`, `MaskedFinal`, `SchnorrBridge` | `UniversalPrior.Weak.simultaneous`, `sharp`, `question_two`, `joint_simultaneous`, `joint_sharp`, `joint_question_two` |
| Theorem C (Computable Bernoulli sharp undershoot) | `WeightedFinal`, `WeightedExtrema`, `WeightedSystem` | `UniversalPrior.Weighted.bernoulli_joint`, `joint_simultaneous`, `joint_sharp`, `gap_lub` |
| Theorem D (Positive boundary at $0'$-computable randomness) | `JumpForecast`, `Hellinger`, `JumpLimit`, `TrueStages` | `UniversalPrior.JumpRandom.forecasts`, `Hellinger.completion`, `Oracle.LimitReal.computable` |

---

## 2. Preliminaries and Definitions

Write $\{0,1\}^*$ for finite binary strings, $\emptyset$ for the empty string, $|x|$ for the length of $x$, and $[x] := \{\alpha \in \{0,1\}^{\mathbb{N}} : \alpha{\upharpoonright}|x| = x\}$ for the clopen cylinder generated by $x$. Let $\lambda$ denote the fair-coin measure on $\{0,1\}^{\mathbb{N}}$, with $\lambda([x]) = 2^{-|x|}$.

**Definition 1 (Universal lower semicomputable semimeasure).** A function $M : \{0,1\}^* \to \mathbb{R}$ is a *binary semimeasure* if $M(x) \ge 0$, $M(\emptyset) \le 1$, and $M(x0) + M(x1) \le M(x)$ for all $x$. It is *lower semicomputable* if $\{(x, q) \in \{0,1\}^* \times \mathbb{Q} : q < M(x)\}$ is computably enumerable. It is *universal* if for every lower semicomputable semimeasure $S$ there exists $c > 0$ such that $c\,S(x) < M(x)$ for all $x$ (equivalent to non-strict domination $c\,S(x) \le M(x)$ by `UniversalPrior.universal_iff`).

Along $\alpha \in \{0,1\}^{\mathbb{N}}$ at position $n$ (with prefix $x = \alpha{\upharpoonright}n$ and observed bit $b = \alpha_n$), define the **raw** and **locally normalized** forecasts:

$$r_M(\alpha, n) := \frac{M(xb)}{M(x)}, \qquad q_M(\alpha, n) := \frac{M(xb)}{M(x0) + M(x1)}.$$

Always $0 < r_M(\alpha, n) \le q_M(\alpha, n) \le 1$.

**Definition 2 (Randomness notions).** Under a computable probability measure $\mu$ (defaulting to $\lambda$):
- **Left-c.e.:** $\sum_{n=0}^\infty \alpha_n 2^{-(n+1)}$ has a computably enumerable strict lower rational cut (`LeftCE`).
- **Martin-Löf random:** $\alpha$ avoids every uniformly c.e. open test $(U_j)$ with $\mu(U_j) \le 2^{-j}$ (`PassesTests`), equivalently $\sup_n M(\alpha{\upharpoonright}n)/\mu(\alpha{\upharpoonright}n) < \infty$ (`fairRandom_iff`).
- **Weakly $2$-random:** $\alpha$ belongs to no null intersection $\bigcap_j U_j$ of a uniformly c.e. sequence of open sets (`WeakTwo`).
- **$0'$-Schnorr random:** $\alpha$ avoids every uniformly $0'$-c.e. open test $(G_j)$ with $\mu(G_j) \le 2^{-j}$ and uniformly $0'$-computable measures (`SchnorrBridge.lean`, [14, Def. 5.1]).
- **$0'$-Computably random:** $\alpha$ keeps bounded every nonnegative exact fair martingale $T$ with $T(\emptyset) \le 1$ whose values are uniformly $0'$-computable to arbitrary rational precision (`JumpRandom`).

---

## 3. Question 1: Local-Quota Search and Positive-Density Overshoot

**Theorem A (Negative resolution of Question 1; Lean: `UniversalPrior.published`, `UniversalPrior.question_one`).** *For every universal lower semicomputable binary semimeasure $M$, there exist a left-c.e. fair-coin Martin-Löf random sequence $\alpha \in \{0,1\}^{\mathbb{N}}$ and $\varepsilon > 0$ such that*

$$E_{M,\alpha,\varepsilon} := \left\{ n \in \mathbb{N} : r_M(\alpha, n) > \frac{1}{2} + \varepsilon \;\text{ and }\; q_M(\alpha, n) > \frac{1}{2} + \varepsilon \right\}$$

*satisfies $\liminf_{N\to\infty} |E_{M,\alpha,\varepsilon} \cap \{0,\dots,N-1\}|/N > 0$. In particular, neither $r_M(\alpha, n)$ nor $q_M(\alpha, n)$ converges to $1/2$.*

*Proof.* Write $r(x) := M(x)/\lambda([x])$ and fix a computable nondecreasing rational approximation $r_s(x) \uparrow r(x)$. For each $i \ge 1$, set block length $k := 2i + 1$, alphabet size $m := 2^k$, last digit $L := m - 1$, and quota $d_i := 5/m$. Run a depth-first search on block-aligned nodes from $\emptyset$, visiting children $x0, \dots, xL$ in increasing order. Let $P_s(x)$ be the $\lambda$-mass marked inside $[x]$ through stage $s$ and $p_s(x) := P_s(x)/\lambda([x])$. At stage $s$: (1) if any open node $x$ on the stack has $r_s(x) > 2 + p_s(x)$, close the shallowest such node and discard frames below it; (2) else if the top node has exhausted all $m$ children, close it; (3) else enter its next child $xa$, marking and immediately closing $xL$ if $a = L$ and $p_s(x) + 1/m \le d_i$.

By bottom-up induction on the finite visited tree at stage $s$, every entered unmarked node satisfies $p_s(x) \le d_i$, so the union $D_i$ of marked cylinders has $\lambda(D_i) \le d_i$. Form the lower semicomputable semimeasure $S(x) := \sum_{i=1}^\infty (2^{-i}/d_i)\lambda([x] \cap D_i)$ (with $S(\emptyset) \le 1$). Universality yields $c > 0$ with $M \ge cS$; fix $i$ so that $c \cdot 2^{-i}/d_i = c \cdot 2^{i+1}/5 > 3$, so every marked node has $r(x) > 3$. By induction in chronological order of closure using $B(x) := M(x) - 2\lambda([x]) - P(x)$, every closed node satisfies $r(x) > 2 + p(x)$. Thus $\emptyset$ never closes (since $r(\emptyset) \le 1$), and following the unique permanently open child at each level produces an infinite branch $\alpha$. Closed cylinders equal $\{\beta : \beta <_{\mathrm{lex}} \alpha\}$, so $\alpha$ is left-c.e.; at every block prefix $r(x) \le 2 + d$, so $r(\alpha{\upharpoonright}n) \le m(2+d)$ everywhere and $\alpha$ is Martin-Löf random.

Whenever $\alpha$ steps from $x$ to $xL$, $xL$ was left unmarked, so earlier closed siblings carried $\sum_{a < L} p(xa) > 4$, forcing $m r(x) \ge \sum_{a < L} r(xa) > 2(m-1) + 4$ and $r(x) > 2 + 2/m$. Whenever $\alpha$ steps from $z$ to $za$ with $a < m/4$, all marks inside $z$ lie in unmarked children $0, \dots, a$, so $r(z) \le 2 + (a+1)d/m \le 2 + 5/(4m)$. Across any pair $aL$ ($a < m/4$), $r$ rises by more than $3/(4m)$ over $k$ bits before crossing $2 + 2/m$, yielding a single bit step $y \to yb$ with $r(y) \le 2 + 2/m$ and $r_M(\alpha, |y|) = r(yb)/(2r(y)) > \frac{1}{2} + \frac{3}{16k(m+1)}$ (and $q_M \ge r_M$). Normality on both parities of disjoint block pairs yields lower bit density at least $1/(4km) > 0$. (The Lean proof in `Published.lean` certifies strictly positive lower density via the single pair $0L$ on disjoint block pairs.) $\square$

---

## 4. Question 2: Paid-Cut Rounds and Weak 2-Randomness

**Theorem B (Negative resolution of Question 2 for weak $2$-randomness and $0'$-Schnorr randomness; Lean: `UniversalPrior.Weak.simultaneous`, `sharp`, `question_two`, `joint_simultaneous`, `joint_sharp`, `joint_question_two`).** *For every universal lower semicomputable binary semimeasure $M$ and every $\delta > 0$, there exists a fair-coin sequence $\alpha \in \{0,1\}^{\mathbb{N}}$ that is simultaneously weakly $2$-random, Schnorr random relative to $0'$, and passes every limit test (`PassLimits`), such that:*

1. *Infinitely many common positions $n$ satisfy $r_M(\alpha, n) < \delta$ and $q_M(\alpha, n) < \delta$.*
2. *Both lower limits satisfy $0 < \liminf_n r_M(\alpha, n) < \delta$ and $0 < \liminf_n q_M(\alpha, n) < \delta$.*

*Even allowing the choice of raw versus normalized forecast to depend on $\alpha$, no universal $M$ converges on all weakly $2$-random (or all $0'$-Schnorr random) sequences.*

*Proof outline (complete proof in `PAPER.tex` §§4–5; mechanized in `WeakFinal.lean`, `SchnorrFinal.lean`, `MaskedFinal.lean`).* For each $i \ge 1$, set $t = 2^{-2i}$ and $\rho = t/16$, and enumerate demands for a semimeasure $V_i$ across dovetailed rounds $(u, s)$ starting from $(\emptyset, 1)$. A paid cut at $y$, certified by $M(y0) > ts\lambda([y])$, permanently removes $[y]$ from the current round and spawns an independent round at $y1$ of scale $2(1-\rho)s$. Each batch installation on $B = [z] \cap A$ at a fresh depth issues demands $s\lambda([y])$ at $y$ and proactive reservations $s\lambda([y1])$ at $y1$ while temporarily banning $B \setminus \bigcup_{y \in B} E_y$, where $E_y := [y0^{\log_2(1/\rho)}] \subset [y0]$ has relative mass $\rho$. A moving proof measure $R$ (starting at $\lambda$ and transferring the free mass $(1-\rho)s\lambda([y])$ of $[y] \setminus E_y$ uniformly onto $[y1]$ upon payment) certifies $V_i(\emptyset) \le 1$.

Form $V = \sum_{i \ge 1} 2^{-i} V_i$, obtain $c > 0$ with $M \ge cV$, and choose $i$ with $2^{1-i}/c < \delta$. Letting $a = \inf_{(u,s)} M(u)/(s\lambda([u])) \in [0,1]$, any round with ratio $< a + t/2$ must have positive surviving closed reservoir $H$ ($\lambda(H) > 0$), because otherwise disjoint maximal cut cylinders covering at least $1 - \rho/8$ of $[u]$ would force $M(u)/(s\lambda([u])) \ge (1 - \rho/8)(t + (1-\rho)a) > a + t/2$. Inside this surviving round, every effectively closed $P$ with $\lambda(P \cap H) > 0$ admits an arbitrarily deep unpaid batch word $y$ with $\lambda(P \cap H \cap E_y) > 0$ and $M(y0) \le ts\lambda([y])$. Fusion against all effectively $\Pi^0_2$ null classes yields a weakly $2$-random $\alpha$ crossing infinitely many unpaid edges $y \to y0$, where $M(y1) \ge c 2^{-i-1} s \lambda([y])$ gives $r_M(\alpha, |y|) \le q_M(\alpha, |y|) \le M(y0)/M(y1) \le 2^{1-i}/c < \delta$. Each individual random path satisfies $r_M \ge c_\lambda/(2C_\alpha) > 0$, keeping both lower limits strictly positive.

---

## 5. Upgrade to $0'$-Schnorr Randomness and Computable Bernoulli Sources

Upgrading from weak $2$-randomness to $0'$-Schnorr randomness and limit tests replaces effectively closed conditions with $0'$-approximable closed sets (`KClosed`, [14, Def. 5.1]), simulates $0'$-oracle programs via an injective enumeration $k_0, k_1, \dots$ of $0'$ (creating infinitely many true stages where all undefined requests are simultaneously idle), removes all inter-priority resets, and has newly installed higher-priority trials mask out the entire frozen domains of active lower-priority trials (`MaskedReplay.lean`, `MaskedStable.lean`). Undefined requests may act infinitely often without creating permanent trials, blocking any $0'$-Schnorr cover while preserving the exact funding and positive-reservoir arguments.

**Theorem C (Computable Bernoulli sources and sharp common undershoot; Lean: `UniversalPrior.Weighted.bernoulli_joint`).** *Let $0 < p < 1$ with both $p$ and $1-p$ lower semicomputable, and write $s_n := \mu_p(\alpha_n \mid \alpha_{<n})$. For every universal $M$, every target bit $x \in \{0,1\}$, and every $\delta > 0$, there exists $\alpha \in \mathrm{Joint}(\mu_p)$ ($\mu_p$-weakly-$2$-random, $\mu_p$-$0'$-Schnorr random, and $\mu_p$-limit-test passing) with infinitely many $n$ satisfying $\alpha_n = x$, $r_M(\alpha, n) < \delta$, and $q_M(\alpha, n) < \delta$. Consequently,*

$$\sup_{\alpha \in \mathrm{Joint}(\mu_p)} \limsup_{n \to \infty} \min\bigl(s_n - r_M(\alpha, n),\; s_n - q_M(\alpha, n)\bigr) = \max(p, 1 - p),$$

*and this supremum is unattained.*

The construction uses a paired early block of $i + 3$ copies of $x$ followed by $i + 3$ copies of $1 - x$ (relative mass $\rho = (p(1-p))^{i+3} \le 4^{-(i+3)}$), restart scales $R_k = ((1-\rho)/\mu_p(1-x))^k$ obeying $R_k\rho + R_{k+1}\mu_p(1-x) = R_k$, and mass-based chunk spacing (`WeightedSystem.lean`, `MaskedGeometry.lean`).

---

## 6. The Sharp Positive Boundary: $0'$-Computable Randomness

**Theorem D (Convergence under $0'$-computable randomness; Lean: `UniversalPrior.JumpRandom.forecasts`).** *Let $M$ be any universal lower semicomputable binary semimeasure, and put $p_b(x) := M(xb)/M(x)$ and $h_M(x) := (\sqrt{p_0(x)} - \sqrt{1/2})^2 + (\sqrt{p_1(x)} - \sqrt{1/2})^2$. For every fair-coin sequence $\alpha$ that is computably random relative to $0'$ (`JumpRandom`),*

$$\sum_{n=0}^\infty h_M(\alpha{\upharpoonright}n) < \infty, \qquad \sum_{n=0}^\infty \Bigl[\bigl(p_0(\alpha{\upharpoonright}n) - \tfrac{1}{2}\bigr)^2 + \bigl(p_1(\alpha{\upharpoonright}n) - \tfrac{1}{2}\bigr)^2\Bigr] < \infty,$$

*and $\lim_{n\to\infty} r_M(\alpha, n) = \lim_{n\to\infty} q_M(\alpha, n) = 1/2$.*

*Proof.* Set $S(x) := \sqrt{r(x)}(1 + A(x)/2)$ where $A(x) := \sum_{z \sqsubset x} h_M(z)$. Because $p_0 + p_1 \le 1$ gives $(\sqrt{p_0} + \sqrt{p_1})/\sqrt{2} \le 1 - h_M/2$, $S$ is a nonnegative supermartingale with $S(\emptyset) \le 1$ (`Hellinger.super`). Adding all ancestral slacks $\Delta(z) := S(z) - \frac{1}{2}(S(z0) + S(z1)) \ge 0$ produces an exact fair martingale $T(x) := S(x) + \sum_{z \sqsubset x} \Delta(z) \ge S(x)$ (`Hellinger.completion`). Because $M$ is lower semicomputable and strictly positive, $T$ is uniformly $0'$-computable via limit-to-oracle conversion (`Oracle.LimitReal.computable`, `Hellinger.effective`). On any $0'$-computably random $\alpha$, $T(\alpha{\upharpoonright}n) \le C$ and $r(\alpha{\upharpoonright}n) \ge c_\lambda > 0$ force $A(\alpha{\upharpoonright}n) \le 2C/\sqrt{c_\lambda}$, giving $\sum_n h_M < \infty$, hence $\sum_n [(p_0 - 1/2)^2 + (p_1 - 1/2)^2] \le 4\sum_n h_M < \infty$ and convergence of both forecasts to $1/2$. $\square$

---

## 7. Scope, Quantifier Structure, and Open Directions

- **Order of quantifiers.** In Theorems B and C, the witness $\alpha$ depends on both $M$ and $\delta$. Along any fixed random sequence, $M/\mu$ is bounded above and away from zero, forcing a strictly positive sequence-dependent floor on both forecasts.
- **Almost-sure vs. individual-history guarantees.** Solomonoff's probability-one convergence theorem and finite expected squared-error bound remain valid; the counterexamples have measure zero while passing Martin-Löf, weak $2$-, Demuth, and $0'$-Schnorr randomness tests.
- **Scope of the boundary.** Theorems B and D pinpoint the transition on the standard relativized hierarchy between $0'$-Schnorr randomness and $0'$-computable randomness. Non-standard intermediate notions (such as Oberwolfach or strong density randomness [7, §8.2]) and general non-i.i.d. computable sources lie outside this standalone package.

---

## References

1. B. Bauwens and G. Kuznetsov. Solomonoff induction of selected bits and online classification. arXiv:2610.18632, 2026.
2. R. G. Downey and D. R. Hirschfeldt. *Algorithmic Randomness and Complexity*. Springer, 2010.
3. A. Ebtekar, M. Hutter, and D. J. Sutherland. Understanding generalization requires universal induction. arXiv:2609.34458, 2026.
4. M. Hutter. *Universal Artificial Intelligence: Sequential Decisions Based on Algorithmic Probability*. Springer, 2005.
5. M. Hutter and A. Muchnik. On semimeasures predicting Martin-Löf random sequences. *Theoretical Computer Science*, 382(3):247–261, 2007. arXiv:0708.2319.
6. S. M. Huttegger, S. Walsh, and F. Zaffora Blando. Algorithmic randomness and the weak merging of computable probability measures. arXiv:2504.00440, 2025.
7. D. Kusum. *Inductive Success of Semimeasures on Random Sequences*. PhD thesis, Carnegie Mellon University, July 2025. DOI:10.1184/r1/33879319.
8. T. Lattimore and M. Hutter. On Martin-Löf convergence of Solomonoff's mixture. In *Algorithmic Learning Theory (ALT 2011)*, LNCS 6925, pages 398–412. Springer, 2011.
9. T. Lattimore and M. Hutter. On Martin-Löf (non-)convergence of Solomonoff's universal mixture. Journal manuscript, April 2014. `https://www.hutter1.net/publ/mnonconvx.pdf`.
10. P. Martin-Löf. The definition of random sequences. *Information and Control*, 9(6):602–619, 1966.
11. A. Milovanov. Predictions and algorithmic statistics for infinite sequence. arXiv:2005.03467, 2020.
12. K. Miyabe. Algorithmic randomness and optimal prediction. Preprint, 2013; see also *AGI 2019*, pages 122–131.
13. A. Nies. *Computability and Randomness*. Oxford University Press, 2009.
14. A. Nies and P. Shafer. Randomness notions and reverse mathematics. arXiv:1808.02746, 2018.
15. A. Saarinen. *Limits of Solomonoff Induction*. MSc thesis, ILLC, University of Amsterdam, 2025.
16. C.-P. Schnorr. *Zufälligkeit und Wahrscheinlichkeit*. Lecture Notes in Mathematics 218. Springer, 1971.
17. R. J. Solomonoff. A formal theory of inductive inference, Part I. *Information and Control*, 7(1):1–22, 1964.
18. R. J. Solomonoff. Complexity-based induction systems: Comparisons and convergence theorems. *IEEE Transactions on Information Theory*, 24(4):422–432, 1978.
19. T. Steifer. Note on the learning-theoretic characterizations of randomness and convergence. *The Review of Symbolic Logic*, 15(3):705–720, 2022.
20. I. Wood, P. Sunehag, and M. Hutter. (Non-)equivalence of universal priors. arXiv:1111.3854, 2011.
21. A. K. Zvonkin and L. A. Levin. The complexity of finite objects and the development of the concepts of information and randomness by means of the theory of algorithms. *Russian Mathematical Surveys*, 25(6):83–124, 1970.
