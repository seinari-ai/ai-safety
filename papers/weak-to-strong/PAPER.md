# When Can a Weak-Label Majority Head Beat Its Teacher? Exact Transfer on a Frozen Partition

**Seinari Research** · December 2026

**Abstract.** A student observes a frozen feature partition and a weak binary label on every member of a weighted pool. In each feature bin, the student fits a constant head by weak 0–1 empirical risk minimization (the bin's weak majority). At prediction time, the student deploys that fitted head with a learned bin-dependent probability and otherwise copies the weak label. Given an upper bound $U$ on the teacher's error and an approximation bound $\delta$ on the true error of the best (unknown) bin-constant head, we prove that this gated student matches **every** randomized learner on the same observations in worst-case expected gain over the teacher. The proof compresses an arbitrary correction policy to a gate on the fitted head by transporting any adversarial world against the gate into a feasible world against the competitor. A 0–1 knapsack of weak vote margins gives the exact breakdown point of ordinary ungated weak ERM, while a continuous impurity budget yields sharp bounds $(v_0-2d)_+ \le v_d \le (v_0-d)_+$ on the gated optimum, tight at both endpoints on an explicit family where every deterministic learner collapses to zero gain. A blind one-bit structural audit certifies deployment at frequentist false-release level $\alpha$ using teacher checks and within-bin truth equality pairs under arbitrary stream dependence, without disclosing clean labels or the identity of a good head; we contrast this reusable structural audit with direct single-policy disagreement tests. For general finite decision cells, two-sided teacher calibration, and arbitrary anchor classes, we establish a sharp hard-score matrix reduction via simultaneous chain attainment on nested cuts, a compact two-price-per-anchor linear program, and an exact closure characterization: across all chain-attaining column families, a finite action class containing copying preserves the hard-score reduction universally if and only if it is closed under binary intersections and unions. Six-atom stress tests isolate how the minimax value responds to restricting the student hull, forbidding fractional cell truth, and refining cell observability. All core theorems are mechanized in Lean 4.33.0 under `--trust=0` using only standard axioms.

---

## 1. Introduction

Weak-to-strong generalization asks when a student trained on labels from an imperfect teacher can reliably outperform that teacher [Burns et al., 2024]. Existing theoretical analyses largely study squared loss, Bregman projections, parametric high-dimensional models, or sufficient expansion conditions [Charikar, Pabbaraju, and Shiragur, 2024; Lang, Sontag, and Vijayaraghavan, 2024; Wu and Sahai, 2025; Mulgund and Pabbaraju, 2025; Xu et al., 2026; Liu, Dong, and Lei, 2026; Zeinalpour and Najafi, 2026; Oliveira and Paquette, 2026; He and Huang, 2026]. In binary 0–1 classification, however, disagreement between a student and a weak teacher does not by itself certify improvement: every flip relative to the teacher can either repair a weak error or introduce a new error.

This paper studies the exact worst-case threshold for beating a weak binary teacher on a known weighted pool, starting from a concrete operational setting: triage of a batch of binary review requests. A cheap reviewer supplies a weak binary vote on every item, while a frozen encoder partitions items into feature bins intended to capture semantic equivalence (for example, paraphrases of the same policy question). A stronger checker can adjudicate randomly sampled teacher votes and answer whether two items drawn from the same bin share the same true label, releasing a single pass/fail bit through an independent auditor. Neither clean examples nor the identity of a good bin-constant readout is revealed to the learner. The objective is the expected accuracy gain over the weak teacher across the pool under equal error costs.

### Main results

1. **Lossless gating and raw ERM breakdown (Theorem A, Section 3).** Under one-sided teacher calibration ($0 \le e \le U$) and a bin-constant approximation budget $\delta$, fitting the single weak-label majority head and solving a finite zero-sum game over bin deployment gates yields bin-level deployment rates $q_i \in [0,1]$ whose worst-case expected gain equals the minimax optimum over **all** randomized policies on $(\text{bin}, \text{weak bit})$—including policies that reverse majority votes. The same compression maps deterministic policies to deterministic gates. Moreover, the ungated weak-majority head (which needs no weak label at inference) strictly improves uniformly if and only if a discrete 0–1 knapsack over observed vote margins stays strictly below half the total minority mass.
2. **Blind structural audit versus direct policy certification (Theorem B, Section 4).** A preregistered one-bit test checking $n$ teacher votes and $m$ conditionally independent within-bin truth equality pairs bounds the probability of releasing a policy whose true expected gain falls below its announced value $v$ by at most $\alpha$ in every target law, without requiring independence between the two audit streams. We explicitly separate frequentist false-release control from conditional risk and unconditional expected gain (which can be negative outside the promised bounds), and compare this reusable structural audit with direct flip-weighted and population tests for a single fixed gate [Sawade, Landwehr, and Scheffer, 2012].
3. **Sharp impurity sensitivity and deterministic collapse (Theorem C, Section 5).** Holding viable bin orientations fixed, continuous impurity $d$ reduces the pure gated value $v_0$ to $v_d \in [(v_0 - 2d)_+, (v_0 - d)_+]$. Both coefficients are sharp on an explicit $(k+1)$-bin family with closed-form value $Nv = ((1 - (k+1)d + 2d^2)/(k - 1 - d))_+$, where every deterministic learner guarantees at most zero gain for $k \ge 3$. A concrete finite audit study at $k=3, d=1/5$ illustrates how preregistering $U$ inside a gap between integer orientation costs raises structural audit power at the raw-ERM tie from $0.46\%$ to $83.95\%$ while preserving the exact minimax game, and shows when direct testing dominates for one fixed gate.
4. **Hard-score reduction, compact pricing, and universal action closure (Lemmas 1–3 and Theorem D, Sections 6–7).** For arbitrary finite decision cells $X$, two-sided teacher calibration $L \le e \le U$, and arbitrary anchor class $H$, the unrestricted randomized minimax value equals the value of a finite hard-score matrix game (proved by simultaneous chain attainment on nested level cuts) and admits an equivalent two-price-per-anchor linear program with $1 + |X| + 2|C| + |X||C|$ scalar variables. Across all finite families of chain-attaining columns, a finite action menu $A$ containing copying preserves the hard-score game universally if and only if $A$ is closed under binary intersections and unions.
5. **Six-atom stress tests (Propositions 2–4, Section 8).** Holding weak observations and exact teacher error $5/11$ fixed on six atoms compares four regimes: unrestricted fractional truth (where randomization is strictly necessary and positive clean gap persists past collapse), convex hull of the five readouts plus copy, indivisible pure truth per cell, and refined observability splitting atom $0$ (which restores deterministic optimality, proving that randomization arises from decision indivisibility rather than truth indivisibility).

### Scope and mechanized verification

This is a transductive expected-accuracy theory on a known finite weighted pool with equal error costs, a frozen partition, access to the weak bit when gating, and a trusted auditor. It gives neither a per-instance safety guarantee, nor protection against high-consequence single errors, nor a model of distribution shift. Every core theorem is formally verified in Lean 4.33.0 under `--trust=0` with zero proof holes and no axioms beyond `propext`, `Classical.choice`, and `Quot.sound`.

| Result | Lean module | Key declarations | Scope |
|---|---|---|---|
| Model, risk, gain, score lower bound | `Model.lean` | `World.bounds`, `World.score_le` | Mechanized |
| Finite simplex minimax saddle | `Game.lean` | `finite_saddle` | Mechanized |
| Lemma 1 (hard score & open ball) | `Greedy.lean`, `Threshold.lean` | `feasible_iff`, `hard_attainment`, `hard_radius_iff` | Mechanized |
| Lemma 2 (exact game, PGR, collapse) | `Threshold.lean` | `cut_round`, `dual_converse`, `minimax`, `pgr_iff` | Mechanized |
| Proposition 1 (single anchor) | `Training.lean` | `one_anchor_converse`, `singleton_value` | Mechanized |
| Theorem A (lossless gating, transport) | `Distill.lean` | `trained`, `gate_score`, `raw_iff`, `transport`, `learn` | Mechanized |
| Theorem B (blind structural release) | `AuditBand.lean` | `tail_anti`, `pair_certificate`, `release`, `audited_learn` | Marginal laws as hyp.† |
| Theorem C (impurity erosion & family) | `Clip.lean` | `erosion`, `envelope_law` | Chord/envelope mech.† |
| Theorem D (action closure & gap) | `Restricted.lean` | `closed_cuts`, `closed_iff`, `restricted`, `spike_gap` | General cols in paper |
| Lemma 3 (two-price LP test) | `Compact.lean` | `World.quote_le`, `compact_attainment`, `compact_iff` | LP slacks in paper |
| Propositions 2–4 (6-atom regimes) | `Witnesses`, `Readout`, `Atoms` | `phase_law`, `no_hard_rule`, `readout_law`, `pure_law` | Split-atom in paper |

†Sampling recurrence, direct single-policy tests, $(k+1)$-bin reduction/limit, and finite audit numerics are proved in the text and checked by exact rational arithmetic in `verify_numbers.py`.

---

## 2. Oversight, Information Structure, and Minimax Gain

Fix a finite set of observable **decision cells** $X$, nonnegative cell weights $w_i \ge 0$ satisfying $\sum_{i \in X} w_i = 1$, and an observed weak binary label at every cell $i \in X$. Working in coordinates relative to the weak teacher, represent any deterministic binary classifier by the subset $s \subseteq X$ of cells on which it **reverses** the weak label; thus $\emptyset$ represents copying the weak teacher everywhere. For any function $u : X \to \mathbb{R}$ and $s \subseteq X$, write $u(s) = \sum_{i \in s} u_i$, and write the weighted Hamming distance between two deterministic rules $s, h \subseteq X$ as

$$d(s,h) = w(s \setminus h) + w(h \setminus s) = w(s) - w(h) + 2w(h \setminus s).$$

A **randomized student policy** is a vector $p \in [0,1]^X$, where $p_i$ is the probability of reversing the weak label on cell $i$, using private coins independent of the hidden truth conditional on $i$. Because expected 0–1 risk is linear in the marginals $p_i$, correlations among coins across cells do not alter expected accuracy; drawing a single hard classifier from a distribution with marginals $p_i$ yields the same ex ante expected gain as redrawing independently on each request, though a single realized draw can perform far worse than the expectation.

### Hidden truth and anchor compatibility

The hidden state of nature is a vector $z \in \mathbb{R}^X$ where $z_i$ denotes the joint probability mass of cell $i$ on which the weak label is incorrect. We allow noisy conditional truth (or divisible populations inside aggregated cells), so $0 \le z_i \le w_i$ for all $i \in X$. The teacher's population 0–1 error is $e = z(X) = \sum_{i \in X} z_i$. The learner knows:

- a calibration interval $[L, U]$ for teacher error, with $0 \le L \le U \le 1$,
- a finite anchor hypothesis class $H \subseteq 2^X$ of candidate strong readouts (observed through their disagreement sets relative to the weak teacher), and
- an approximation budget $\delta \ge 0$.

**Definition 1 (Compatible worlds and same-world gain).** A vector $z : X \to \mathbb{R}$ is a *world witnessed by anchor $h \in H$*, written $z \in \mathcal{W}(h)$, if

$$0 \le z_i \le w_i \quad (\forall i \in X), \qquad L \le z(X) \le U, \qquad R(h,z) \le \delta,$$

where the expected 0–1 risk of a policy $p \in [0,1]^X$ in world $z$ is

$$R(p,z) = \sum_{i \in X} \bigl[(1 - p_i) z_i + p_i (w_i - z_i)\bigr].$$

In particular, $R(\emptyset, z) = z(X) = e$ and $R(h,z) = e + w(h) - 2z(h)$ for a hard rule $h \subseteq X$. A world $z$ is *compatible* with $(H, L, U, \delta)$ if $z \in \bigcup_{h \in H} \mathcal{W}(h)$. The *same-world expected gain* of $p$ over the teacher in world $z$ is

$$G(p,z) = e - R(p,z) = \sum_{i \in X} p_i (2z_i - w_i).$$

Because the anchor $h \in H$ is unknown, the compatible uncertainty set is a **union** of polytopes $\bigcup_{h \in H} \mathcal{W}(h)$. The learner chooses $p \in [0,1]^X$ from the observed information; the adversary observes $p$ (not the learner's realized coins) and selects a compatible world $z$. The unrestricted minimax gain is

$$V = \max_{p \in [0,1]^X} \; \min_{z \text{ compatible}} G(p,z).$$

Note that copying ($p \equiv 0$) achieves $G(0,z) = 0$ identically, so $V \ge 0$ whenever the compatible set is nonempty. In the frozen-partition training model of Sections 3–5, the cell space is $X = I \times \{0,1\}$, where $i \in I$ indexes a feature bin and the second coordinate is the observed weak bit; a policy cannot condition on individual identities inside a cell. When a finite pool has indivisible item counts rather than fractional masses, the continuous relaxation $0 \le z_i \le w_i$ always provides a valid lower bound on worst-case gain; Section 8 directly examines the effect of truth indivisibility.

---

## 3. Lossless Gating of a Weak-Label Majority Head

Suppose a frozen encoder partitions the pool into finite bins $I$, fixed prior to seeing any audit outcomes. On each bin $i \in I$, fit the weak-label majority classifier by empirical risk minimization on the weak votes, breaking ties by a fixed rule. Recode the weak bit inside bin $i$ relative to this fitted head as **majority** (denoted $0$ or $+$) and **minority** (denoted $1$ or $-$). Write $a_i \ge b_i \ge 0$ for the masses of the majority and minority cells in bin $i$, so $\sum_{i \in I}(a_i + b_i) = 1$. Define the bin vote margin $c_i = a_i - b_i \ge 0$ and the total minority mass $B = \sum_{i \in I} b_i$.

The **anchor class** $H$ consists of all $2^{|I|}$ bin-constant heads. Index each head by the subset $S \subseteq I$ of bins on which it *opposes* the fitted weak-majority head. Its disagreement set with the weak teacher is

$$h_S = \{(i, \text{minority}) : i \notin S\} \cup \{(i, \text{majority}) : i \in S\},$$

which has weak disagreement mass $w(h_S) = B + c(S)$. Because $c(S) \ge 0$, the fitted head $h_\emptyset$ minimizes weak 0–1 empirical risk over all bin-constant heads.

A **deployment gate** $T \subseteq I$ applies the fitted head $h_\emptyset$ on bins $i \in T$ and copies the weak label elsewhere. Relative to the weak teacher, $T$ flips precisely the minority cells of bins in $T$:

$$g_T = \{(i, \text{minority}) : i \in T\}, \qquad w(g_T) = b(T).$$

A randomized gate mixes over $T \subseteq I$ with weights $r \in \Delta(2^I)$; its marginal flip probability is $q_i = \sum_{T \ni i} r_T$ on cell $(i, \text{minority})$ and $0$ on cell $(i, \text{majority})$. At inference time, the student only needs the fitted head, the bin deployment probabilities $(q_i)_{i \in I}$, and access to the weak bit (or cached weak vote on the pool) when copying.

Consider **one-sided teacher calibration**: $L = 0$, $e \le U$, and some bin-constant head has true error at most $\delta$. The training procedure is finite:

1. Count bin votes, fit the weak-majority head $h_\emptyset$, and form the viable orientation set
   $$\mathcal{S} = \{S \subseteq I : c(S) \le U + \delta - B\}.$$
   If $B > U + \delta$, then $\mathcal{S} = \emptyset$: the calibration promises contradict the observed weak votes, and certification is declined.
2. Form the finite zero-sum game with rows $T \subseteq I$, columns $S \in \mathcal{S}$, and payoffs
   $$K_{T,S} = \max\bigl\{-b(T), \; b(T) - 2\bigl[b(T \cap S) + \delta\bigr]\bigr\}.$$
   Maximize $v$ over $r \in \Delta(2^I)$ subject to $\sum_{T \subseteq I} r_T K_{T,S} \ge v$ for every $S \in \mathcal{S}$, and store the deployment rates $q_i = \sum_{T \ni i} r_T$. (Section 7 gives an equivalent linear program that avoids enumerating rows $T \subseteq I$.)
3. If $v > 0$ and the audit passes (Section 4), deploy the fitted bit in bin $i$ with probability $q_i$ and copy the weak bit with probability $1 - q_i$. Copy everywhere if $v = 0$ or the audit fails.

**Theorem A (Lossless gating and raw ERM breakdown).** Assume one-sided calibration ($L = 0$, $e \le U$) on a frozen partition $I$ with $B \le U + \delta$. Let $(v, r)$ be an optimal row strategy of the gate game $K_{T,S}$, with deployment rates $q_i = \sum_{T \ni i} r_T$. Then:

1. *Guarantee:* The gated policy achieves expected gain at least $v$ in every compatible world $z$.
2. *Unrestricted converse:* For **every** randomized policy $p \in [0,1]^{I \times \{0,1\}}$ on $(\text{bin}, \text{weak bit})$, there exists a compatible world $z$ in which $G(p,z) \le v$. Consequently, $V = v$, and $v > 0$ holds if and only if some policy strictly improves on the teacher uniformly over all compatible worlds.
3. *Deterministic optimality:* Among deterministic policies on $I \times \{0,1\}$, some deterministic gate $g_T$ achieves the maximum worst-case gain.
4. *Ungated weak ERM criterion:* The raw fitted head $h_\emptyset = g_I$ (which requires no weak bit at inference) strictly improves on the teacher in every compatible world if and only if
   $$2\left[\delta + \max_{S \subseteq I :\, c(S) \le U + \delta - B} b(S)\right] < B.$$

This raw ERM criterion is a discrete 0–1 knapsack over bin vote margins $c_i$ and minority masses $b_i$, not its fractional relaxation, and equality fails. Large vote margins make reversing a bin expensive against the budget $U + \delta - B$, while small minority masses limit the upside of correcting minority votes. With fixed budgets $(U,\delta)$ and decision space, splitting bins by the weak bit drives $B \to 0$ and enlarges the anchor class, making mere copying compatible with zero error. A productive partition pools conflicting weak votes that share a common true label.

### Proof

*Step 1: Viability and exact gate scores.* By Lemma 1 (Section 6), a head $h_S$ is feasible for $L=0$ if and only if $w(h_S) \le U + \delta$, which is $B + c(S) \le U + \delta$, i.e., $S \in \mathcal{S}$. Its least compatible teacher error is $b_{h_S} = \max\{0, w(h_S) - \delta\}$. Next, $g_T \setminus h_S = g_{T \cap S}$, so $d(g_T, h_S) = w(h_S) - b(T) + 2b(T \cap S)$. Furthermore, $w(h_S) + b(T) \le 1$, because in each bin $i \notin S$ the sum is at most $b_i + b_i \le a_i + b_i$ and in each bin $i \in S$ it is at most $a_i + b_i$. Substituting into the sharp hard score $M_{g_T, h_S}$ of Lemma 1:

- If $w(h_S) \ge \delta$, then $b_{h_S} = w(h_S) - \delta$, so $2b_{h_S} + b(T) - 2 \le 2w(h_S) + b(T) - 2 \le -b(T)$ is dominated by $-b(T)$, while the Hamming term simplifies to $b(T) - 2[b(T \cap S) + \delta]$.
- If $w(h_S) < \delta$, then $b_{h_S} = 0$, so $2b_{h_S} + b(T) - 2 = b(T) - 2 \le -b(T)$ and $b(T) - 2[b(T \cap S) + \delta] \le b(T) - 2B \le -b(T)$ (since $b(T) \le B \le w(h_S) < \delta$).

In both regimes $M_{g_T, h_S} = K_{T,S}$. Taking $T = I$ (where $g_I = h_\emptyset$, $b(I) = B$, and $I \cap S = S$) and applying Lemma 1 gives the raw ERM knapsack criterion.

*Step 2: Gate saddle value.* Since $B \le U + \delta$, $\emptyset \in \mathcal{S}$ is nonempty. The gate family $\{g_T : T \subseteq I\}$ contains $\emptyset = g_\emptyset$ and is closed under binary intersections and unions. By Lemma 2 and Theorem D (`restricted_saddle` in `Threshold.lean`), the gate matrix $K$ has a saddle $(v, r, a')$ such that (a) the mixed gate $q_i = \sum_{T \ni i} r_T$ guarantees $G(q, z) \ge v$ in every compatible world $z$, and (b) every randomized policy $q'$ supported only on minority cells faces a compatible world $z$ with $G(q', z) \le v$.

*Step 3: Compression and world transport.* Let $p \in [0,1]^{I \times \{0,1\}}$ be an arbitrary competitor. Write $p_i^- = p(i,\text{minority})$ and $p_i^+ = p(i,\text{majority})$, and define the signed exposure in bin $i$ by $D_i = b_i p_i^- - a_i p_i^+$. Compress $p$ to a minority-only gate policy $\tilde{p}$ with

$$\tilde{p}(i, \text{minority}) = q_i := \frac{(D_i)_+}{b_i} \quad (\text{with } 0/0 := 0), \qquad \tilde{p}(i, \text{majority}) = 0.$$

Since $D_i \le b_i p_i^-$, we have $0 \le q_i \le p_i^- \le 1$ and $b_i q_i = (D_i)_+$. Moreover, if $p = \mathbf{1}_u$ is deterministic, then $a_i \ge b_i$ implies $D_i > 0$ iff $(i,\text{minority}) \in u$, $(i,\text{majority}) \notin u$, and $b_i > 0$, in which case $q_i = 1$; thus $\tilde{p}$ is a deterministic gate $g_T$.

By Step 2(b), there exists a compatible world $z \in \mathcal{W}(h_S)$ for some $S \subseteq I$ satisfying $G(\tilde{p}, z) \le v$. Define $S' = \{i \in S : D_i > 0\} \subseteq S$ and construct a transported world $y$ bin by bin. Suppressing the bin index $i$, let $(z^-, z^+)$ be the weak-error masses of $z$ in bin $i$:

- *Case 1: $i \notin S$ (hence $i \notin S'$).* Set $(y^-, y^+) = (z^-, 0)$. Total error does not increase, and the risk of $h_{S'}$ in bin $i$ is $(b - z^-) \le (b - z^-) + z^+$. For the gain, $G_i(p, y) = 2p^- z^- - b p^- - a p^+ = 2q z^- - 2bq + D + 2(p^- - q)(z^- - b) \le 2q z^- - bq = G_i(\tilde{p}, z)$ because $z^- \le b$, $q \le p^-$, and $D \le bq$.
- *Case 2: $i \in S$ and $D > 0$ (so $i \in S'$ and $bq = D$).* Set $(y^-, y^+) = (0, z^+)$. Total error does not increase, and the risk of $h_{S'}$ is $a - z^+ \le z^- + (a - z^+)$. Because $z^+ \le a$ and $z^- \ge 0$, $G_i(p,y) = -b p^- + p^+(2z^+ - a) \le -D = -bq \le 2q z^- - bq = G_i(\tilde{p}, z)$.
- *Case 3: $i \in S$ and $D \le 0$ (so $i \notin S'$ and $q = 0$).* Set $(y^-, y^+) = (\min(b, z^+), 0)$. Clearly $0 \le y^- \le b$ and $y^- + y^+ \le z^+ \le z^- + z^+$. The risk of $h_{S'}$ is $(b - z^+)_+ \le a - z^+ \le z^- + (a - z^+)$ (using $b \le a$). Finally, $G_i(p,y) = p^-(2\min(b,z^+) - b) - a p^+ \le D \le 0 = G_i(\tilde{p}, z)$.

Summing over all $i \in I$, we obtain $0 \le y \le w$, $0 = L \le y(X) \le z(X) \le U$, $R(h_{S'}, y) \le R(h_S, z) \le \delta$, and $G(p,y) \le G(\tilde{p}, z) \le v$. Thus $y \in \mathcal{W}(h_{S'})$ is compatible and defeats $p$ at level $v$. For deterministic $p = \mathbf{1}_u$, $\tilde{p}$ is a deterministic gate $g_T$, so transporting a worst world against $g_T$ shows that deterministic gates attain the deterministic optimum. ∎

*Remark.* World transport relies on $L = 0$, because the bin replacements can strictly reduce total teacher error $y(X) < z(X)$. When $L > 0$ forces errors onto majority cells, reversing majority votes can strictly improve worst-case gain.

---

## 4. Structural Oversight Audit and Direct Policy Certification

In deployment, the bounds $(U,\delta)$ must be certified rather than assumed. Before collecting any audit samples, an auditor fixes calibration targets $U \in [0,1]$ and $\delta \in [0,1]$, sample sizes $n, m \in \mathbb{N}$, integer count cutoffs $k, l \in \mathbb{N}$, and a false-release level $\alpha \in (0,1)$. The learner knows $(U, \delta)$ and trains the gate policy $r$ with announced minimax guarantee $v$ from the weak votes alone. The auditor then conducts two check streams:

1. *Teacher-error checks:* Draw $n$ items independently with replacement according to pool weights $w$, check whether the weak vote is wrong, and count total errors $N_{\mathrm{err}}$.
2. *Within-bin truth comparisons:* On each of $m$ independent trials, draw a bin $i$ with probability $a_i + b_i$, then draw two independent items conditional on bin $i$, and check whether their **true** binary labels disagree. Count total unequal pairs $M_{\mathrm{diff}}$. This requires only a pairwise truth-equality judgment, never a bin orientation label.

The two streams may be arbitrarily dependent. Let $x_i = (b_i - z_i^-) + z_i^+$ and $y_i = z_i^- + (a_i - z_i^+)$ be the masses of the two true binary labels inside bin $i$, so $x_i + y_i = a_i + b_i$. The best bin-constant head incurs error $\sum_{i \in I} \min(x_i, y_i)$, while the population probability that a within-bin pair has unequal true labels is

$$J(z) = \sum_{i \in I} \frac{2 x_i y_i}{x_i + y_i} \quad (\text{with } 0/0 := 0),$$

satisfying

$$\min_{S \subseteq I} R(h_S, z) = \sum_{i \in I} \min(x_i, y_i) \le J(z) \le \min\Bigl\{1, \; 2 \sum_{i \in I} \min(x_i, y_i)\Bigr\}.$$

Write $F_p(n,k) = \mathbb{P}[\operatorname{Bin}(n,p) < k]$ for the strict lower binomial tail. The auditor chooses $(n,k,m,l)$ satisfying $F_U(n,k) \le \alpha$ and $F_\delta(m,l) \le \alpha$, and releases $\mathrm{pass} = \mathbf{1}[N_{\mathrm{err}} < k \text{ and } M_{\mathrm{diff}} < l]$.

**Theorem B (Frequentist false-release control).** Fix a partition $I$, weak observations with $B \le U + \delta$, and preregistered audit parameters $(U, \delta, n, k, m, l, \alpha)$ satisfying $F_U(n,k) \le \alpha$ and $F_\delta(m,l) \le \alpha$. Let $(v, r)$ be the minimax gate produced by Theorem A. In every fixed target world $z$ ($0 \le z \le w$), whenever the marginal count laws satisfy $\mathbb{P}[N_{\mathrm{err}} < k] = F_{z(X)}(n,k)$ and $\mathbb{P}[M_{\mathrm{diff}} < l] = F_{J(z)}(m,l)$ (with arbitrary joint dependence between streams):

$$G(r, z) < v \implies \mathbb{P}[\mathrm{pass}] \le \alpha.$$

In particular, if deployment requires $v > 0$, the probability of releasing a policy whose true expected gain is nonpositive is at most $\alpha$ in every world $z$.

### Proof

If $G(r, z) < v$, Theorem A implies $z$ is incompatible with $(H, 0, U, \delta)$. By the sandwich inequality above, if both $z(X) \le U$ and $J(z) \le \delta$ held, some head $h_S$ would have $R(h_S, z) \le J(z) \le \delta$, contradicting incompatibility. Hence either $z(X) > U$ or $J(z) > \delta$. Using the recurrence $F_p(n+1, k+1) = (1 - p) F_p(n, k+1) + p F_p(n, k)$ with base cases $F_p(n,0) = 0$ and $F_p(0, k+1) = 1$, induction establishes monotonicity in $k$ and antitonicity in $p \in [0,1]$. If $z(X) > U$, then $\mathbb{P}[\mathrm{pass}] \le F_{z(X)}(n,k) \le F_U(n,k) \le \alpha$; if $J(z) > \delta$, then $\mathbb{P}[\mathrm{pass}] \le F_{J(z)}(m,l) \le F_\delta(m,l) \le \alpha$. ∎

### Interpretation, multiplicity, and direct single-policy certification

Testing $e \le U$ and $J \le \delta$ at one fixed design incurs no union-bound penalty even under arbitrary dependence between streams. Searching over multiple budgets $(U,\delta)$ or partitions using the same audit data requires simultaneous control or fresh data. Theorem B bounds the **frequentist false-release rate** $\mathbb{P}[\mathrm{pass}]$ in any fixed bad world; it does not control posterior risk conditional on passing, nor does it guarantee nonnegative unconditional expected gain $\mathbb{P}[\mathrm{pass}] \cdot G(r,z)$ outside the promised model (Section 5.1 gives an exact counterexample). For an arbitrary finite class $H$ without partition structure, a trusted checker can instead test each fixed readout at level $\alpha/|H|$ (Bonferroni) and release a single bit indicating whether any passes.

When the sole goal is to certify one fixed policy $p$ with flip probability $W = \sum_{i \in X} w_i p_i > 0$, two direct one-bit tests avoid within-bin pair comparisons:

1. *Flip-weighted disagreement checks:* Draw $n$ cells independently with replacement with probability $w_i p_i / W$ and check the teacher on a random item in each drawn cell (reducing to uniform disagreement sampling for deterministic classifiers on a uniform pool [Sawade, Landwehr, and Scheffer, 2012]). Conditional on a flip, the teacher-error probability is $\theta = (\sum_i p_i z_i)/W = (1 + G(p,z)/W)/2$. For $0 < v \le W$, requiring at least $k$ teacher errors in $n$ checks has false-release probability at most $1 - F_{\theta_0}(n,k)$ whenever $G(p,z) < v$, where $\theta_0 = (1 + v/W)/2$.
2. *Population harmful-flip checks:* Draw $n$ items from population weights $w$, simulate a fresh flip coin $p_i$, and check whether a flip occurred on a correct teacher vote (probability $(W - G(p,z))/2$). Requiring zero harmful flips in $n$ checks has false-release probability at most $[1 - (W - v)/2]^n$ whenever $G(p,z) < v$.

---

## 5. Impurity Sensitivity, Randomization Obstruction, and a Finite Audit Study

Hold the viable orientation set $\mathcal{S}$ fixed, let $v_0$ be the minimax value of the gate game at zero corruption ($\delta = 0$), and let $v_d$ be the value of the same matrix with continuous corruption $d \ge 0$, where each entry $M_{T,S} \in [-b(T), b(T)]$ becomes $\max\{-b(T), M_{T,S} - 2d\}$.

**Theorem C (Sharp impurity erosion).** For any finite gate game with fixed viable column set $\mathcal{S}$, row masses $m_T = b(T) \ge 0$ (including copying $m_\emptyset = 0$), pure scores $M_{T,S} \in [-m_T, m_T]$, and pure value $v_0 \ge 0$, the eroded value $v_d$ at continuous corruption $d \ge 0$ satisfies

$$(v_0 - 2d)_+ \le v_d \le (v_0 - d)_+.$$

Both coefficients ($2$ and $1$) are sharp.

### Proof

Copying gives $v_0 \ge 0$ and $v_d \ge 0$. Subtracting $2d$ from every entry while retaining copying yields $v_d \ge (v_0 - 2d)_+$. For the upper bound, let $a_0$ be an optimal column prior of the pure game $M$. For any row $T$ of mass $m = m_T$: if $m \le d$, then every eroded entry is at most $0$; if $m > d$, set $\kappa = 1 - d/m \in (0,1]$, so the linear chord $x \mapsto \kappa x - d$ through $(-m, -m)$ and $(m, m - 2d)$ upper-bounds $\max\{-m, x - 2d\}$ on $[-m, m]$. Averaging under $a_0$ gives at most $\kappa v_0 - d \le v_0 - d \le (v_0 - d)_+$.

*Sharpness family and deterministic obstruction.* Fix $k \ge 2$ and set $N = 4k + 1$. Construct $k$ ordinary bins with masses $(2/N, 1/N)$ and one special bin with masses $(k/N, 1/N)$, so $B = (k+1)/N$ and vote margins are $1/N$ and $(k-1)/N$. Set $U = 2k/N$ and $\delta = d/N$ with $0 \le d \le 1/2$. The reversal budget $N(U + \delta - B) = k - 1 + d \in [k-1, k - 1/2]$ admits a fixed viable set $\mathcal{S}$ consisting of all subsets of at most $k - 1$ ordinary bins plus the special-bin singleton. Letting $q \in [0,1]$ be the special deployment rate and $x \in [0,1]$ the mean ordinary rate, reversing the special bin and corrupting $d$ on a highest-rate ordinary minority, or reversing all ordinary bins except one of least rate and corrupting $d$ on the special minority, bounds $N G$ by the envelope

$$\Phi_{k,d}(q,x) = \min\bigl\{(k - 2d)x - q, \; (1 - 2d)q - (k - 2)x\bigr\}.$$

The lines cross at $x = q(1 - d)/(k - 1 - d)$, yielding the exact minimax value

$$Nv = \left(\frac{1 - (k+1)d + 2d^2}{k - 1 - d}\right)_+,$$

attained by $q = 1$ and uniform ordinary rate $x = (1 - d)/(k - 1 - d)$ whenever positive (and copying otherwise). At $k = 2$, $Nv = (1 - 2d)_+$, hitting the lower coefficient $2$. As $k \to \infty$, the first zero $d_*(k) = 2/(k + 1 + \sqrt{(k+1)^2 - 8})$ divided by $Nv_0 = 1/(k-1)$ tends to $1$, proving sharpness of the upper coefficient $1$. For $k \ge 3$, every deterministic gate guarantees at most $0$: using $0 < m < k$ ordinary bins loses all $m$ corrections under their reversal; using all $k$ earns at most $1 + 2 - k \le 0$ against reversing $k - 1$ ordinary bins; and using the special bin alone earns $-1$ against its own reversal. Hard compression (Theorem A) extends this obstruction to every deterministic learner. ∎

### 5.1 A finite audit study where ungated ERM ties or loses

Take $k = 3$ and $d = 1/5$, so $N = 13$ and $\delta = 1/65$. The optimal gate mixes the all-bin gate ($4/9$) and the special-only gate ($5/9$), giving deployment rates $(4/9, 4/9, 4/9, 1)$, flip probability $W = 7/39$, and exact minimax guarantee $v = 7/585 \approx 0.011966$. Every deterministic policy guarantees at most $0$. At the pure double ordinary reversal ($e = 6/13, J = 0$), the raw weak-majority head ties the teacher ($G_{\mathrm{raw}} = 0$) while the gated student earns $5/117 \approx 0.042735$.

At $U = 6/13$ with cutoffs $\le 44$ errors in $128$ checks and $0$ unequal pairs in $194$ comparisons, power is $F_{4/13}(128,45) \approx 0.83654$ at the fitted truth (where raw ERM is perfect), but drops to $F_{6/13}(128,45) \approx 0.004557$ at the double reversal—and is capped at $F_{29/65}(128,45) \approx 0.011875$ across every compatible law with nonpositive raw gain (since two ordinary reversals are required, forcing $e \ge 29/65$).

Because orientation costs $13c(S)$ are integers, preregistering $U = 13/25$ shifts $13(U + \delta) - 4$ from $2.2$ to $2.96 < 3$, leaving all $8$ viable orientations, the entire $16 \times 8$ score matrix, the deployment rates, and $v = 7/585$ completely unchanged. Releasing upon $\le 247$ errors in $512$ teacher checks and $0$ unequal pairs in $194$ comparisons achieves boundary tails $F_{13/25}(512,248) \approx 0.048743$ and $(64/65)^{194} \approx 0.049400$, raising power at the double reversal to $F_{6/13}(512,248) \approx 0.83946$ (the minimum across all eight pure viable orientations). Shifting mass $1/1300$ on the special minority toward teacher agreement produces a strict raw ERM loss ($G_{\mathrm{raw}} = -1/650$, $G_{\mathrm{gate}} = 241/5850$, $e = 599/1300$, $J = 399/260000$) where the audit still passes with probability at least $F_{599/1300}(512,248) + (1 - 399/260000)^{194} - 1 \approx 0.59018$ under arbitrary stream dependence ($0.62938$ if independent). Spending the full $\delta = 1/65$ corruption on the special minority raises $J$ to $19/650$, capping pass probability at $(631/650)^{194} \approx 0.003166$.

Outside the promises, a perfect teacher ($z \equiv 0$) gives $J = 11/26$: the audit passes with probability $(15/26)^{194} \approx 4.54 \times 10^{-47}$, and every release loses $W = 7/39$, giving strictly negative unconditional expected gain ($\approx -8.15 \times 10^{-48}$). Comparing direct certification of this fixed gate ($W = 7/39$, $\theta_0 = 8/15$, $\theta = 13/21$ at the tie, $\theta = 1291/2100$ at the raw-loss world) at the same $5\%$ level:

| Audit rule | Size bound | Power at fit ($e=4/13, J=0$) | Power at raw tie ($e=6/13, J=0$) | Power at raw loss ($G_{\mathrm{raw}}=-1/650$) |
|---|---:|---:|---:|---:|
| Structural ($U=6/13$, $\le 44/128$, $0/194$ pairs) | 0.04940 | 0.83654 | 0.00456 | $\le 0.01188$ |
| Structural ($U=13/25$, $\le 247/512$, $0/194$ pairs) | 0.04940 | $>0.99999$ | 0.83946 | $\ge 0.59018$† |
| Direct: $5/5$ flip-weighted teacher errors | 0.04315 | 1.00000 | 0.09091 | 0.08781 |
| Direct: $0/35$ population harmful flips | 0.04681 | 1.00000 | 0.08383 | 0.08145 |
| Direct: $\ge 293/512$ flip-weighted errors | 0.04235 | 1.00000 | 0.98654 | 0.97788 |

†Fréchet lower bound under arbitrary stream dependence; independent streams give $0.62938$. All numbers are verified by exact rational arithmetic in `verify_numbers.py`.

---

## 6. Hard-Score Reduction and Universal Action Closure

Return to the general model of Section 2: arbitrary finite cells $X$, two-sided calibration $0 \le L \le U \le 1$, and arbitrary finite anchor class $H \subseteq 2^X$.

**Lemma 1 (Sharp hard score and open-ball threshold).** Retain the observable viable anchor set

$$C = \{h \in H : L \le w(h) + \delta \text{ and } w(h) \le U + \delta\}, \qquad b_h = \max\{L, \, w(h) - \delta\}.$$

Then $\mathcal{W}(h) \neq \emptyset$ if and only if $h \in C$, in which case $b_h = \min_{z \in \mathcal{W}(h)} z(X)$. Assume $C \neq \emptyset$. For every hard decision $s \subseteq X$ and every $h \in C$,

$$\min_{z \in \mathcal{W}(h)} G(\mathbf{1}_s, z) = M_{s,h} := \max\bigl\{-w(s), \; 2b_h + w(s) - 2, \; b_h - \delta - d(s,h)\bigr\}.$$

For any allowed deterministic class $A \subseteq 2^X$, if $U \le 1/2$, some rule $s \in A$ strictly improves on the teacher in every compatible world if and only if $\exists s \in A \; \forall h \in C : d(s,h) + \delta < b_h$. When $L = U = \epsilon \le 1/2$, this holds if and only if $C$ lies in an open weighted Hamming ball of radius $\epsilon - \delta$ centered at some $s \in A$.

**Proposition 1 (Single-anchor cap and exact singleton value).** For any $h \in C$, let $\operatorname{cap}(h) = \max\{0, 2b_h - 1, b_h - \delta\}$. Every randomized policy $p \in [0,1]^X$ faces a compatible world $z \in \mathcal{W}(h)$ with $G(p,z) \le \operatorname{cap}(h)$. If $C = \{h\}$ (with any number of infeasible decoys in $H \setminus \{h\}$), then $V = \operatorname{cap}(h)$, attained by copying ($\emptyset$), full reversal ($X$), or following $h$; for exact error $L = U = \epsilon \le 1/2$, $V = (\epsilon - \delta)_+$.

**Lemma 2 (Exact hard-score game, collapse certificate, and PGR equivalence).** Assume $C \neq \emptyset$. Form the finite matrix $M_{s,h}$ with rows $s \in 2^X$ and columns $h \in C$. Then

$$V = \max_{r \in \Delta(2^X)} \min_{h \in C} \sum_{s \subseteq X} r_s M_{s,h} = \min_{a \in \Delta(C)} \max_{s \subseteq X} \sum_{h \in C} a_h M_{s,h},$$

with both extrema attained. Collapse ($V = 0$) occurs if and only if there exists $a \in \Delta(C)$ with $\sum_{h \in C} a_h M_{s,h} \le 0$ for every $s \subseteq X$. Moreover, whenever $\delta < L$, every compatible anchor $h$ satisfies $R(h,z) < z(X)$, and a policy with strictly positive performance gap recovered $\mathrm{PGR}(p,z; R(h,z)) = G(p,z)/(z(X) - R(h,z))$ in every compatible world exists if and only if $V > 0$.

### Proof sketch of Lemmas 1–2

The lower bound $G(\mathbf{1}_s, z) \ge M_{s,h}$ follows from $z(s) \ge 0$, $z(s^c) \le 1 - w(s)$, and the Hamming triangle inequality. For simultaneous attainment on all upper cuts of a fixed $p \in [0,1]^X$ at column $h \in C$, set the off-anchor quota $q_h = (b_h + \delta - w(h))/2 \ge 0$. First retain full capacities $w_i$ on $h$ and fill $\min(q_h, w(h^c))$ outside $h$ in increasing order of $p_i$ to form reduced capacities $a_i$; then fill total mass $b_h$ inside $a_i$ in increasing order of $p_i$ to obtain a single world $z^{(h)} \in \mathcal{W}(h)$ satisfying $z^{(h)}(s^c) = \min\{b_h, w(s^c), w(h \setminus s) + q_h\}$—hence $G(\mathbf{1}_s, z^{(h)}) = M_{s,h}$—for **every** upper cut $s$ of $p$ simultaneously. Given a minimax saddle $(v, r, a)$ of $M$ (via Sion's minimax theorem on finite simplices), expressing $p$ as a convex combination of its nested positive upper cuts (`cut_round` in `Threshold.lean`) finds one positive upper cut $s^*$ with $\sum_h a_h G(p, z^{(h)}) \le \sum_h a_h M_{s^*,h} \le v$, so some single world $z^{(h^*)}$ caps $G(p, z^{(h^*)})$ at $v$. ∎

### 6.1 Universal action closure

Allow any finite family $\mathcal{K}$ of adversarial columns, where each $k \in \mathcal{K}$ is a nonempty compact set of payoff vectors $g \in \mathbb{R}^X$ with hard scores $M_{s,k} = \min_{g \in k} \mathbf{1}_s \cdot g$. Call $k$ **chain-attaining** if for every $p \in [0,1]^X$ some single $g \in k$ attains $\mathbf{1}_s \cdot g = M_{s,k}$ for every positive upper cut $s$ of $p$.

**Theorem D (Universal action-closure criterion).** Let $A \subseteq 2^X$ be a finite hard action class containing copying ($\emptyset \in A$). The minimax value over mixtures $\operatorname{conv}\{\mathbf{1}_s : s \in A\}$ equals the hard-score matrix game value on rows $A$ for **every** finite family $\mathcal{K}$ of chain-attaining columns if and only if $A$ is closed under binary intersections and unions ($s, t \in A \implies s \cap t \in A \text{ and } s \cup t \in A$). When closure fails, a single chain-attaining column witnesses a strict gap.

*Proof.* If $A$ is closed under intersections and unions, any $p \in \operatorname{conv}\{\mathbf{1}_s : s \in A\}$ respects all forced zeros and implications common to $A$. Each $i$ in a positive upper cut $u$ of $p$ has a least support $v_i \in A$ (intersecting all $w \in A$ containing $i$), which satisfies $v_i \subseteq u$; taking their union places $u \in A$ (geometrically, the order filters of the induced partial order [Stanley, 1986]), so the chain-attainment and cut-rounding proof of Lemma 2 applies directly to $A$. Conversely, if $R \in \{s \cap t, s \cup t\} \setminus A$ for $s, t \in A$, then $R$ is a nonempty positive upper cut of the midpoint $p = (\mathbf{1}_s + \mathbf{1}_t)/2$ with $p_i \ge 1/2$ on $R$ and $p_i - p_j \ge 1/2$ for $i \in R, j \notin R$. The single compact column $k = \{e_i : i \in R\} \cup \{e_i - e_j : i \in R, j \notin R\}$ satisfies chain attainment (minimizing via an inside argmin and an outside argmax or dummy zero), gives every $u \in A$ hard score $\le 0$ (positive score forces $u = R \notin A$), and gives the midpoint $p$ payoff at least $1/2$. Scaling by $1/|X|$ on uniform cell weights realizes every vector as $2z - w$ via $z = (w + g')/2 \in [0, w]$. ∎

---

## 7. Compact Two-Price Computation and Direct Reductions

**Lemma 3 (Two-price anchor characterization).** Fix any policy $p \in [0,1]^X$ and $v \in \mathbb{R}$. Then $G(p,z) \ge v$ for every compatible world $z$ if and only if, for every viable anchor $h \in C$, there exist $0 \le u_h \le t_h \le 1$ satisfying

$$v \le 2\left[t_h b_h - (t_h - u_h) q_h - \sum_{i \in h} w_i (t_h - p_i)_+ - \sum_{i \notin h} w_i (u_h - p_i)_+\right] - \sum_{i \in X} w_i p_i.$$

*Proof.* Coordinatewise on any block $B$ at price $r$, $p_i z_i \ge r z_i - w_i (r - p_i)_+$. Combining $h$ at price $t$ and $h^c$ at price $u$ with $0 \le u \le t$ and using $2(z(h^c) - q_h) \le z(X) - b_h$ and $z(X) \ge b_h$ proves sufficiency (`World.quote_le`). For attainment, fill total mass $b_h$ across $X$ in increasing order of $p_i$ at threshold $r$. If the resulting off-anchor mass is at most $q_h$, set $t_h = u_h = r$; otherwise fill $b_h - q_h$ inside $h$ at threshold $t_h$ and $q_h$ inside $h^c$ at threshold $u_h$. Moving mass inward lowers the outside threshold and raises the inside threshold, yielding $0 \le u_h \le r \le t_h \le 1$ with exact block complementarity (`compact_attainment`). ∎

Introducing nonnegative slack variables $\xi_{h,i}$ for the positive parts turns Lemma 3 into a linear program with $1 + n + 2m + nm$ scalar variables ($n = |X|$, $m = |C|$). Setting majority flip variables to zero restricts to bin gates; substituting $p = \sum_{s \in A} r_s \mathbf{1}_s$ handles any finite menu $A$ even without closure. Note that $m = |C|$ can still be exponential in the number of bins.

### Direct reductions and relation to prior work

- **Weighted Closest String:** At known teacher error $e$ and $\delta = 0$, $V = e - \min_p \max_{h \in C} \sum_i w_i |p_i - \mathbf{1}_h(i)|$: weighted binary Closest String for hard $p$ and its exact LP relaxation [Li, Ma, and Wang, 2002] for randomized $p$.
- **Convexified-union compact dual:** Scaling $\mathcal{W}(h)$ by $\lambda_h \in \Delta(C)$ with $y_h \in \lambda_h \mathcal{W}(h)$ projects to $\operatorname{conv}\bigcup_{h \in C} \mathcal{W}(h)$ and yields $V = \min_{\lambda, y} \sum_i (2\sum_h y_{h,i} - w_i)_+$. Unlike transductive aggregation with simultaneous per-source correlation bounds [Balsubramani and Freund, 2015; Mazzetto et al., 2021; Mazuelas, Zanoni, and Pérez, 2020; Mazuelas, Romero, and Grünwald, 2023], the anchor promise is a union across unknown heads, and interval calibration makes the baseline world-dependent [Krijthe and Loog, 2018].
- **Submodular base polytope:** At fixed total error $b_h$, $\mathcal{W}(h)$ is the base polytope of the truncated rank $F(B) = \min\{b_h, w(B \cap h) + \min(q_h, w(B \setminus h))\}$ [Bach, 2013].

The distinguishing learning result of Theorem A is world transport—showing that gating one weakly fitted majority head loses nothing against arbitrary observation-based competitors. See `LITERATURE.md` for full primary-source comparisons.

---

## 8. Stress Tests: Action Hull, Truth Indivisibility, and Observability

Fix six atoms $X = \{0, 1, 2, 3, 4, 5\}$ with weights $w = (4, 1, 1, 1, 2, 2)/11$, exact teacher error $L = U = 5/11$, and five anchors $H = \{a = \{0,1\}, b = \{0,2\}, c = \{0,3\}, f = \{1,2,3,4\}, g = \{1,2,3,5\}\}$, each of weight $5/11$.

| Regime | Student class | Truth model | Exact minimax value |
|---|---|---|---|
| Unrestricted fractional (Prop. 2) | All $p \in [0,1]^6$ | Fractional $0 \le z_i \le w_i$ | $(1/11 - \delta)_+$; hard value $= 0$ |
| Readout convex hull (Prop. 3) | $\operatorname{conv}(\{\emptyset\} \cup H)$ | Fractional $0 \le z_i \le w_i$ | $(3/209 - 8\delta/19)_+$ |
| Indivisible cell truth (Prop. 4) | All $p \in [0,1]^6$ | Pure $z_i \in \{0, w_i\}$ | $1/11$ if $\delta < 4/11$, else $0$ |
| Split atom 0 (Prop. 4) | Refined hard rules | Fractional $0 \le z_i \le w_i$ | $(1/11 - \delta)_+$ (hard attains) |

**Proposition 2 (Unrestricted phase law and deterministic obstruction).** For every $\delta \ge 0$, $V = (1/11 - \delta)_+$, attained for $\delta \le 1/11$ by $p^* = (\mathbf{1}_{\{1,2,3\}} + \mathbf{1}_{\{0,1,2,3\}})/2 = (1/2, 1, 1, 1, 0, 0)$. For $0 \le \delta < 5/11$ the clean anchor gap is strictly positive, yet uniform positive PGR holds if and only if $\delta < 1/11$. Every policy deterministic on atom $0$ ($p_0 \in \{0,1\}$) faces a compatible world with nonpositive gain; none of the 64 hard rules beats the teacher uniformly.

*Proof.* Every $h \in H$ satisfies $d(\{1,2,3\}, h) + d(\{0,1,2,3\}, h) = 8/11$, giving $G(p^*, z) \ge 1/11 - \delta$. For the matching converse, put $x = \min(\delta, 1/11)$ and construct five error-$x$ worlds preserving $z(X) = 5/11$: $z_a(x) = (4/11, 1/11 - x/2, 0, 0, x/4, x/4)$ (and $z_b, z_c$ analogously on atoms $2, 3$), $z_f(x) = (0, 1/11 - x/6, 1/11 - x/6, 1/11 - x/6, 2/11, x/2)$, and $z_g(x)$ swapping atoms $4$ and $5$. Weighting $z_a, z_b, z_c$ by $1/6$ and $z_f, z_g$ by $1/4$ yields average gain $(1/11 - x)(p_1 + p_2 + p_3)/3 + (x/2 - 1/11)(p_4 + p_5) \le 1/11 - x$. For $p_0 = 0$, averaging $z_a(0), z_b(0), z_c(0)$ gives $\le 0$; for $p_0 = 1$, averaging $z_f(0), z_g(0)$ gives $\le -1/11 < 0$. ∎

**Proposition 3 (Restricting to the readout convex hull).** On $\operatorname{conv}(\{\emptyset\} \cup H)$, the exact minimax value is $V_{\mathrm{readout}} = \max\{0, 3/209 - 8\delta/19\}$. At $\delta = 3/88$, $V_{\mathrm{readout}} = 0$ while $p^*$ still guarantees $5/88$.

*Proof.* Mixing $a, b, c$ with weights $3/19$ each and $f, g$ with weights $5/19$ each gives $p_{\mathrm{blend}} = (5 + 8p^*)/19$, earning at least $(5(-1/11) + 8(1/11 - \delta))/19 = 3/209 - 8\delta/19$. Conversely, for weights $(u_a, u_b, u_c, u_f, u_g)$ with $A = u_a + u_b + u_c$ and $m = A + u_f + u_g \le 1$, evaluating the five worlds at $t = \min(\delta, 3/88)$ yields group averages $((20A/3 - 3m)/11) - t(m/2 - A/6)$ and $((3m - 6A)/11) - t(m/2 - A/6)$, whose minimum is capped at $m(3/209 - 8t/19) \le \max\{0, 3/209 - 8\delta/19\}$. ∎

**Proposition 4 (Indivisible cell truth and observability refinement).** (1) Requiring pure cell truth ($z_i \in \{0, w_i\}$) with unrestricted actions yields $V_{\mathrm{pure}} = 1/11$ for $\delta < 4/11$ and $V_{\mathrm{pure}} = 0$ for $\delta \ge 4/11$. (2) Restoring fractional truth and splitting atom $0$ into two observable halves of mass $2/11$ each (duplicating weak and anchor votes) preserves $V = (1/11 - \delta)_+$ while enabling a **deterministic** rule to attain it.

*Proof.* (1) Any pure wrong set of mass $5/11$ has pattern $4+1$ ($a,b,c$), $2+1+1+1$ ($f,g$), or $2+2+1$ ($\{1,4,5\}, \{2,4,5\}, \{3,4,5\}$). The $2+2+1$ worlds enter at distance $4/11$; below $4/11$ the value stays $1/11$, and at $\delta \ge 4/11$ equal weights on the three $4+1$ and three $2+2+1$ worlds make every flip coefficient nonpositive. (2) Flipping one half of atom $0$ plus $\{1,2,3\}$ has distance $4/11$ to every lifted anchor, guaranteeing $1/11 - \delta$ by Lemma 1, while splitting each world's atom-0 error equally across the two halves preserves the upper bound $(1/11 - \delta)_+$. Thus coarse randomization is driven by an indivisible **decision cell**, not indivisible truth. ∎

---

## 9. Scope, Limitations, and Mechanized Verification

- **Transductive pool and frozen representation:** Cell weights $w_i$ and weak labels on the target pool are observed, and the partition $I$ is fixed prior to auditing. Out-of-pool distribution shift and adaptive representation learning are outside the theorem.
- **Expected 0–1 gain:** The criterion is expected accuracy gain under equal error costs integrated over private randomization coins. It gives neither a per-instance safety guarantee nor a bound on worst-case single realizations or high-consequence errors.
- **One-sided calibration and weak-bit access:** Theorem A's lossless compression uses $L = 0$ and inference-time access to the weak bit when copying. Without weak-bit access, the student reduces to the raw fitted head governed by the stricter knapsack threshold.
- **Trusted audit and frequentist scope:** Theorem B requires accurate audit checks and preregistered parameters; it bounds frequentist false-release frequency in each fixed law, not posterior risk or outside-promise unconditional expected gain.
- **Explicit anchor enumeration:** Lemma 3 removes the $2^{|X|}$ row enumeration, but the LP remains linear in the explicit viable anchor count $|C|$.

**Mechanized verification.** All 14 modules of `WeakToStrong` compile under Lean 4.33.0 with `moreLeanArgs = ["--trust=0"]` against pinned Mathlib v4.33.0. `Audit.lean` verifies 375 declarations (254 theorem constants, including generated constants) with zero `sorry`, zero custom axioms, and transitive axiom dependencies restricted to `propext`, `Classical.choice`, and `Quot.sound`. All exact rational and finite binomial calculations in Sections 5.1 and 8 are independently verified by `verify_numbers.py`, and the complete suite runs via `./run.sh`.

---

## References

- F. Bach. *Learning with submodular functions: A convex optimization perspective.* arXiv:1111.6453, 2013.
- A. Balsubramani and Y. Freund. *Scalable semi-supervised aggregation of classifiers.* In NeurIPS, 2015.
- C. Burns, P. Izmailov, J. H. Kirchner, B. Baker, L. Gao, L. Aschenbrenner, Y. Chen, A. Ecoffet, M. Joglekar, J. Leike, I. Sutskever, and J. Wu. *Weak-to-strong generalization: Eliciting strong capabilities with weak supervision.* In ICML, PMLR 235:4971–5012, 2024.
- M. Charikar, C. Pabbaraju, and K. Shiragur. *Quantifying the gain in weak-to-strong generalization.* In NeurIPS, 2024. arXiv:2405.15116.
- Q. He and H. Huang. *Label-free consistency correction for weak-to-strong generalization.* In NeurIPS, 2026. arXiv:2612.14482.
- J. H. Krijthe and M. Loog. *The pessimistic limits and possibilities of margin-based losses in semi-supervised learning.* In NeurIPS, 2018.
- H. Lang, D. Sontag, and A. Vijayaraghavan. *Theoretical analysis of weak-to-strong generalization.* arXiv:2405.16043, 2024.
- M. Li, B. Ma, and L. Wang. *On the closest string and substring problems.* Journal of the ACM, 49(2):157–171, 2002. arXiv:cs/0002012.
- C. Liu, Y. Dong, and Q. Lei. *Does weak-to-strong generalization happen under spurious correlations?* In ICLR, 2026. arXiv:2509.24005.
- S. Mazuelas, A. Zanoni, and A. Pérez. *Minimax classification with 0–1 loss and performance guarantees.* In NeurIPS, 2020.
- S. Mazuelas, M. Romero, and P. Grünwald. *Minimax risk classifiers with 0–1 loss.* Journal of Machine Learning Research, 24:1–48, 2023.
- A. Mazzetto, C. Cousins, D. Sam, S. H. Bach, and E. Upfal. *Adversarial multiclass learning under weak supervision with performance guarantees.* In ICML, PMLR 139, 2021.
- A. Mulgund and C. Pabbaraju. *Relating misfit to gain in weak-to-strong generalization beyond the squared loss.* In ICML, PMLR 267:45129–45150, 2025.
- D. Oliveira and E. Paquette. *Quadratic weak-to-strong generalization in random feature networks via random matrix theory.* arXiv:2610.09044, 2026.
- C. Sawade, N. Landwehr, and T. Scheffer. *Active comparison of prediction models.* In NeurIPS, 2012.
- C. Shin, J. Cooper, and F. Sala. *Weak-to-strong generalization through the data-centric lens.* In ICLR, 2025.
- R. P. Stanley. *Two poset polytopes.* Discrete & Computational Geometry, 1:9–23, 1986.
- D. X. Wu and A. Sahai. *Provable weak-to-strong generalization via benign overfitting.* In ICLR, 2025. arXiv:2410.04638.
- G. Xu, W. Yao, Z. Wang, and Y. Liu. *Weak-to-strong generalization via Bregman bias–variance decomposition.* In ICML, PMLR 306:142497–142525, 2026.
- M. Zeinalpour and A. Najafi. *An active-bottleneck mechanism for weak-to-strong generalization.* arXiv:2609.33835, 2026.
