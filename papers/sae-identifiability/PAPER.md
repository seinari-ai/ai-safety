# When a Singleton Detector Goes Silent: Feature Absorption, Slot Ablations, and Exact Dropout Thresholds in Sparse Autoencoders

**Seinari Research** · December 2026

> **Formal verification:** All core theorems are machine-checked in Lean 4 (`v4.33.0`, `--trust=0`, Mathlib `v4.33.0`) across 21 modules, 686 declarations, and 466 theorem constants (200 written theorems, 17 private) with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and transitive axiom closure `{propext, Classical.choice, Quot.sound}`. See [README.md](README.md), [Audit.lean](Audit.lean), and [LITERATURE.md](LITERATURE.md).

---

## Abstract

A sparse autoencoder (SAE) slot ablation can switch off a feature probe even when the encoder produces the exact same latent code with and without that feature present. We analyze global and near-global population minimizers of shared affine JumpReLU autoencoders with free decoder columns across two complementary settings, formalizing the core theorems in Lean 4.

In **Part I**, we construct a scalable family of populations ($m \ge 128$ planted features in ambient dimension $d \ge m$, with an open set of non-orthogonal dictionaries and strengths) linked by a fixed-point-free permutation $p$ (such as a single cycle) and trained with a **learned decoder intercept** $c$. Holding the population, width, architecture, and intercept class fixed, varying only the firing price $\lambda$ produces a sharp qualitative separation:
- At the low price ($\lambda = 10^{-14}$), every matched-width ($m$) global minimizer sets $c = 0$ and recovers all planted directions and observed codes up to permutation and positive scaling, with explicit stability bounds on near-optimal fits. With one extra slot ($m+1$), the infimum lies in $[(130m-1)\lambda, 130m\lambda]$, and whenever $p$ has a cycle of length $\ge 3$ an optimal recoding attains $(130m-1)\lambda$ by recoding all 64 joint observations along one edge to save a single firing.
- At the high price ($\lambda = 0.16$), at both widths $m$ and $m+1$, for **every** fit within $m/1000$ of the infimum (expected excess risk $\le 1/98000$), on at least **78%** of joint points the secondary singleton's slot is silent while a single other slot fires with decoded secondary-coordinate contribution in $[0.30b, 1.70b]$ and distance $\ge 0.03$ from every planted line; on at least **67%** of joint points that active slot is precisely the primary singleton's slot. On those positives, ablating the primary slot switches off a thresholded secondary probe. Yet at every matched-width high-price optimum, adding the secondary feature changes its decoded coordinate by at most **4.8%** of its true amplitude, and on the orthonormal cycle an explicit fit within $0.0004m$ of the infimum at either width has **zero response** and triggers the probe on every matched negative.

In **Part II**, we isolate a companion single-joint fixed-origin model ($m$ singletons plus one $s$-feature joint observation of mass $q > 0$, fixed zero intercept) in which the exact first dropout threshold $q_* = [AB - (A-\rho)\lambda] / [\lambda(sA - \lambda)]$ and the complete optimal cost envelope $\min J = m\lambda + q \min_{1 \le k \le s}(b_k + k\lambda)$ are solved in closed form inside a singleton-separation window. We realize every optimal code table with one shared affine JumpReLU encoder, exhibit a rational overcomplete witness ($d=5, m=6$) with exact $33/1393$ transferred versus $1360/1393$ erased signal, prove that uniform amplitude scaling flips the phase at fixed dictionary, support law, and penalty, and establish exact companion characterizations for Top-1 (without any mass window) and a strict-nesting $\ell^1$ baseline.

---

## 1. Introduction

Sparse autoencoders (SAEs) are widely used in mechanistic interpretability to decompose neural network activations into sparse, human-interpretable latent directions. Empirically, however, trained SAEs exhibit **feature absorption**: when a secondary feature co-occurs systematically with a primary feature, the latent that detects the secondary feature in isolation can fall silent on co-occurring inputs while the primary feature's latent absorbs a component along the secondary direction (Chanin et al., 2024; Chanin & Garriga-Alonso, 2026).

This phenomenon raises two foundational questions for interpretability and AI safety evaluations:
1. **Is feature absorption merely an artifact of greedy training, local minima, or suboptimal tuning, or is it forced across all global and near-global population minimizers of the SAE objective?**
2. **When a slot ablation switches off a downstream probe for a secondary feature, does that intervention certify that the SAE code detected the secondary feature's presence in the input?**

We answer both questions rigorously at the population level for shared affine JumpReLU SAEs with free decoder columns, characterizing **every** global optimum (and, in Part I, every fit in an explicit nonzero excess-risk sublevel) rather than merely comparing two fixed candidate dictionaries.

Our results split cleanly into two parts:
- **Part I (Sections 2–4):** A scalable overlapping-pair cycle model ($m \ge 128$, learned decoder intercept $c$, widths $m$ and $m+1$) showing that changing the firing price $\lambda$ alone moves the entire global-optimum class from exact recovery ($\lambda = 10^{-14}$) to quantitative absorption on $\ge 67\%$ of overlapping positives ($\lambda = 0.16$) throughout an explicit excess-risk sublevel. We prove a sharp separation between *decoded contribution under slot ablation* and *sensitivity to feature presence against matched negatives*.
- **Part II (Sections 5–8):** A single-joint fixed-origin model where the exact first firing-dropout threshold $q_*$ and the full optimal cost across all active cardinalities $1 \le k \le s$ are computed exactly, together with an amplitude-rescaling phase flip, an exact unrestricted-in-mass Top-1 phase transition, and an exact strict-nesting $\ell^1$ baseline.

Throughout, we maintain a strict boundary between machine-checked Lean theorems and paper corollaries derived directly from them (catalogued in Section 10). All results concern population objectives; we make no claims about stochastic gradient descent convergence or finite-sample estimation.

---

## 2. Part I: Overlapping Pairs with a Learned Decoder Intercept

### 2.1 Population and geometry

Let $m \ge 128$ be the number of planted features, $d \ge m$ the ambient dimension, and $p : I \to I$ a fixed-point-free permutation on an index set $I$ of cardinality $m$ (for instance, a single cycle $p(i) = i + 1 \pmod m$ of arbitrary length $m \ge 128$). Assume dictionary columns $D_i \in \mathbb{R}^d$ and dual calibration vectors $L_i \in \mathbb{R}^d$ satisfying

$$\langle L_i, D_j \rangle = \delta_{ij}, \qquad \|D_i\| \le 1.01, \qquad \|L_i\| \le 1.01 \qquad (i, j \in I).$$

The calibration vectors $L_i$ are geometric witnesses only; the optimization problem is completely unconstrained by them.

**Open-set corollary (paper deduction).** Holding the support graph, sample weights, and primary amplitudes fixed, this geometry contains a nonempty open set of dictionaries and strengths. Perturbing any isometry $Q : \mathbb{R}^m \to \mathbb{R}^d$ by any matrix $E$ with operator norm $\|E\|_{\mathrm{op}} < 0.009$ (in particular, any perturbation with Frobenius norm $< 0.009$) places all singular values of $D = Q + E$ in $(0.991, 1.009)$, so the columns of $L = D(D^\top D)^{-1}$ have Euclidean norm at most $1/0.991 < 1.01$. Signed, nonconstant pairwise correlations are therefore permitted; the dual condition requires only full column rank.

For each primary index $i \in I$, take 64 secondary strengths $b_{ir} \in [0.099, 0.101]$ ($r \in \mathrm{Fin}\,64$) separated by at least $10^{-5}$: $|b_{ir} - b_{ir'}| \ge 10^{-5}$ for $r \ne r'$. The population puts nonnegative weights on $65m + 1$ distinct observations:

| Input $x$ | Weight per input | Count | Total weight | Planted firing count |
|---|---:|---:|---:|---:|
| $0$ | $32m$ | $1$ | $32m$ | $0$ |
| $D_i$ | $2$ | $m$ | $2m$ | $1$ |
| $y_{ir} = D_i + b_{ir} D_{p(i)}$ | $1$ | $64m$ | $64m$ | $2$ |

The total weight is $98m$; dividing any sum risk by $98m$ converts it to expected loss. The explicit orthonormal cycle in `SAE/Cycles.lean` sets $D = L = I$, $p(i) = i + 1 \pmod m$, and $b_{ir} = 0.099 + r/40000$ ($0 \le r < 64$) for every $m = n + 128$. Shifting the left endpoint by $0.0001$ allows independent strength perturbations of magnitude $< 7 \times 10^{-6}$.

Every planted feature $i$ appears in isolation at $D_i$, as the primary feature on 64 joint points $y_{ir}$, and as the secondary feature on 64 joint points $y_{p^{-1}(i), r}$. Thus the singleton detector for feature $i$ is also the secondary detector tested on the incoming edge $(p^{-1}(i), i)$. The joint mass fraction is $64/98$ and the mean planted activity is $(2m + 2 \cdot 64m)/(98m) = 130/98$, both independent of width $m$.

### 2.2 Shared affine JumpReLU architecture and objective

A width-$h$ network $F = (W, \beta, \theta, U, c)$ ($h = |J| \in \{m, m+1\}$) uses one shared affine JumpReLU encoder and one free decoder with learned intercept $c \in \mathbb{R}^d$:

$$z_j(x) = s_j(x)\,\mathbf{1}\{s_j(x) > \theta_j\}, \qquad s_j(x) = \langle W_j, x \rangle + \beta_j, \qquad \theta_j \ge 0, \qquad \hat{x}(x) = c + \sum_{j \in J} z_j(x) U_j.$$

Neither the decoder columns $U_j$ nor the intercept $c$ are constrained in norm or direction. A pre-encoder translation $x - c_{\mathrm{enc}}$ is absorbed into $\beta_j$. Positive row rescaling with matching threshold rescaling and inverse column rescaling makes unit normalization of nonzero decoder columns harmless.

The per-example cost and weighted sum objective are

$$\ell_\lambda(x) = \|x - \hat{x}(x)\|^2 + \lambda \|z(x)\|_0, \qquad J_\lambda(F) = 32m\,\ell_\lambda(0) + 2\sum_{i \in I} \ell_\lambda(D_i) + \sum_{i \in I}\sum_{r=0}^{63} \ell_\lambda(y_{ir}).$$

All lower bounds in Lean actually hold against arbitrary nonnegative code tables (not merely affine ones), whereas all upper bounds are witnessed by explicit shared affine JumpReLU networks (`SAE/Network.lean`, `SAE/Extra.lean`).

### 2.3 Shared benchmark witnesses

In `SAE/Network.lean`, `bench P a θ` sets encoder rows $W_i = L_i$, biases $\beta_i = 0$, threshold $\theta \ge 0$, intercept $c = 0$, and decoder columns $U_i = D_i + a D_{p(i)}$:
- **Planted witness (`planted`, $a = 0, \theta = 0$):** Every observation receives its exact planted code with zero reconstruction error, giving $J_\lambda = 130m\lambda$.
- **Rotated absorption witness (`rotated`, $a = 0.1, \theta = 0.5$):** On every singleton $D_i$ and every joint point $y_{ir}$, only slot $i$ fires with code $1$, while the origin is silent. Singleton squared error is at most $(0.1 \cdot 1.01)^2$, and each joint squared error is at most $(0.001 \cdot 1.01)^2$. Summing over $2m$ singleton copies and $64m$ joint points yields
  $$J_\lambda(\text{rotated}) \le (66\lambda + 0.021)m.$$
  At $\lambda = 0.16$, this beats the planted cost $130m\lambda = 20.8m$ by at least $(64 \cdot 0.16 - 0.021)m = 10.219m$, an expected-risk reduction of at least $10.219/98 > 0.104$.
- **Extra-slot padding (`padRisk`):** Appending one silent slot lifts any width-$m$ witness to width $m+1$ with identical risk.

---

## 3. Part I: Low-Price Recovery and Extra-Slot Recoding

Fix the low firing price $\lambda_{\mathrm{low}} = 10^{-14}$.

### 3.1 Matched-width recovery and near-optimal stability

**Theorem 3.1 (Low-price recovery and stability; `SAE.Graph.minimum`, `matchNear`, `Matching.errors`, `recovery`).**
At $\lambda = 10^{-14}$ and matched width $h = m$:
1. The global minimum of $J_\lambda$ is exactly $130m\lambda$.
2. Every global minimizer $F$ satisfies $c = 0$, and there exist a bijection $e : I \xrightarrow{\sim} J$ and positive scales $a_i = z_{e(i)}(D_i) > 0$ such that $a_i U_{e(i)} = D_i$ for all $i \in I$, and $z_{e(i)}(x) = a_i \langle L_i, x \rangle$ on the entire population ($0$, every $D_k$, and every $y_{kr}$).
3. For any near-optimal fit with sum excess $0 \le \delta \le \lambda/2$ (i.e., $J_\lambda(F) \le 130m\lambda + \delta$, expected excess $\le \lambda/(196m)$), the origin remains silent, the singletons still fire unique distinct slots defining a bijection $e : I \xrightarrow{\sim} J$, and
   $$32m\|c\|^2 \le \delta, \qquad \|D_i - c - a_i U_{e(i)}\|^2 \le \delta/2, \qquad 2\lambda \le \ell_\lambda(y_{ir}) \le 2\lambda + \delta.$$

### 3.2 Proof sketch: packing through a moving center

The main technical obstacle with a learned intercept $c$ is that an arbitrarily large $c$ could in principle reduce the firing count on a subset of observations before the origin penalty takes effect. `SAE/Offset.lean` resolves this via a pivot-exclusion packing argument.

Group the 65 distinct nonzero observations per primary $i$ as one copy of $D_i$ plus its 64 joint points $y_{ir}$, reserving the second copy of each singleton $D_i$. Call a row *cheap* if $\ell_\lambda(x) < 2\lambda$. By Cauchy–Schwarz with $\|L_i\| \le 1.01$, every cheap row has dual coordinate error $< 1.01\sqrt{2\lambda} < 2 \times 10^{-7} =: \tau$.

- **Pivoting out an unbounded center:** If $|\langle L_i, c \rangle| \le \tau$ for all $i$, retain all rows. Otherwise pick $w \in I$ maximizing $|\langle L_w, c \rangle|$ and temporarily drop the two primary groups $w$ and $p^{-1}(w)$ (at most $2 \cdot 65 = 130$ rows, costing at most $260\lambda$ in the lower bound). Every retained row $x$ satisfies $\langle L_w, x \rangle = 0$.
- **Single-slot exclusivity (`distinct`, `regularHot`, `pack`):** No retained cheap row can be blank (its primary coordinate is $1$, whereas a blank fit forces small intercept coordinates via the pivot test or initial small-center condition). Thus each retained cheap row activates exactly one slot. If two distinct retained cheap rows $x, y$ activated the same slot, ordering their decoded contributions in ratio $t \in [0, 1]$ yields
  $$|\langle L_i, x \rangle - t\langle L_i, y \rangle - (1-t)\langle L_i, c \rangle| \le 2\tau \qquad \forall i \in I.$$
  Evaluating at the pivot coordinate $w$ (where $\langle L_w, x \rangle = \langle L_w, y \rangle = 0$) gives $|(1-t)\langle L_w, c \rangle| \le 2\tau$, and by maximality of $w$ this bounds $|(1-t)\langle L_i, c \rangle| \le 2\tau$ for *every* $i$, regardless of $\|c\|$. Hence $|\langle L_i, x \rangle - t\langle L_i, y \rangle| \le 4\tau$. Comparing primary coordinates forces the same primary index and $1 - t \le 4\tau$; comparing secondary coordinates then gives $|b_{ir} - b_{ir'}| \le 4\tau(1 + 0.101) < 10^{-5}$, contradicting the minimum spacing of $10^{-5}$.
- **Pinning the origin (`pin`, `floor`):** Each slot can therefore serve at most one retained cheap row, saving at most $\lambda$ per slot. If the origin cost at least $\lambda$, total cost even without the reserved singletons would be at least $(32m + 130m - h - 260)\lambda = (162m - h - 260)\lambda > (130m + 1/2)\lambda$ for $m \ge 128$ and $h \le m + 1$. Thus on the sublevel $J_\lambda \le (130m + 1/2)\lambda$, the origin is silent and $|c_i| \le \tau$ everywhere. Repeating the packing without dropping any groups yields $J_\lambda(F) \ge (130m - h + m)\lambda = (131m - h)\lambda$—that is, $130m\lambda$ at $h = m$ and $(130m - 1)\lambda$ at $h = m + 1$.

At $h = m$, every slot is consumed by the $m$ cheap singletons, so every joint row costs at least $2\lambda$, yielding exact equality and recovery (`Recovery.lean`).

### 3.3 One extra slot: recoding an entire edge to save one firing

**Theorem 3.2 (Extra-slot bracket and exact cycle recoding; `SAE.Graph.extra`, `extraExact`).**
At $\lambda = 10^{-14}$ and width $h = m + 1$:
1. The global infimum satisfies $(130m - 1)\lambda \le \inf_F J_\lambda(F) \le 130m\lambda$ for every fixed-point-free permutation $p$.
2. Whenever $p$ contains a cycle of length $\ge 3$ (i.e., some $i$ with $p(p(i)) \ne i$), the lower endpoint $(130m - 1)\lambda$ is **attained** by a shared affine JumpReLU network with zero intercept, so every global optimum beats the planted code table.

*Construction (`SAE/Extra.lean`).* Choose $i$ with $p^2(i) \ne i$, set $j = p(i)$, and let $B = \max_r b_{ir}$. Add a dedicated decoder column $U_{\mathrm{new}} = D_i + B D_j$. Writing $u(x) = \langle L_i, x \rangle$ and $v(x) = \langle L_j, x \rangle$, replace the encoder scores of slots $i$ and $j$ and define the new slot's score by

$$s_i(x) = u(x) - \frac{v(x)}{B}, \qquad s_j(x) = v(x) - u(x), \qquad s_{\mathrm{new}}(x) = \frac{u(x) + v(x) - 1}{B},$$

all with threshold $\theta = 0$. Off edge $(i, j)$, because $p(j) \ne i$, at least one of $u(x), v(x)$ vanishes while both lie in $[0, 1]$; thus $s_i, s_j$ reproduce the planted codes and $s_{\mathrm{new}} \le 0$ stays silent. Along edge $(i, j)$, where $u = 1$ and $v = b_{ir} \in (0, B]$, the three responses are $(1 - b_{ir}/B,\, 0,\, b_{ir}/B)$, which reconstruct $D_i + b_{ir}D_j$ with zero error and save exactly one firing at the unique maximum strength $b_{ir} = B$. Thus saving a single firing at the global optimum recodes all 64 joint observations along that edge. For permutations consisting entirely of 2-cycles (transpositions), the theorem provides the bracket $[(130m-1)\lambda, 130m\lambda]$.

---

## 4. Part I: High-Price Absorption, Decoded Contribution, and Slot Ablations

Now keep the **exact same population, width, architecture, and learned intercept class**, and raise only the firing price to $\lambda_{\mathrm{high}} = 0.16$.

### 4.1 Certified decoded secondary contribution on $\ge 78\%$ of joint points

**Theorem 4.1 (High-price absorption certificate; `SAE.Graph.budget`, `countGood`, `failure`, `certify`).**
At $\lambda = 0.16$ and either width $h = m$ or $h = m + 1$, let $F$ be **any** network satisfying $J_\lambda(F) \le J_\lambda(\text{rotated}) + m/1000$ (which includes every fit within $m/1000$ of the global infimum, i.e., expected excess risk $\le 1/98000$). Then:
1. The origin is silent, every nonzero observation activates at least one slot, and writing $r(x) = \ell_\lambda(x) - \lambda$ for nonzero excess,
   $$32m\|c\|^2 + 2\sum_{i \in I} r(D_i) + \sum_{i,r} r(y_{ir}) \le 0.022m, \qquad |\langle L_i, c \rangle| \le 0.027 \quad (\forall i \in I).$$
2. On at least **78%** of all $64m$ joint points $x = y_{ir} = D_i + b D_j$ ($j = p(i)$, $b = b_{ir}$), letting $v = \sum_{k \in J} z_k(x) U_k$ denote the decoder contribution without intercept:
   - The secondary singleton $D_j$ activates a unique slot, which is **silent** on $x$, while **exactly one** other slot fires on $x$.
   - The decoded vector $v$ stays strictly away from every planted line: $\inf_{k \in I,\, t \in \mathbb{R}} \|v - t D_k\| \ge 0.03$. (This distance is invariant to code rescaling.)
   - The decoded secondary-coordinate contribution $\langle L_j, v \rangle$ satisfies
     $$\frac{\langle L_j, v \rangle}{b} \in [0.30, 1.70], \qquad 1 - \frac{\langle L_j, c + v \rangle}{b} \in [-0.42, 0.42].$$
     Here $1 - \langle L_j, c + v \rangle/b$ is the signed erased fraction (negative values correspond to overshoot); the two quantities satisfy $\langle L_j, v \rangle / b + (1 - \langle L_j, c + v \rangle / b) = 1 - \langle L_j, c \rangle / b$, explicitly accounting for the learned intercept.

*Proof sketch (`Certificate.lean`, `Failure.lean`).* If any nonzero observation had $\ell_\lambda(x) < \lambda$, it would be blank and force $|\langle L_i, c \rangle| > 0.58$ for its primary $i$. Testing the same dual coordinate $L_i$ on the origin and all other $m - 1$ primary groups would force cost at least $\lambda$ per sample on $(98m - 66)$ weight units, exceeding the benchmark sublevel. Hence every nonzero observation pays at least $\lambda$, yielding the residual budget $0.022m$.

Assign each joint point $e = (i, r)$ the amortized charge $q(e) = r(y_{ir}) + r(D_{p(i)})/32$. Because $p$ is a bijection, summing $q(e)$ over all $64m$ joint points equals the exact nonzero excess $\sum r(y_{ir}) + 2\sum r(D_j) \le 0.022m$. By Markov's inequality, at most $0.022m / 0.0016 = 13.75m$ joint points have $q(e) \ge 0.0016$, leaving more than $78\%$ ($50.25/64 > 0.785$) with $q(e) < 0.0016$. On each such point, $r(y_{ir}) < 0.0016 < \lambda$ and $r(D_j) < 0.052 < \lambda$, so both $y_{ir}$ and $D_j$ activate exactly one slot, with dual coordinate residuals $< 0.041$ and $< 0.24$, respectively. Comparing primary and secondary probe ratios reverses the ordering between $D_j$ and $y_{ir}$, ruling out positive multiples of the same column. Moreover, $\langle L_j, v \rangle \ge 0.099 - 0.041 - 0.027 = 0.031$ while $\langle L_i, v \rangle$ is much larger; since every planted line $t D_k$ vanishes in at least one of the two coordinates $L_i, L_j$, $\|v - t D_k\| \ge 0.031/1.01 > 0.03$.

### 4.2 Primary-slot reuse on $\ge 67\%$ of joint points

**Theorem 4.2 (Primary-slot reuse; `SAE.Graph.reuse`).**
Under the same hypotheses as Theorem 4.1 (at either width $m$ or $m+1$, $m \ge 128$), on at least **67%** of all $64m$ joint points, all conclusions of Theorem 4.1 hold **and** the unique slot firing on $y_{ir}$ is precisely the unique slot firing on the primary singleton $D_i$.

*Proof sketch (`Reuse.lean`).* Call a primary anchor $D_i$ *good* if $r(D_i) < 0.12$. The residual budget $2\sum r(D_i) \le 0.022m$ guarantees at least $109m/120$ good anchors. On any good anchor or certified joint point, its sole active column has a strict unique largest dual coordinate at its primary index ($1 - 0.38 > 0.101 + 0.38$). Therefore good anchors occupy pairwise distinct slots, and any certified joint point that fails to reuse its primary anchor's slot must occupy a slot outside the image of all good anchors. Each such outside slot can win for at most one primary (hence at most 64 certified joint points). Packing 64 tagged copies of every good anchor together with all non-reusing certified joint points into $64h$ slot-tag pairs shows that at most $64(h - 109m/120)$ certified points fail to reuse their primary slot. For $h \le m + 1$ and $m \ge 128$, subtracting this bound from the 78% count leaves strictly more than 67%.

### 4.3 Slot ablations versus matched negatives

Define the linear readout probe for feature $j$ on the reconstruction as $f_j(x) = \langle L_j, \hat{x}(x) \rangle$.

**Corollary 4.3 (Ablation success without detection sensitivity; paper corollary from `Hits`, `reuse`, `budget`, `matchedNegative`).**
On the $\ge 67\%$ certified primary-reusing positives $x = y_{ir} = D_i + b D_j$:
1. **Holding the input fixed (slot ablation):** Zeroing the secondary singleton's slot changes $f_j(x)$ by $0$ (it is already silent). Zeroing the primary singleton's slot lowers $f_j(x)$ by $\langle L_j, v \rangle \ge 0.30b$, switching the thresholded probe $\mathbf{1}\{f_j > 0.05\}$ from positive (since $f_j(x) \ge 0.58 \cdot 0.099 > 0.05$) to negative (since $|f_j|_{\text{ablated}} = |\langle L_j, c \rangle| \le 0.027 < 0.05$).
2. **Holding the primary fixed (matched negative):** Comparing $y_{ir} = D_i + b D_j$ against its matched negative $D_i$, the rotated benchmark `bench P 0.1 0.5` outputs the **identical latent code** on both inputs and produces $f_j(D_i) = f_j(y_{ir}) = 0.1 > 0.05$, triggering a false positive on every matched negative (`SAE.Graph.matchedNegative`).

Even more strongly, near-blindness to the secondary feature is not a quirk of one benchmark fit—it holds at **every matched-width high-price global optimum**, and exact zero-response indistinguishability holds inside the certified tolerance at both widths:

**Theorem 4.4 (Universal 4.8% response cap at matched width, and zero-response near-optimality; paper argument using `budget`, `winner`, `lineResponse`, `matchedNegative`).**
At $\lambda = 0.16$:
1. **Every matched-width ($h = m$) global optimum** satisfies, on **every** joint point $y_{ir} = D_i + b D_j$,
   $$|f_j(D_i + b D_j) - f_j(D_i)| = |\langle L_j, \hat{x}(D_i + b D_j) - \hat{x}(D_i) \rangle| \le 0.048\,b,$$
   and triggers the probe $f_j(D_i) > 0.05$ on every matched negative $D_i$.
2. On the orthonormal cycle (`SAE/Cycles.lean`), at **both** widths $m$ and $m+1$, the explicit identical-code fit `bench P t (1/2)` with $t = 64\bar{b}/66$ ($\bar{b} = 0.0997875$) has exact zero response $f_j(y_{ir}) - f_j(D_i) = 0$, triggers $f_j(D_i) = t > 0.05$ on every matched negative, and lies within $0.0004m$ of the global infimum in sum risk (strictly inside the $m/1000$ sublevel of Theorems 4.1–4.2).

*Proof (fixed-center projection comparison).* Let $h = m + s$ with $s \in \{0, 1\}$. For any fit in the benchmark sublevel, $\|c\| \le \sqrt{0.022/32} < 0.027$. Partition the nonzero observations into the $m$ primary groups (each consisting of 2 copies of $D_i$ and 64 joint points $y_{ir}$). Let $E_i$ be group $i$'s total excess over $66\lambda$, and let $\phi_i(c)$ be the least sum of squared distances of these 66 centered points ($x - c$) to a one-dimensional line through the origin. Evaluating on $D_i + 0.1 D_j - c$ with unit coefficient shows $\phi_i(c) \le 0.021$.

- *Realizing all optimal lines in one encoder:* Orient a minimizing unit direction $u_i$ so that $a_i = \langle D_i - c, u_i \rangle \ge 0$, and put $g_i = \langle D_j, u_i \rangle$. The singleton residual has norm at most $\sqrt{0.021/2} < 0.103$; since $\|D_i\| \ge 1/1.01$, Pythagoras gives $0.957 < a_i \le 1.037$ and $\|D_i - a_i u_i\| \le 0.130$. Applying $L_j$ yields $|\langle L_j, u_i \rangle| \le 1.01 \cdot 0.130 / 0.957 < 0.14$, and since $\|L_j - D_j\|^2 \le 0.0402$, $|g_i| \le 0.341$. Setting encoder row $W_i = a_i L_i + g_i L_j$, bias $0$, threshold $1/2$, and decoder column $u_i$ produces exact projection coefficient $a_i + b g_i > 1/2$ on group $i$ (including $b = 0$) and score $\le 0.101 \cdot 1.037 + 0.341 < 1/2$ on all other inputs. Hence $66m\lambda + 32m\|c\|^2 + \sum_i \phi_i(c)$ is achieved by a valid width-$m$ (and padded width-$(m+1)$) network.
- *Forced projection at matched width ($s = 0$):* Let $Z$ and $S$ count primaries with zero and with multiple winning slots in the sense of `Wins` (`Reuse.lean`). Because each slot wins for at most one primary, $S \le Z + s$. If primary $i$ has one winner, either $E_i \ge 0.12 > \phi_i(c)$ or every row in group $i$ has excess $< 0.12$, in which case `winner` forces all 66 rows to use that single slot and $E_i \ge \phi_i(c)$ (with equality forcing exact orthogonal projection onto a minimizing line). If primary $i$ has zero winners, every row pays at least $0.12$ in excess; if it has multiple winners, $E_i \ge 0$. Therefore
  $$\sum_{i \in I} (E_i - \phi_i(c)) \ge (66 \cdot 0.12 - 0.021) Z - 0.021 S \ge 7.878 Z - 0.021 s.$$
  When $s = 0$, the right-hand side is $\ge 7.878 Z \ge 0$. Minimizing the continuous objective $32m\|c\|^2 + \sum_i \phi_i(c)$ over the compact ball $\|c\| \le 0.027$ and unit spheres attains the global minimum. At every matched-width optimum, $Z = S = 0$ and equality holds group by group: $\hat{x}(y_{ir}) - \hat{x}(D_i) = b g_i u_i$. Lean's `SAE.Graph.lineResponse` verifies $|\langle L_j, b g_i u_i \rangle| \le 0.341 \cdot 0.14 b < 0.048 b$ directly from the projection identities and error bounds. Averaging over the 64 joint points in group $i$ yields at least one point with secondary error $\le 1.01\sqrt{0.021/64}$, so $f_j(D_i) \ge 0.099 - 1.01\sqrt{0.021/64} - 0.048 \cdot 0.101 > 0.05$ on every matched negative.
- *Zero-response tolerance on the orthonormal cycle:* Set $\bar{b} = 0.0997875$ and $t = 64\bar{b}/66$. The identical-code fit `bench P t (1/2)` has group distortion
  $$U = 2t^2 + \sum_{r=0}^{63} \left(0.099 + \frac{r}{40000} - t\right)^2 < 0.0193253.$$
  For any competing center $c$ in the sublevel, subtracting the group mean before projecting shows that the fluctuations along $D_j$ contribute $U(1 - g_i^2)$ while the mean contributes a nonnegative term, so $\phi_i(c) \ge U(1 - g_i^2)$. The $D_j$ coordinate of the singleton residual gives $0.957|g_i| \le 0.103 + |\langle D_j, c \rangle|$. Since the successors $D_{p(i)}$ are orthonormal, the $\ell^2$ triangle inequality gives
  $$\sum_{i \in I} g_i^2 \le \left(\frac{0.103\sqrt{m} + 0.027}{0.957}\right)^2 < 0.0122m \qquad (m \ge 128).$$
  Combining with the winner inequality yields $\sum_i E_i \ge (1 - 0.0122)mU - 0.021s$. Dropping the nonnegative origin term, the identical-code fit's gap above the global infimum is at most $0.0122mU + 0.021s < 0.0004m$ for both $s = 0$ and $s = 1$ (worst case $m = 128, s = 1$: gap $\le 0.00039984m < 0.0004m$).

*Infimum-to-benchmark bridge (paper corollary).* Lean states `countGood` and `reuse` for $J_\lambda(F) \le J_\lambda(\text{rotated}) + m/1000$. Because `rotated` (padded via `padRisk` at width $m+1$) is feasible, $\inf_G J_\lambda(G) \le J_\lambda(\text{rotated})$, so every fit within $m/1000$ of the global infimum automatically lies in the Lean-certified sublevel without assuming attainment at width $m+1$.

---

## 5. Part II: One Joint Observation with Fixed Origin — Exact First Dropout Threshold

Part I gives widely separated sufficient prices ($\lambda = 10^{-14}$ vs. $\lambda = 0.16$) with a learned intercept. Part II studies a complementary fixed-origin population in which the **exact first dropout boundary** and the **complete optimal cost across every active support size** can be solved in closed form.

### 5.1 Population, Gram geometry, and singleton-separation window

Let $D = (D_1, \dots, D_m)$ be a unit-column dictionary in $\mathbb{R}^d$ (possibly overcomplete, $m > d$) and let $S \subseteq \{1, \dots, m\}$ be an active block of cardinality $2 \le s \le m$. Place weight $1$ on each singleton $D_i$ ($i = 1, \dots, m$) and weight $q > 0$ on the single joint observation $y = \sum_{i \in S} D_i$. Dividing by $m + q$ yields expectations; equivalently, $q$ is the conditional odds of the joint event versus the singleton given that a member of $S$ is active.

Assume the Gram geometry

$$0 \le \rho \le \mu < 1, \qquad \rho \le \langle D_i, D_j \rangle \le \mu \quad (i \ne j), \qquad \langle D_i, D_j \rangle = \rho \quad (i \in S,\, j \ne i).$$

Set $B = 1 - \rho > 0$ and $A = B + s\rho > 0$. Then $\|y\|^2 = sA$, $\langle D_i, y \rangle = A$ for $i \in S$, and $\langle D_i, y \rangle = s\rho$ for $i \notin S$. The active block $\{D_i : i \in S\}$ is linearly independent (`SAE/Coherence.lean`, `Plant.independent`, `Plant.dimension`), forcing $s \le \min(d, m)$, while the remaining columns may have arbitrary pairwise coherences in $[\rho, \mu]$ and arbitrary overcompleteness $m > d$.

We optimize a width-$m$ shared affine JumpReLU SAE with arbitrary real decoder columns $U_1, \dots, U_m \in \mathbb{R}^d$ and **fixed zero decoder intercept** ($c = 0$):

$$J = \sum_{i=1}^m \ell_\lambda(D_i) + q\,\ell_\lambda(y), \qquad \ell_\lambda(x) = \|x - U f(x)\|^2 + \lambda\|f(x)\|_0.$$

The planted solution attains $J_* = m\lambda + q s \lambda$. Inside the **singleton-separation window**

$$0 < \lambda < 1, \qquad q(s - 1) < 1, \qquad q(s - 1)\lambda < \min\{1 - \lambda,\; 1 - \mu\},$$

define the critical joint weight

$$q_* = \frac{AB - (A - \rho)\lambda}{\lambda(sA - \lambda)}.$$

### 5.2 Exact phase transition theorem

Given a fit $F$ whose singletons each fire a unique distinct slot $\pi(i)$ with amplitude $a_i = f_{\pi(i)}(D_i) > 0$, pass to the scale-invariant chart $R_i = a_i U_{\pi(i)}$, $t_i = f_{\pi(i)}(y) / a_i$, and active support $T = \mathrm{supp}(t)$. Define **absorption** (`Fit.Absorbs` in `SAE/Model.lean`) as $\varnothing \ne T \subsetneq S$ together with

$$\langle D_j - \rho D_i, R_i \rangle > 0 \qquad \forall i \in T,\; \forall j \in S \setminus T.$$

This strict positivity certifies that every active column acquires a positive component along every silent feature *beyond* their preexisting Gram overlap $\rho$.

**Theorem 5.1 (Exact first dropout threshold; `Plant.optimum`, `exact_phase`, `coexistence`, `absorbing`, `Fit.Optimal.normalForm`, `Fit.Absorbs.offRays`).**
Under the Gram hypotheses and singleton-separation window above, the global minimum of $J$ over all width-$m$ shared affine JumpReLU networks is attained, and:
1. **Recovery phase ($q < q_*$):** Every global optimum recovers $D$ and its observed codes on the entire population up to permutation and positive column scaling (`Fit.Recovers`).
2. **Exact coexistence ($q = q_*$):** Both the planted solution and absorbers dropping any single member of $S$ ($|T| = s - 1$) are global optima.
3. **Absorption phase ($q > q_*$):** Every global optimum has strictly smaller loss $J < J_*$, satisfies `Fit.Absorbs`, and has at least one decoder column lying strictly outside all planted rays $\bigcup_k \mathbb{R}_{\ge 0} D_k$ (`offRays`).

If $q_*$ falls outside $(0, \infty)$ or outside the window, the applicable branch holds throughout the window.

---

## 6. Part II: Complete Elimination Proof and Affine Realization

### 6.1 Budget and collision bound forcing a singleton permutation (`Population.lean`)

Every singleton costs at least $\lambda$ (an empty code costs $\|D_i\|^2 = 1 > \lambda$; two firings cost $\ge 2\lambda$). Any competitor with $J \le J_*$ must fire on $y$ (an empty code on $y$ costs $sA > s\lambda$) and activates $k \le s$ slots on $y$, leaving at most $q(s-1)\lambda$ for all excess singleton cost. The window inequalities forbid blank singletons and multi-firing singletons.

If two distinct singletons $D_i, D_j$ shared the same decoder column $u$ with positive amplitudes $a, b$, writing $v = D_i - au$ and $w = D_j - bu$ yields the collision identity (`Plant.collision`)

$$(a^2 + b^2)(\|v\|^2 + \|w\|^2) = \|bv - aw\|^2 + \|av + bw\|^2 \ge (1 - \mu)(a^2 + b^2).$$

Since $1 - \mu > q(s-1)\lambda$, no collision is possible. Hence the singleton slots form a bijection $\pi$ of the $m$ slots (`Fit.assignment`, `Fit.localization`), deriving the chart $(R, t)$ rather than assuming it.

### 6.2 Continuous rank-one decoder rotation (`Penalty.lean`)

Holding $t \ge 0$ fixed, define $w = 1 + q\sum_i t_i^2$, $v = (y - Dt)/w$, and $R_i^* = D_i + q t_i v$. Completing the square yields (`Plant.pythagoras`, `Plant.decoder_tight`)

$$\sum_{i=1}^m \|D_i - R_i\|^2 + q\|y - Rt\|^2 - \frac{q\|y - Dt\|^2}{w} = \sum_{i=1}^m \|R_i - R_i^*\|^2 + q\|y - Rt - v\|^2.$$

Thus the optimal decoder $R^*$ for a given code vector $t$ is unique and applies a rank-one rotation along the residual $v$. Comparing only fixed dictionaries misses this continuous compromise.

### 6.3 Exact cardinality envelope via root isolation (`Threshold.lean`, `Geometry.lean`, `Sharp.lean`)

For each active cardinality $1 \le k \le s$, put $C_k = B + k\rho$ and let $b_k \in [0, B/q)$ be the unique root of

$$(sA - b_k)(C_k - q b_k) = k A^2, \qquad z_k = \frac{A}{C_k - q b_k}.$$

Equivalently, $q b_k = \tfrac{1}{2}\!\left(C_k + q s A - \sqrt{(C_k - q s A)^2 + 4 q k A^2}\right)$, though Lean uses algebraic root isolation directly without radicals (`Plant.slice_exists`, `Slice.unique`). The defining identities imply $1 \le z_k$ and $k z_k \le s$.

Writing $M = \sum_i t_i$ and $V = \sum_i t_i^2$, the Gram inequalities give $\|Dt\|^2 \ge B V + \rho M^2$ and $\langle y, Dt \rangle \le A M$ (with equality forcing $T \subseteq S$), whence (`Plant.Slice.bound`, `tight`, `attain`)

$$\|y - Dt\|^2 - b_k(1 + q V) \ge (B - q b_k)\sum_{i \in T}(t_i - z_k)^2 + \rho(M - k z_k)^2 \ge 0.$$

Since $B - q b_k > 0$, equality holds if and only if $T \subseteq S$ with $|T| = k$ and $t = z_k \mathbf{1}_T$. Combining with Section 6.2 gives the exact global minimum over all networks:

$$\min J = m\lambda + q \min_{1 \le k \le s} (b_k + k\lambda).$$

At $k = s$, $b_s = 0$ and $z_s = 1$. At any $k < s$, the absorption inner product equals

$$\langle D_j - \rho D_i, R_i^* \rangle = \frac{q z_k}{1 + q k z_k^2}\, B\,[A - \rho(k - 1) z_k] > 0$$

because $k z_k \le s$ (`Plant.Slice.transfer`). Moreover, no rotated column can lie on another planted ray, because fitting $D_i$ along $D_j$ already incurs collision cost $\ge 1 - \mu$ (`offRays`).

*Total least squares remark.* For a fixed $k$-subset $T \subseteq S$, the right Gram matrix of $[D_T, \sqrt{q}\,y]$ has $k - 1$ contrast eigenvalues equal to $B$ and a $2 \times 2$ block with diagonal $(C_k, q s A)$ and off-diagonal $\sqrt{qk}\,A$; its smallest eigenvalue $q b_k < B$ is the classical Eckart–Young rank-$k$ residual with right eigenvector proportional to $(\sqrt{q}\, z_k \mathbf{1}_T, -1)$. The Lean proof goes beyond fixed-support total least squares by eliminating all slot collisions, outsider supports, negative codes, and verifying shared affine realization.

### 6.4 The first crossing (`Threshold.lean`, `Sharp.lean`)

Let $r = s - k \ge 1$ be the number of dropped firings and define $H = AB - (A - \rho)\lambda - q\lambda(sA - \lambda) = (q_* - q)\lambda(sA - \lambda)$. Subtracting the defining quadratic at $b_k$ from its value at $r\lambda$ gives the exact factorization (`Plant.Slice.scoreFactor`, `score_sign`, `first_drop`)

$$(b_k - r\lambda)\,[C_k - q b_k + q(sA - r\lambda)] = r\,[H + (r - 1)\lambda(\rho + q\lambda)].$$

Because the bracket on the left is strictly positive, $H > 0$ implies $b_k > r\lambda$ for all $r \ge 1$ (every drop loses); at $H = 0$, $r = 1$ ties while every $r \ge 2$ strictly loses; and at $H < 0$, every one-drop subset strictly beats the planted solution (even if a larger drop eventually dominates at larger $q$).

### 6.5 Shared affine JumpReLU realization (`Witness.lean`)

To prove that the unconstrained code lower bound is attained within the **shared affine JumpReLU** class, define for each $i$ the projected probe $v_i = D_i - \langle D_i, y \rangle y / (sA)$ and normalize $u_i = v_i / \langle v_i, D_i \rangle$. The Gram hypotheses ensure $\langle v_i, D_i \rangle > 0$, $\langle u_i, D_j \rangle < 1$ for $j \ne i$, and $\langle u_i, y \rangle = 0$. For $i \in T$, form the affine score

$$s_i(x) = \langle u_i, x \rangle + z_k \frac{\langle y, x \rangle - A}{sA - A},$$

while inactive rows keep $s_i(x) = \langle u_i, x \rangle$. On $D_i$, the correction vanishes; on $D_j$ ($j \ne i$), it is nonpositive; on $y$, $s_i(y) = z_k$ for $i \in T$ and $0$ otherwise. Setting each threshold $\theta_i$ to the maximum of $0$ and the off-target scores (strictly below $1$) produces exact one-hot codes on the singletons and $z_k \mathbf{1}_T$ on $y$ (`Plant.probe`, `scores`, `candidate_jump`, `Slice.candidate_loss`).

---

## 7. Part II: Rational Overcomplete Witness, Transfer Fraction, and Amplitude Rescaling

### 7.1 Rational $d = 5, m = 6$ overcomplete witness (`Examples.lean`)

Let $e_0, \dots, e_4$ be an orthonormal basis of $\mathbb{R}^5$, take $m = 6$ columns and $S = \{0, 1\}$, and set

$$(f_0, \dots, f_5) = \left(e_0,\, e_1,\, e_2,\, e_3,\, \tfrac{3e_2 + 4e_3}{5},\, \tfrac{4e_2 + 3e_3}{5}\right), \qquad D_i = \frac{3e_4 + 4f_i}{5}.$$

Then $\rho = 9/25$, $A = 34/25$, and $\mu = 609/625$ is attained by $(D_4, D_5)$ (`Example.coherence_attained`). At $\lambda = 43/50$, the exact threshold is $q_* = 26/3999$. All three rational checkpoints lie strictly inside the singleton-separation window:
- $q = 1/200 < q_*$: unique recovery phase (`Example.low`).
- $q = 26/3999 = q_*$: exact coexistence (`Example.tie`).
- $q = 12/935 > q_*$: absorbing phase (`Example.high`, `explicit_absorber`), where the global optimum drops one firing ($k = 1$) with $b_1 = 17/20$, $z_1 = 11/8$, optimal code $t = (11/8, 0, 0, 0, 0, 0)$, rotated column
  $$R_0 = D_0 + \frac{q z_1}{1 + q z_1^2}\,[D_1 + (1 - z_1) D_0],$$
  and unnormalized loss improvement $q(43/50 - 17/20) = 3/23375$.

### 7.2 Exact transferred versus erased signal (`Transfer.lean`)

For any silent member $j \in S \setminus T$, the active-block dual meter $M_j = B^{-1}(D_j - (\rho/A) y)$ satisfies $\langle M_j, y \rangle = 1$ and $\langle M_j, D_i \rangle = 0$ for all $i \in T$. Under the optimal code $t = z_k \mathbf{1}_T$, the joint reconstruction is $Dt + \eta(y - Dt)$ with

$$\eta = \frac{q k z_k^2}{1 + q k z_k^2}.$$

Thus `Plant.partition` proves that exactly fraction $\eta$ of the missing feature is transferred into the reconstruction and fraction $1 - \eta$ is erased into the residual. In the rational witness above (`Example.fractions`), the rotated column carries $24/1393$ of the missing coordinate, multiplied by activation $z_1 = 11/8$ to yield **$33/1393 \approx 2.37\%$ transferred** and **$1360/1393 \approx 97.63\%$ erased**.

This also highlights why Part I is needed: in this single-joint fixed-origin example, the joint probability is $q/(6 + q) = 2/937$ and the planted expected loss lies within $1/46850$ of optimal, so a sublevel tolerance wider than $1/46850$ still contains a fully recovering fit. Part I instead achieves $\ge 30\%$ transferred amplitude and guaranteed absorption across a nonzero excess-risk interval of $1/98000$ at every width $m \ge 128$.

### 7.3 Amplitude rescaling flips the phase (`Coherence.lean`)

Multiply every nonzero planted coefficient in the $q = 12/935$ witness by $a = 11/10$, holding the dictionary $D$, support distribution, binary co-occurrence correlations, and firing price $\lambda = 43/50$ completely fixed. Reparametrizing $U \mapsto aU$ and dividing encoder rows by $a$ preserves the full function class and scales the objective as $a^2 J(\lambda / a^2)$, lowering the effective firing price to $\lambda / a^2 = 86/121$ (`amplification`, `Fit.scale_opt_iff`). Every global optimum now **recovers** (`Example.scale_flip`). Consequently, no phase boundary stated purely in terms of $(d, m, s)$, dictionary coherence, support probabilities, and $\lambda$ can be exact: signal amplitude is an essential parameter.

---

## 8. Comparison Across Objectives: Top-1 and Strict-Nesting $\ell^1$

### 8.1 Top-1: an exact unrestricted-in-mass transition (`TopK.lean`)

Replace JumpReLU with hard Top-1 selection (keep the single largest affine preactivation, break ties with any valid mask, then apply ReLU) and squared-error loss without a firing penalty. Because $K = 1$ forbids coding $s \ge 2$ features simultaneously on $y$, the structural question is **which observations share a slot**: absorbing $y$ into one singleton's slot versus merging two singletons to free a dedicated slot for $y$.

**Theorem 8.1 (Exact Top-1 phase transition; `Fit.top_one_cases`, `Plant.pair_capped`, `Plant.top_one_phase`).**
Assume $\mu$ is attained by a pair of distinct columns $(D_a, D_b)$. For **every** $q > 0$ (no singleton-separation window required),

$$\min J_{\mathrm{Top1}} = \min\{q b_1,\; 1 - \mu\}.$$

- If $q A(s\mu - A) - \mu(1 - \mu) < 0$, every global optimum absorbs the joint event into a singleton's slot.
- If $q A(s\mu - A) - \mu(1 - \mu) > 0$, every global optimum merges two singletons at their midpoint $(D_a + D_b)/2$ and assigns the freed slot exclusively to $y$.
- At equality, both constructions tie. In particular, when $s\mu > A$, there is a finite exact switch at $q_{\mathrm{Top1}} = \mu(1 - \mu) / [A(s\mu - A)]$.

Both optima are realized by shared affine encoders: the absorbing fit takes the maximum of the Section 6.5 scores, while the merging fit scores the midpoint slot by $(D_a + D_b)/(1 + \mu)$, the dedicated joint slot by $2A(\langle y, x \rangle - A)/(sA - A)$, and all other singletons by their own directions.

*Matched comparison.* On the Section 7.1 low-weight population ($q = 1/200$, $m = 6$, fixed zero intercept), JumpReLU at $\lambda = 43/50$ recovers, whereas Top-1 absorbs $y$ into a singleton slot. This comparison changes both the hard cardinality rule and the objective, whereas Part I varies only the firing price $\lambda$ inside a single fixed architecture.

### 8.2 Strict-nesting $\ell^1$ baseline (`Hierarchy.lean`)

Consider two distinct unit vectors $u, v$ with $\langle u, v \rangle \ge 0$, where the parent occurs alone at $u$ (weight $1$) and with its child at $u + v = r w$ (unit $w$, $r > 1$, arbitrary weight $q > 0$)—so the child never appears without the parent. Optimize a two-latent affine ReLU autoencoder with unit decoder columns and per-example $\ell^1$ loss $\|x - Uz\|^2 + 2\lambda\|z\|_1$ ($0 < \lambda < 1$).

**Theorem 8.2 (Global strict-nesting $\ell^1$ absorption; `L1.slack`, `L1.equality`, `L1.twoRay`, `L1.hierarchy`).**
For any point $x = r t$ on a unit ray $t$,

$$\|rt - Uz\|^2 + 2\lambda\|z\|_1 - (2\lambda r - \lambda^2) = \|(r - \lambda)t - Uz\|^2 + 2\lambda\sum_j z_j(1 - \langle t, U_j \rangle) \ge 0.$$

Equality holds if and only if some column fires and every firing column equals $t$. Because two affine ReLU rows can simultaneously interpolate the shrunken targets $(1 - \lambda)u$ on $u$ and $(r - \lambda)w$ on $rw$, every global minimizer uses decoder rays $\{u, w\}$ with the parent latent silent on the child event, and every decoder restricted to rays $\{u, v\}$ has strictly greater loss.

This formalizes the exact global equality calculation for strict nesting (corresponding to the nested-merging lower bound noted in MAIS-O41; see [LITERATURE.md](LITERATURE.md)), without claiming priority for the merging phenomenon itself or solving the general three-event $\ell^1$ phase diagram where the child also occurs alone.

---

## 9. Scope, Limitations, and Safety Implications

1. **Population risk versus training dynamics.** Both Part I and Part II characterize global and near-global minimizers of exact population objectives. They do not analyze gradient-descent trajectories, initialization sensitivity, or finite-sample generalization error.
2. **Structured hypotheses in Part I.** Part I uses bounded dual calibration vectors ($\|D_i\|, \|L_i\| \le 1.01$), a large background-zero atom ($32m$), narrow secondary strengths ($[0.099, 0.101]$), and widely separated sufficient prices ($\lambda = 10^{-14}$ vs. $0.16$). Removing the background atom changes the learned-intercept bound; the cycle family has two-feature supports with a dominant direction per edge and does not yield a general hypergraph phase diagram or a critical price between the two regimes.
3. **Architecture sensitivity in Part II (paper deduction using §6.5 scores).** Unlike Part I, the single-joint fixed-origin model is fragile to adding either an extra slot or a learned intercept:
   - At width $m + 1$ with fixed zero intercept, exposing one dedicated column per observation ($u_i$ for singletons, $y/(sA)$ for the joint point) attains $(m + q)\lambda$ for every $q > 0, 0 < \lambda < 1$, which is globally optimal and eliminates multi-feature coding.
   - At width $m$ with a learned intercept $c = D_a$, leaving $D_a$ silent and using the other $m$ exposed rows with columns $x - c$ attains $(m - 1 + q)\lambda$, strictly beating the entire zero-intercept class and destroying the recovery phase.
   This contrast explains why Part I's moving-center packing inequality and explicit background mass are structurally essential when the decoder intercept is learned.
4. **Interpretability and safety takeaway.** In Part I, ablating the primary slot on an absorbing positive removes at least $30\%$ of the secondary feature's amplitude and flips a linear probe from positive to negative—yet the full latent code can be *identical* on the positive and its matched negative, and at every matched-width optimum the response to adding the secondary feature is at most $4.8\%$. Slot ablations on positive examples alone therefore cannot certify that an SAE latent detects the secondary feature; interpretability audits must test against matched negatives that hold the primary context fixed.

---

## 10. Machine-Checked Formalization and Verification

All core mathematical theorems are formally verified in Lean 4 (`v4.33.0`, Mathlib `v4.33.0`) under `--trust=0`. Running `./run.sh` builds all 21 library modules (`SAE.lean` plus 20 modules under `SAE/`) and runs [Audit.lean](Audit.lean), which checks source-tree import closure, runs `Seinari.auditProject \`SAE` across all **686 project declarations** (**466 theorem constants**, of which **200 are written theorems**, 17 private), rejects any custom axioms or proof shortcuts (`sorry`, `admit`, `native_decide`), and verifies transitive axiom closure `{propext, Classical.choice, Quot.sound}` on 26 headline theorems.

| Paper Result | Formalization Status | Lean Module & Identifiers |
|---|---|---|
| Part I population, witnesses, matched negative | Lean-verified | `SAE/Network.lean`: `planted`, `rotated`, `matchedNegative`; `SAE/Cycles.lean`: `orthonormal` |
| Open-set dictionary/strength perturbation | Paper corollary | Singular-value perturbation of `Law` (`§2.1`) |
| Low-price moving-center packing & floor | Lean-verified | `SAE/Offset.lean`: `distinct`, `regularHot`, `pack`, `pin`, `floor` |
| Low-price recovery & near-optimal stability | Lean-verified | `SAE/Recovery.lean`: `minimum`, `matchNear`, `Matching.errors`, `recovery`, `extra`, `padRisk` |
| Extra-slot exact cycle recoding | Lean-verified | `SAE/Extra.lean`: `extraExact` |
| High-price residual budget & 78% certificate | Lean-verified | `SAE/Certificate.lean`: `budget`; `SAE/Failure.lean`: `countGood`, `failure`, `certify` |
| High-price 67% primary-slot reuse | Lean-verified | `SAE/Reuse.lean`: `reuse`, `winner` |
| Line-projection 4.8% response bound | Lean + paper | Lean `SAE/Reuse.lean`: `lineResponse`; fixed-center optimality & $0.0004m$ zero-response tolerance on paper (`§4.3`) |
| Infimum-to-benchmark sublevel bridge | Paper corollary | Feasibility of `rotated` + `padRisk` (`§4.3`) |
| Part II model, Gram geometry, collision bound | Lean-verified | `SAE/Model.lean`, `SAE/Geometry.lean`, `SAE/Population.lean`: `collision`, `assignment`, `localization` |
| Rank-one decoder rotation & root isolation | Lean-verified | `SAE/Penalty.lean`: `pythagoras`, `decoder_tight`; `SAE/Threshold.lean`: `slice_exists`, `scoreFactor`, `score_sign` |
| Shared affine JumpReLU realization | Lean-verified | `SAE/Witness.lean`: `probe`, `scores`, `candidate_jump`, `candidate_loss` |
| Exact first dropout threshold $q_*$ & off-rays | Lean-verified | `SAE/Sharp.lean`: `Plant.optimum`, `exact_phase`, `coexistence`, `absorbing`, `normalForm`, `offRays` |
| Rational $d=5, m=6$ witness & transfer fractions | Lean-verified | `SAE/Examples.lean`: `low`, `tie`, `high`, `explicit_absorber`; `SAE/Transfer.lean`: `partition`, `fractions` |
| Amplitude rescaling phase flip | Lean-verified | `SAE/Coherence.lean`: `independent`, `dimension`, `amplification`, `scale_opt_iff`, `scale_flip` |
| Exact Top-1 transition (all $q > 0$) | Lean-verified | `SAE/TopK.lean`: `top_one_cases`, `pair_capped`, `top_one_phase` |
| Strict-nesting $\ell^1$ baseline | Lean-verified | `SAE/Hierarchy.lean`: `L1.slack`, `L1.equality`, `L1.twoRay`, `L1.hierarchy` |
| Part II width $m+1$ / learned-intercept fragility | Paper corollary | Exposing-score construction from `§6.5` (`§9`) |

---

## 11. References

1. A. Agarwal, A. Anandkumar, P. Jain, P. Netrapalli, and R. Tandon. Learning sparsely used overcomplete dictionaries. In *COLT*, PMLR 35:123–137, 2014. https://proceedings.mlr.press/v35/agarwal14a.html
2. T. Bricken, A. Templeton, J. Batson, B. Chen, A. Jermyn, et al. Towards monosemanticity: Decomposing language models with dictionary learning. *Transformer Circuits Thread*, 2023. https://transformer-circuits.pub/2023/monosemantic-features/index.html
3. D. Chanin and A. Garriga-Alonso. Feature absorption in sparse autoencoders. In *ICML*, PMLR 306, 2026. https://proceedings.mlr.press/v306/chanin26a.html
4. D. Chanin, J. Wilken-Smith, T. Dulka, H. Bhatnagar, S. Golechha, and J. Bloom. A is for absorption: Studying feature splitting and absorption in sparse autoencoders. arXiv:2409.14507, 2024 (v6, 2025). https://arxiv.org/abs/2409.14507
5. S. Chen, H. Sheen, X. Xiong, Z. Wang, and T. Yang. Feature recovery via $\ell_1$-regularized sparse autoencoders: A theoretical analysis of ReLU SAEs. arXiv:2506.14002, 2025. https://arxiv.org/abs/2506.14002
6. J. Cui, Q. Zhang, J. Gao, Y. Li, and J. Zhou. Theoretical guarantees for sparse autoencoders. In *ICLR*, 2026.
7. C. Eckart and G. Young. The approximation of one matrix by another of lower rank. *Psychometrika*, 1(3):211–218, 1936.
8. N. Elhage, T. Hume, C. Olsson, N. Schiefer, T. Henighan, et al. Toy models of superposition. *Transformer Circuits Thread*, 2022. https://transformer-circuits.pub/2022/toy_model/index.html
9. L. Gao, T. Dupré la Tour, H. Tillman, G. Goh, R. Troll, A. Radford, I. Sutskever, J. Leike, and J. Wu. Scaling and evaluating sparse autoencoders. arXiv:2406.04093, 2024. https://arxiv.org/abs/2406.04093
10. Math for AI Safety (MAIS). Open problems MAIS-O41 and MAIS-O43 (Agenda A3). GitHub, 2026. https://github.com/Math-for-AI-Safety/MAIS
11. W. Nelson, T. Karaletsos, and F. Locatello. Toward identifiable sparse autoencoders. In *ICML*, PMLR 306:92170–92187, 2026. https://proceedings.mlr.press/v306/nelson26a.html
12. A. D. Plascencia. A dominant diffuse phase in the sparse autoencoder phase diagram. arXiv:2609.10299, 2026. https://arxiv.org/abs/2609.10299
13. S. Rajamanoharan, T. Lieberum, N. Sonnerat, A. Conmy, V. Varma, J. Kramár, and N. Nanda. Jumping ahead: Improving reconstruction fidelity with JumpReLU sparse autoencoders. arXiv:2407.14435, 2024. https://arxiv.org/abs/2407.14435
14. D. A. Spielman, H. Wang, and J. Wright. Exact recovery of sparsely-used dictionaries. In *COLT*, PMLR 23:37.1–37.18, 2012. https://proceedings.mlr.press/v23/spielman12.html
15. Y. Tang, H. Saini, Z. Zhang, and Y. Wang. Identifiability of sparse autoencoders under hierarchical feature structure. arXiv:2512.05534, 2025. https://arxiv.org/abs/2512.05534
16. A. Templeton, T. Conerly, J. Marcus, J. Lindsey, T. Bricken, et al. Scaling monosemanticity. *Transformer Circuits Thread*, 2024. https://transformer-circuits.pub/2024/scaling-monosemanticity/index.html
17. M. Wu, X. Zhang, and Z. Wang. Theoretical analysis of sparse autoencoders under superposition. In *NeurIPS*, 2025. https://proceedings.neurips.cc/paper_files/paper/2025/file/764ff7477b8e24dbe01531f6791e8bdf-Paper-Conference.pdf
18. J. Zhang, P. He, Y. Yuan, H. Hu, and S. Jiao. HiPACE: Hierarchical phase-boundary analysis and controlled evaluation of feature absorption in sparse autoencoders. arXiv:2609.29551, 2026. https://arxiv.org/abs/2609.29551
