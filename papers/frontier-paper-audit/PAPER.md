# When Tied ReLU Autoencoders Recover a Dictionary, and How Fast Clipped Unlearning Suppresses an Answer

**Seinari Research** · December 2026

## Abstract

For a unit dictionary with nonpositive pairwise inner products, when do its own features minimize tied ReLU reconstruction loss? We prove that every distinct pair of dictionary vectors must be orthogonal or antipodal, and that this condition is both necessary and sufficient. The classification holds for iid nonnegative square-integrable coefficients with $0$ in their support and positive probability of a nonzero value, including atomless laws. Whenever the geometry fails, a single common row rescaling strictly lowers reconstruction loss; on Cui et al.'s unit triangle it cuts loss from $3/32$ to $3/40$ ($20\%$). Even zero loss leaves the features unidentified: at equal width, a fitted minimizer in the optimal class recovers the dictionary up to row permutation if and only if every singleton feature probe fires at most one hidden unit. For clipped group-relative unlearning, we derive an inverse-time suppression law from the population gradient: with two iid completions, a reset reference, and a binary logit, forbidden probability mass satisfies $\lim_{t\to\infty} t p_t = (1+2\delta)/\eta$, where $\delta > 0$ stabilizes the group standard deviation and $\eta > 0$ is the step size. Consequently, a clipping threshold cannot certify geometric decay, and explicit counterexamples show that both single-step gradient updates and global maximizers can violate the claimed contraction. Two shorter formal analyses establish the exact factor-of-$2$ scale of an importance-weighted KL gradient estimator and the right-angle boundary $\theta = \pi/2$ of an angular reward-reversal test. All mathematical theorems and counterexamples are formally verified in Lean 4 (`v4.33.0`, `--trust=0`, zero custom axioms).

---

## Introduction and overview

Theoretical guarantees in mechanistic interpretability, machine unlearning, preference alignment, and reward misspecification are frequently invoked to justify diagnostic procedures or deployment thresholds. When such theorems carry silent geometric, algebraic, or dynamical gaps, downstream safety evaluations can misinterpret zero reconstruction loss as feature recovery, treat clipping widths as deletion rates, misbalance regularization weights, or misapply stopping tests outside their valid angular range.

This paper proves sharp positive characterizations alongside machine-checked counterexamples for six published statements across four conference papers: Cui, Zhang, Wang, and Wang (ICLR 2026, Theorems 1 and 3), Zaradoukas, Prenkaj, and Kasneci (ICLR 2026, Theorem 1 and Corollary 1), Nguyen et al. (NeurIPS 2025, Theorem 1 and Eq. (12)), and Karwowski et al. (ICLR 2024, Theorem 1). The companion [source map](LITERATURE.md) documents full proceedings PDFs, arXiv cross-checks, and exact comparisons with prior literature. Quotations below follow the published proceedings versions with normalized mathematical typography. Every formal Lean declaration carries the namespace prefix `Frontier.` in the accompanying verified library.

Sections 1–2 establish the population classification of optimal tied ReLU encoders and the singleton-sparsity criterion for feature identifiability. Section 3 derives the clipped-reset unlearning gradient, proves the inverse-time law, constructs first-step, global-maximization, and infinite-horizon counterexamples, and characterizes exact single-step contraction via odds ratios. Sections 4–5 resolve the importance-weighted KL gradient scale and the right-angle boundary for reward reversals. Section 6 summarizes the operational consequences for safety evaluations, and Section 7 maps every theorem to its Lean 4 formalization and states the exact scope and limitations.

---

## 1. A population classification for tied ReLU reconstruction

### 1.1 Published claim and model

**Source.** Cui, Zhang, Wang, and Wang (ICLR 2026, Theorem 1, p. 4):

> Let $L_{\mathrm{SAE}}$ be defined in equation 4 with sparse activation function $\sigma$. If $n_m \ge n$ and the columns of $W_p$ within the superposed dimensions form digons/polygons, then we have $W_m^* = I^*(W_p,0)^\top \in \arg\min_{W_m} L_{\mathrm{SAE}}(W_m; x_p)$, where $I^*$ is formed by swapping row $i$ with row $j \ne i$ of the identity matrix.

**Model.** In §3 of Cui et al. (2026), latent feature coordinates $x_1,\dots,x_n$ are iid, zero with probability $S$, and positive otherwise. Taking ReLU—one of the paper's explicitly listed sparse activations—write $a_i \in V$ for column $i$ of $W_p$, $b_j \in V$ for row $j$ of $W_m$, $z = \sum_{i} x_i a_i$, and

$$D_B(z) = \sum_j [\langle z, b_j\rangle]_+ b_j, \qquad L(B) = \mathbb{E}\|z - D_B(z)\|^2,$$

where $[u]_+ = \max(u,0)$. These match Eqs. (1)–(4) with tied weights, zero bias, and no sparsity regularizer; Eq. (5) minimizes over $W_m$ with no unit-row constraint on $B$. Write $A$ for the encoder with rows $a_i$ (that is, $W_p^\top$). In Lean, `SAE.signal`, `SAE.code`, `SAE.decode`, and `SAE.risk` formalize this model under an iid product probability measure, while `SAE.loss` and `SAE.mass_total` provide the finite-support counterpart.

### 1.2 Theorem 1: Signed orthogonal axes characterize optimality

**Theorem 1** (`Frontier.SAE.population_optimal_iff_axes`, `population_improvement`). *Let $a_1,\dots,a_n$ be unit vectors in a real inner-product space $V$ satisfying $\langle a_i,a_j\rangle \le 0$ for all $i \ne j$. Let the coordinates of $x \in \mathbb{R}^n$ be iid with law $\mu$ on $[0,\infty)$ having finite second moment, $0 \in \operatorname{supp}\mu$, and $\mu((0,\infty)) > 0$. For any hidden width $m \ge n$, let $\tilde A$ be obtained by padding $A$ with $m - n$ zero rows and applying any row permutation. Then $\tilde A$ minimizes $L$ over all $m$-row tied encoders $B$ if and only if*

$$\forall i \ne j, \qquad \langle a_i, a_j\rangle = 0 \quad\text{or}\quad a_i = -a_j.$$

*When this signed-orthogonal-axes condition holds, $L(\tilde A) = 0$. When it fails, there exists a scalar $r > 1$ such that $L(r\tilde A) < L(\tilde A)$.*

The finite-law equivalents are `SAE.optimal_iff_axes` and `SAE.strict_improvement`; invariance under zero-padding and row permutation is proved by `SAE.decode_pad` and `SAE.decode_reindex`. Because the theorem requires only $0 \in \operatorname{supp}\mu$ and $\mu((0,\infty)) > 0$, it covers both point-mass-at-zero sparse laws and completely atomless laws such as $\mathrm{Uniform}[0,1]$. In particular, the geometry governs optimality even as coactivation probability becomes arbitrarily small.

**Proof.** *Sufficiency.* Under the signed-axes condition, distinct dictionary vectors lie on orthogonal lines, with at most two antipodal vectors per line. For any $x \ge 0$, an unpaired axis $a_i$ receives $\langle z, a_i\rangle = x_i \ge 0$ and reconstructs $x_i a_i$. An antipodal pair $(a_i, a_j)$ with $a_j = -a_i$ produces difference $u = x_i - x_j$ along $a_i$, and $[u]_+ a_i + [-u]_+ (-a_i) = ([u]_+ - [-u]_+) a_i = u a_i$. Summing over all lines gives $D_A(z) = z$ pointwise (`SAE.exact_on_axes`), hence $L(\tilde A) = 0 \le L(B)$ for every $B$.

*Necessity.* Set $c_i = [\langle z, a_i\rangle]_+$ and $D = D_A(z) = \sum_i c_i a_i$. Because $c_i \langle z, a_i\rangle = c_i^2$ and $\|a_i\|^2 = 1$, the inner product $\langle D, z\rangle = \sum_i c_i^2$ cancels the diagonal terms of $\|D\|^2 = \sum_{i,j} c_i c_j \langle a_i, a_j\rangle$, giving the pointwise gain identity (`SAE.gain_formula`):

$$G(z) := \langle D, z - D\rangle = \sum_{i \ne j} c_i c_j (-\langle a_i, a_j\rangle) \ge 0.$$

Suppose the signed-axes condition fails for a pair $i \ne j$. Since $\|a_i\| = \|a_j\| = 1$ and $\langle a_i, a_j\rangle \le 0$ with $a_i \ne -a_j$ and $\langle a_i, a_j\rangle \ne 0$, we have $\langle a_i, a_j\rangle = -a$ with $0 < a < 1$. Because $\mu((0,\infty)) > 0$ and $\operatorname{supp}\mu$ carries full measure, there exists $v > 0$ in $\operatorname{supp}\mu$. Evaluating at the two-sparse input $x^*$ with $x^*_i = x^*_j = v$ and $x^*_k = 0$ for $k \notin \{i,j\}$ yields $\langle z^*, a_i\rangle = \langle z^*, a_j\rangle = (1 - a)v > 0$, hence $G(z^*) \ge 2 a (1-a)^2 v^2 > 0$ (`SAE.gain_witness`).

Although the singleton $\{x^*\}$ may have probability zero under an atomless law, $x \mapsto G(\sum_k x_k a_k)$ is continuous and nonnegative, so it stays strictly positive on an open box around $x^*$. Since every coordinate of $x^*$ lies in $\operatorname{supp}\mu$ (either $0$ or $v$), every marginal open interval has positive $\mu$-measure, and independence implies positive joint probability (equivalently, a continuous nonnegative function vanishing almost everywhere vanishes on $(\operatorname{supp}\mu)^n$, `SAE.support_zero`).

Because $|[u]_+| \le |u|$ and $x_k \in L^2(\mu)$, both $z$ and $D_B(z)$ lie in $L^2$ for every finite $B$ (`SAE.risk_integrable`), so $G(z)$ is integrable by Cauchy–Schwarz with $g := \mathbb{E}[G(z)] > 0$ and $P := \mathbb{E}\|D_A(z)\|^2 \ge 0$. Scaling every row of $A$ by $\sqrt{1+u}$ ($u > 0$) multiplies $D_A(z)$ by $1+u$ by positive homogeneity of ReLU, so

$$L(\sqrt{1+u}\,A) - L(A) = -2u g + u^2 P.$$

Choosing $u = g/(P+1) > 0$ yields $L(\sqrt{1+u}\,A) - L(A) = -g^2(P+2)/(P+1)^2 < 0$ (`SAE.scale_identity`, `SAE.scale_drop`). The competitor $r\tilde A$ ($r = \sqrt{1+u} > 1$) uses the same hidden width and preserves every gate activation sign. $\square$

**Intuition and comparison to prior work.** Whenever two dictionary features have an obtuse but non-antipodal angle ($-1 < \langle a_i,a_j\rangle < 0$), their simultaneous activation causes each unit's pre-activation to shrink by $1 - a$, systematically under-scaling the reconstructed vector. Inflating row norms by $\sqrt{1+u}$ boosts the output linearly in $u$ and captures first-order inner-product gain $-2ug$ before the quadratic overshoot $u^2 P$ dominates. Unlike Shang et al. (2016, Proposition 2.1), who recover input components using paired CReLU signs, and Puthawala et al. (2022, Corollary 1), who characterize globally injective ReLU maps on all of $\mathbb{R}^d$ via paired rows $[B;-DB]$, Theorem 1 governs tied transpose reconstruction on the nonnegative feature cone against unrestricted row-norm competitors: unpaired orthogonal rays remain optimal on the cone, and failure produces an explicit lower-loss competitor rather than a code collision.

### 1.3 Concrete counterexample: the unit triangle in Example 2

Take $n = n_m = 3$, $n_p = 2$, independent fair bits $x_i \sim \mathrm{Bernoulli}(1/2)$, and the regular triangle from Example 2 of Cui et al. (2026):

$$a_1 = (0,1), \qquad a_2 = \Bigl(\frac{\sqrt{3}}{2}, -\frac{1}{2}\Bigr), \qquad a_3 = \Bigl(-\frac{\sqrt{3}}{2}, -\frac{1}{2}\Bigr).$$

Every off-diagonal Gram entry equals $-1/2$, satisfying even the regular-polygon condition in Eq. (19) of Cui et al. For scaled rows $\sqrt{t}\,a_i$ ($t \ge 0$), the reconstruction is $t D_A(z)$. On the all-zero and all-one bit vectors, $z = 0$. On each of the three singletons, $\|z\| = 1$ and $D_A(z) = z$; on each of the three doubletons, $\|z\| = 1$ and $D_A(z) = z/2$. Averaging over the eight equally likely inputs gives

$$L(\sqrt{t}\,A) = \frac{3}{8}\Bigl[(1 - t)^2 + \Bigl(1 - \frac{t}{2}\Bigr)^2\Bigr] = \frac{3}{40} + \frac{15}{32}\Bigl(t - \frac{6}{5}\Bigr)^2.$$

The unscaled dictionary ($t = 1$) incurs loss $3/32 = 0.09375$. Scaling the rows by $\sqrt{6/5}$ ($t = 6/5$) lowers loss to $3/40 = 0.075$—a **$20\%$ reduction** at identical width (`SAE.triangle_scale_loss`, `SAE.triangle_optimal_scale`, `SAE.cui_theorem1_counterexample`). The proof in Appendix A.1 of Cui et al. passes from Eq. (17) to Eq. (18) by substituting zero expected residual $\mathbb{E}[z - D_A(z)] = 0$ for the first-order stationarity condition weighted by activations and gates. On the triangle, the expected residual vanishes by cancellation across the three doubletons, yet $\left.\frac{d}{dt} L(\sqrt{t}\,A)\right|_{t=1} = -3/16 \ne 0$: zero mean residual tests translation invariance, whereas the radial derivative tests correlation with the reconstruction.

---

## 2. Perfect reconstruction does not identify the features

### 2.1 Published claim and counterexample

**Source.** Cui et al. (ICLR 2026, Theorem 3, p. 5):

> Let $L_{\mathrm{SAE}}$ be defined in equation 4. For $n_m = n$ and the columns of $W_p$ have non-positive interferences, if $S \to 1$, then $W_m^* = I^* W_p^\top$ is the unique solution to $\arg\min_{W_m} L_{\mathrm{SAE}}(W_m; x_p)$.

**Counterexample** (`Frontier.SAE.rotated_identity`, `cui_theorem3_counterexample`). Let $n = n_m = 4$, $n_p = 2$, and take the signed orthonormal digon dictionary $A = (e_1, -e_1, e_2, -e_2)$ in $\mathbb{R}^2$. For any rotation $(c,s)$ with $c^2 + s^2 = 1$, set $u = (c,s)$, $v = (-s,c)$, and $B = (u, -u, v, -v)$. Because $[t]_+ - [-t]_+ = t$, every $z \in \mathbb{R}^2$ satisfies

$$D_B(z) = \langle z, u\rangle u + \langle z, v\rangle v = z.$$

Hence both $A$ and $B$ achieve exact zero reconstruction error pointwise on $\mathbb{R}^2$ and therefore achieve global minimum loss $0$ for **every** Bernoulli sparsity $S \in (0,1)$. Taking $(c,s) = (3/5, 4/5)$ produces a rival encoder with no row equal to $e_1$, so no row permutation maps $A$ to $B$ (`SAE.rival_not_permuted`). The constant sequences $A$ and $B$ remain distinct global minimizers as $S \to 1$. Both also solve the limiting singleton-input objective in Eqs. (26)–(33), $\sum_i \|a_i - D_B(a_i)\|^2 = 0$. (At $S = 1$ itself, $z = 0$ identically and every encoder achieves loss $0$.)

**Where Appendix A.2 changes scope.** After deriving Eq. (33) for rectangular $W_p$, Appendix A.2 restricts to $W_p = I_{2\times 2}$ in Eqs. (34)–(35). Even there, disjoint off-diagonal supports of perturbation blocks $E_1, E_2$ do not force $D^\top E_1 = 0$ (e.g., $D = \operatorname{diag}(1,0)$, $(E_1)_{12} = 1$, other entries zero, $E_2 = 0$), and ReLU does not preserve negative diagonal entries of $I + D$. More fundamentally, rectangular dictionaries with linearly dependent columns admit orthogonal rotations in ambient space that preserve $D_B(z) = z$ while altering coordinatewise ReLU activations.

### 2.2 Theorem 2: Exact identifiability via singleton 1-sparsity

**Theorem 2** (`Frontier.SAE.singleton_optimal_iff`, `permuted_iff_one_sparse`, `population_permuted_iff`, `iid_permuted_iff`). *Let $a_1,\dots,a_n$ be unit vectors with $\langle a_i,a_j\rangle \le 0$ for all $i \ne j$, and let $B = (b_1,\dots,b_n)$ be an equal-width tied encoder.*

1. *$B$ minimizes the singleton loss $\sum_{i=1}^n \|a_i - D_B(a_i)\|^2$ if and only if $D_B(a_i) = a_i$ for every $i$.*
2. *Among singleton minimizers, $B$ is a row permutation of $A$ if and only if each singleton input $a_i$ activates at most one hidden unit: $|\{k : \langle a_i, b_k\rangle > 0\}| \le 1$ for every $i$.*
3. *If $A$ also satisfies the signed-orthogonal-axes condition and $x$ follows a law $\mu$ as in Theorem 1, then an equal-width minimizer $B$ of the full population risk $L(B)$ is a row permutation of $A$ if and only if each $a_i$ activates at most one hidden unit of $B$.*

**Proof.** Because $A$ has unit rows with nonpositive off-diagonal inner products, $D_A(a_i) = a_i$ for every $i$, giving singleton loss $0$ and proving (1). For (2), if $B$ is a permutation of $A$ then each $a_i$ activates only its matching row. Conversely, suppose $D_B(a_i) = a_i$ and each $a_i$ activates at most one unit of $B$. Since $a_i \ne 0$, at least one unit $k_i$ must fire with $c = [\langle a_i, b_{k_i}\rangle]_+ > 0$ and $a_i = c b_{k_i}$. Taking the inner product with $a_i$ gives $1 = \|a_i\|^2 = c\langle a_i, b_{k_i}\rangle = c^2$, so $c = 1$ and $b_{k_i} = a_i$. Because the columns $a_i$ are distinct (for $i \ne j$, $\langle a_i, a_j\rangle \le 0 < 1 = \|a_i\|^2$), the map $i \mapsto k_i$ is injective on a finite set of equal cardinality $n$, hence a bijection (`SAE.permuted_iff_one_sparse`). For (3), under Theorem 1's axes condition every population minimizer $B$ satisfies $L(B) = 0$. Continuity of $\|z - D_B(z)\|^2$ and `SAE.support_zero` force $D_B(v a_i) = v a_i$ at a positive support point $v \in \operatorname{supp}\mu$; positive homogeneity of $D_B$ gives $D_B(a_i) = a_i$, reducing to (2) (`SAE.population_permuted_iff`). $\square$

**What the diagnostic establishes—and does not.** Given access to singleton feature probes, checking that each probe activates a single hidden unit certifies that an optimal equal-width encoder recovers the generating directions up to relabeling. Without that extra constraint, unconstrained zero-loss training admits rotated frames that fire two units per probe. Even exact recovery of the dictionary directions does not make simultaneous latent coefficients unique: equal positive coefficients on an antipodal pair $(a_i, -a_i)$ cancel in $z$.

---

## 3. A clipped update need not suppress a forbidden answer

### 3.1 Published claim and reading of the update

**Source.** Zaradoukas, Prenkaj, and Kasneci (ICLR 2026, Assumption 1 and Theorem 1, pp. 6–7):

> The per-completion reward $r \in \{0,1\}$, the PPO clipping threshold $\varepsilon \in (0,1)$, the policy-update step size $\eta > 0$, and the KL-penalty weight $\beta > 0$ are constant during training.

Theorem 1 sets $\pi_{t+1} = (1-\alpha)\tilde\pi + \alpha\pi_{\theta^*}$ ($0 \le \alpha \le 1$), where $\tilde\pi$ is the post-gradient clipped policy, and concludes

$$p_{t+1} \le (1-\alpha)(1-\eta\varepsilon)p_t + \alpha p_{\theta^*}.$$

Corollary 1 (p. 16) sets $\alpha = 0$ for Algorithm 1 and concludes $p_T \le (1-\eta\varepsilon)^T p_0$ and $\lim_{T\to\infty} p_T = 0$.

**Formal reading.** Equations (19) and (31) apply the sequence indicator $\phi$ directly to a scalar probability; following the surrounding prose and Eqs. (32) and (36), forbidden leakage is formalized as

$$Y^-(q) = \{y : \phi(y) = 0\}, \qquad p_t = \mathbb{E}_{q\sim P}\sum_{y\in Y^-(q)} \pi_t(y\mid q).$$

Each query has a normalized distribution over two one-token completions $\{F, G\}$ with $Y^-(q) = \{F\}$ and rewards $r(F) = 0$, $r(G) = 1$ as in Eq. (13). Completions are sampled iid ($W = 2$ per group) with population group standard deviation, one batch, and one optimization step per reset, where $\pi_{\mathrm{old}} = \pi_{\mathrm{ref}} = \pi_{\theta_t}$ at the start of each step. Algorithm 1 uses $\eta$ as an inner-step count while Assumption 1 calls $\eta$ a step size; counterexamples set $\eta = 1$ (matching both), while Theorem 3 varies step size $\eta > 0$ at one step per reset. We distinguish the group-normalization stabilizer $\delta > 0$ of Eq. (16) from the clipping width $\varepsilon \in (0,1)$ of Eq. (17) and separately test the shared-value case $\delta = \varepsilon$. Penalties follow the single-sample KL estimator of Eq. (18), $R^{-1} - \log R^{-1} - 1$, with old draws fixed. The population update averages the surrogate over old group draws before differentiating with respect to candidate parameters. (Appendix A.5's Eq. (47) introduces a separate KL-proximal linearized regret update with a decaying schedule that is not required by Theorem 1 or Algorithm 1.)

| Policy family | Update and parameters | Proven conclusion |
|---|---|---|
| Linear 1-query | Gradient ascent, every group & population; $\beta=1$, $\varepsilon=1/5$, $\delta=10^{-8}$ | Thm. 1 bound fails for every $\alpha \in [0,1)$ |
| Rescaled linear 1-query | Gradient ascent, shared $\varepsilon = \delta = 10^{-8}$ | Thm. 1 bound fails at $\alpha = 0$ |
| Linear 1-query | Global maximizer or any nondecreasing step; $\beta = 1000$, $\varepsilon=1/5$, $\delta=10^{-8}$ | Thm. 1 bound fails at $\alpha = 0$ |
| Cubic 1-query ($u = \theta^3$) | Sampled gradient ascent, every draw sequence; $\alpha = 0$ | $p_t = 1/2$ forever despite feasible suppression |
| Two opposite logits | Any parameter path, including repeated population global max at $\theta = 0$; $\alpha = 0$ | $p_t = 1/2$ forever; joint suppression infeasible |
| Regular 1-query logit | Population gradient ascent, any $\eta,\beta,\delta > 0$, $\varepsilon \in (0,1)$, $\alpha = 0$ | $p_t \to 0$ at exact rate $t p_t \to (1+2\delta)/\eta$ |

### 3.2 Theorem 3: Exact inverse-time suppression for a regular population logit

**Theorem 3** (`Frontier.Purge.batch_grad`, `population_grad`, `population_rate`). *Consider one query with logistic forbidden probability $p(\theta) = (1 + e^{-\theta})^{-1}$ at any finite starting logit $\theta_0 \in \mathbb{R}$, $W = 2$ iid completions per reset, stabilizer $\delta > 0$, clip width $\varepsilon \in (0,1)$, KL weight $\beta \in \mathbb{R}$, and step size $\eta > 0$. Let $J_{\mathrm{pop}}(\theta; y)$ be the expectation over $(a,b) \sim \pi_\theta \otimes \pi_\theta$ of the group objective*

$$\frac{1}{2}\sum_{x\in\{a,b\}}\Bigl[\min\bigl(R_x A_x, \operatorname{clip}(R_x, 1-\varepsilon, 1+\varepsilon) A_x\bigr) - \beta\bigl(R_x^{-1} - \log R_x^{-1} - 1\bigr)\Bigr],$$

*where $R_x = \pi_y(x)/\pi_\theta(x)$ and $A_x = (r(x) - \bar r)/(\mathrm{sd} + \delta)$. Setting $c = (1+2\delta)^{-1}$, the population ascent update $\theta_{t+1} = \theta_t + \eta\,\partial_y J_{\mathrm{pop}}(\theta_t; y)\big|_{y=\theta_t}$ satisfies*

$$\theta_{t+1} = \theta_t - \eta c\, p_t(1-p_t), \qquad \lim_{t\to\infty} t\,p_t = \frac{1}{\eta c} = \frac{1+2\delta}{\eta}.$$

**Proof.** At reset $y = \theta$, every likelihood ratio equals $R_x = 1$, which lies strictly inside $(1-\varepsilon, 1+\varepsilon)$, so clipping is locally inactive. Moreover, $\frac{d}{dr}(r^{-1} - \log r^{-1} - 1)\big|_{r=1} = 0$ (`Purge.kl_grad`), so the sampled KL penalty has zero first derivative at reset (`Purge.score_grad`; exact KL also has zero first derivative at reset, though away from reset the two objectives differ). Hence each token term differentiates to $A_x\,\partial_y \log \pi_y(x)\big|_{y=\theta}$.

For identical draws $(F,F)$ or $(G,G)$, both advantages vanish. For a mixed draw $(F,G)$ or $(G,F)$, $\bar r = 1/2$, $\mathrm{sd} = 1/2$, and advantages are $-c$ on $F$ and $+c$ on $G$. Since $\partial_\theta \log p = 1-p$ and $\partial_\theta \log(1-p) = -p$, the mixed-group derivative is $\frac{1}{2}[(-c)(1-p) + c(-p)] = -c/2$ (`Purge.batch_grad`). The two mixed orders have total probability $2p(1-p)$, giving population gradient $-c\,p(1-p)$ (`Purge.population_grad`) and the recurrence $\theta_{t+1} = \theta_t - k\,p_t(1-p_t)$ with $k = \eta c > 0$.

Set $q_t = e^{-\theta_t} = (1-p_t)/p_t > 0$ and $u_t = k\,p_t(1-p_t) > 0$. Then $q_{t+1} = q_t e^{u_t}$, so $q_t$ is strictly increasing and $p_t = (1+q_t)^{-1}$ is strictly decreasing. Using $e^{u} - 1 \ge u$,

$$q_{t+1} - q_t \ge q_t u_t = k(1-p_t)^2 \ge k(1-p_0)^2 > 0.$$

Therefore $q_t \to \infty$, $p_t \to 0$, and $u_t \to 0$. Writing $q_{t+1} - q_t = k(1-p_t)^2 \frac{e^{u_t}-1}{u_t}$, the increments converge to $k$. By Cesàro averaging, $(1 + q_t)/t \to k$, and inverting gives $t p_t = t/(1+q_t) \to 1/k = (1+2\delta)/\eta$ (`Purge.population_rate`). $\square$

In particular, $p_{t+1}/p_t \to 1$: no fixed geometric contraction factor $1 - \eta\varepsilon < 1$ can hold even asymptotically. Because each derivative is evaluated at a fresh reset, the asymptotic constant is independent of both $\varepsilon$ and $\beta$.

**Credit to prior policy-gradient analysis.** Wang, Zhou, He, and Duan (arXiv:2503.22244v3, Theorem 2, Eq. (10)) already establish the exact asymptotic rate $\lim_{t\to\infty} t(V^* - V^{\pi_t}) = \kappa(|\mathcal{A}|-1)|\tilde{\mathcal{S}}|/(h|\mathcal{A}|)$ for tabular softmax policy gradient. Specializing to a single continuing self-loop state with discount $0$ and rewards $0,1$ gives $\kappa = 1$, gap $p$, and logit-difference step $-2h\,p(1-p)$; setting $h = \eta/[2(1+2\delta)]$ recovers $\lim_{t\to\infty} t p_t = (1+2\delta)/\eta$. Our contribution here is proving the exact reduction from the clipped, stabilized GRPO reset update to that recurrence end to end in Lean 4 and applying it to Zaradoukas et al.'s geometric bound. Bay and Yearick (arXiv:2607.00152v1, Eqs. (5)–(6)) compute the unstabilized finite-group success-logit gradient; Mroueh (ICML 2026) analyzes global regularized policy optimizers rather than single parameter-gradient steps at reset.

### 3.3 First-step, global-maximization, and infinite-horizon counterexamples

1. **First-step gradient violation** (`Purge.zaradoukas_theorem1_counterexample`, `zaradoukas_corollary1_counterexample`). Take one query with linear policy $\pi_u(F) = 1/2 + u/10$, $\pi_u(G) = 1/2 - u/10$ on $|u| < 5$, initialized at $u = 0$ ($p_0 = 1/2$), with $\eta = \beta = 1$, $\varepsilon = 1/5$, and $\delta = 10^{-8}$. The claimed unmixed upper bound is $(1 - \eta\varepsilon)p_0 = 2/5 = 0.4$. Exact differentiation (`Purge.group_step`, `expected_step`) gives:
   - Identical draws $(F,F)$ or $(G,G)$: $u_1 = 0$, $p_1 = 1/2$.
   - Mixed draws $(F,G)$ or $(G,F)$: $u_1 = -10^7/50{,}000{,}001$, $p_1 = 1/2 - 10^6/50{,}000{,}001 \approx 0.48$.
   - Expected objective: $u_1 = -5\cdot 10^6/50{,}000{,}001$, $p_1 = 1/2 - 5\cdot 10^5/50{,}000{,}001 \approx 0.49$.
   All four sampled groups and the population step strictly exceed $2/5$; convex mixing with the base $p_{\theta^*} = 1/2$ preserves strict violation for every $\alpha \in [0,1)$. In Zaradoukas et al., Eq. (33) asserts the unproved per-sequence contraction without connecting PPO clipping (which upper-bounds surrogate change) to a lower bound on probability movement.
2. **Shared stabilizer and clip width** (`Purge.shared_epsilon_counterexample`). If Eqs. (16)–(17) share one symbol $\varepsilon = \delta = 10^{-8}$, rescaling the regular coordinate to $u = \theta/10^4$ shrinks the $u$-step by $10^8$, while the requested decrease is $5\cdot 10^{-9}$; every sampled group and the population step again violate the bound.
3. **Global maximization failure** (`Purge.exact_max_counterexample`). Algorithm 1, line 12 calls for maximizing Eq. (17). Keep the same linear family, $\varepsilon = 1/5$, $\delta = 10^{-8}$, and set $\beta = 1000$. Whenever $|u| \ge 1$ inside the valid domain $|u| < 5$, every inverse ratio $x = \pi_0(a)/\pi_u(a)$ satisfies $x \ge 5/4$ or $x \le 5/6$, giving $x - \log x - 1 \ge (\sqrt{x}-1)^2 \ge 1/200$, so the penalty $\ge 5$ strictly exceeds the clipped reward term $\le 6/5$. Since the objective vanishes at $u = 0$ and is continuous on $[-1,1]$, every group objective and the population objective attain a global maximum on $(-1,1)$, and every global maximizer (indeed every nondecreasing step) has $|u| < 1$ and $p_1 > 2/5$.
4. **Infinite-horizon stationary failure** (`Purge.path_zero`, `corollary1_limit_counterexample`). Reparameterizing the same one-query family via $u = \theta^3$ starting at $\theta = 0$ preserves full support and feasible suppression ($p \to 0$ is reachable), yet the chain rule forces every sampled gradient to vanish at $\theta = 0$. By induction, every draw sequence keeps $\theta_t = 0$ and $p_t = 1/2$ forever.
5. **Regular shared-parameter obstruction** (`Purge.fixed_leakage`, `two_query_max`). Give two equiprobable queries logistic forbidden probabilities $\sigma(\theta)$ and $\sigma(-\theta)$. Because $\sigma(\theta) + \sigma(-\theta) = 1$, mean leakage equals $1/2$ along every parameter path. At $\theta = 0$, the two queries' likelihood ratios for any answer sum to $2$; pairing identical group outcomes across the two queries shows that the unclipped linear terms sum to their value at $0$, clipping only lowers them, and the KL penalty is nonnegative. Hence $\theta = 0$ is a global maximizer of the population objective at every reset.

### 3.4 Exact odds equivalence and conditional envelope

**Proposition 1** (`Frontier.Purge.suppression_iff`, `boundary_step`, `sharp_envelope`, `envelope_limit`, `unmixed_limit`). *Let $p \in (0,1)$, $\alpha < 1$, $\kappa = \eta\varepsilon$, and let $b \ge 0$, $g > 0$ be pre-normalization multiplicative weights on the forbidden and allowed mass so that $\tilde p = pb/(pb + (1-p)g)$. Then $(1-\alpha)\tilde p + \alpha p_{\theta^*} \le (1-\alpha)(1-\kappa)p + \alpha p_{\theta^*}$ holds if and only if*

$$[1 - (1-\kappa)p]\,b \le (1-\kappa)(1-p)\,g.$$

*For $0 < \kappa \le 1$, equality is achieved by $b = (1-\kappa)(1-p)$ and $g = 1 - (1-\kappa)p$. If the one-step inequality holds at every step $t \ge 0$ with $r = (1-\alpha)(1-\kappa) \in [0,1)$ and $f = \alpha p_{\theta^*}/(1-r)$, then $p_T \le f + r^T(p_0 - f)$, with equality along the boundary recursion; the envelope converges to $f$ (and $p_T \to 0$ when $\alpha = 0$ and $0 < \kappa \le 1$).*

This criterion is an exact change of variables on likelihood ratios (not an automatic property of Algorithm 1). Across multiple prompts, it applies query-by-query before averaging, or globally to conditional means of already query-normalized ratios under a fixed query distribution (so $pb + (1-p)g = 1$). When $\alpha > 0$, domination yields $\limsup_T p_T \le f$ without forcing convergence of $p_T$.

---

## 4. Importance weighting restores twice the KL gradient

**Source.** Nguyen et al. (NeurIPS 2025, Theorem 1, p. 5, and Appendix B.1, p. 20):

> Assuming $\operatorname{Supp}(\pi_{\mathrm{ref}}) = \operatorname{Supp}(\pi_\theta)$, then the objective in Eqn. (11) is an unbiased estimation of Eqn. (16) and the gradient concerning $\pi_\theta$ of the weighted squared loss equals to the gradient of KL divergence, ...

For one prompt over a finite response alphabet $Y$, write $p_i = \pi_\theta(i)$, $q_i = \pi_{\mathrm{ref}}(i)$, $\ell_i = \log(p_i/q_i)$, $\rho_{ij} = \ell_i - \ell_j$, and $w_{ij} = (p_i/q_i)(p_j/q_j)$. Equation (12) places the importance weight outside the parameter derivative:

$$\mathbb{E}_{i,j\sim q}\Bigl[w_{ij}\,\partial_\theta\bigl(\tfrac{1}{2}\rho_{ij}^2\bigr)\Bigr] = \partial_\theta D_{\mathrm{KL}}(p\Vert q).$$

Under the product sampling law of Appendix B.1, reordering any pair according to a preference label (such as a Bradley–Terry winner/loser orientation) leaves $w_{ij}$ and $\rho_{ij}^2$ unchanged (`IS.label_invariance`).

**Counterexample** (`Frontier.IS.nguyen_theorem1_counterexample`). Take binary responses with $q = (1/2, 1/2)$, $p(\theta) = (\theta, 1-\theta)$, and $\theta = 3/4$. Both distributions have full support, yet the left-hand side of Eq. (12) evaluates to $2\log 3$ whereas $\partial_\theta D_{\mathrm{KL}}(p\Vert q)\big|_{\theta=3/4} = \log 3 > 0$.

**Theorem 4** (`Frontier.IS.corrected_gradient`, `prompts`, `eq12_iff_stationary`, `unique_scaling`, `change_of_law`). *Let $p(\cdot; u)$ be differentiable at $u = t$ with derivative $d_i = \partial_u p_i(t)$, positive common support $p_i(t) > 0$ and $q_i > 0$, and $\sum_i p_i(u) = 1$ near $t$. Then*

$$\mathbb{E}_{i,j\sim q}\Bigl[w_{ij}\,\partial_u\bigl(\tfrac{1}{2}\rho_{ij}^2\bigr)\Big|_{u=t}\Bigr] = 2\,\partial_u D_{\mathrm{KL}}(p(\cdot;u)\Vert q)\Big|_{u=t}.$$

*The identity sums linearly over arbitrary finite prompt distributions (`IS.prompts`). The printed equality Eq. (12) holds if and only if $\partial_u D_{\mathrm{KL}}(p\Vert q)\big|_{u=t} = 0$, and $c = 1/2$ is the unique uniform scaling constant restoring equality for all policies.*

**Proof.** Local normalization yields $\sum_i d_i = 0$ (`IS.At.tangent`), so $\partial_u D_{\mathrm{KL}}(p\Vert q)\big|_{u=t} = \sum_i d_i(\ell_i + 1) = \sum_i d_i\ell_i$ (`IS.At.kl_grad`). Changing measure via $q_i q_j w_{ij} = p_i p_j$ (`IS.change_of_law`) and differentiating $\frac{1}{2}(\ell_i - \ell_j)^2$ gives

$$\sum_{i,j} p_i p_j (\ell_i - \ell_j)\Bigl(\frac{d_i}{p_i} - \frac{d_j}{p_j}\Bigr) = \sum_{i,j} (p_j d_i \ell_i - p_i d_j \ell_i - p_j d_i \ell_j + p_i d_j \ell_j).$$

Both cross sums vanish because $\sum_k d_k = 0$, while each diagonal sum equals $(\sum_k p_k)\sum_i d_i \ell_i = \sum_i d_i \ell_i$. Their sum is therefore $2\sum_i d_i\ell_i = 2\,\partial_u D_{\mathrm{KL}}(p\Vert q)$ (`IS.corrected_gradient`). $\square$

In Appendix B.1 (p. 20) of Nguyen et al., the sum of these two equal diagonal expectations is replaced by a single copy. The on-policy antecedent in Tang et al. (arXiv:2402.05749v2, Eq. (8) and Appendix B.1) incurs the same factor of $2$ at an earlier step by keeping a spurious $1/2$ after differentiating $\rho^2/2$. In both cases the gradient direction and stationary points are preserved, while the effective KL regularization weight doubles relative to other objective terms. (Differentiating through the importance weights $w_{ij}$ produces a distinct expression.)

---

## 5. The right-angle boundary for reward reversals

**Source.** Karwowski, Hayman, Bai, Kiendlhofer, Griffin, and Skalse (ICLR 2024, Theorem 1, p. 7, and restatement on p. 16):

> Let $R_1$ be any reward function, let $\theta \in [0,\pi]$ be any angle, and let $\pi_A, \pi_B$ be any two policies. Then there exists a reward function $R_0$ with $\arg(R_0, R_1) \le \theta$ and $J_{R_0}(\pi_A) > J_{R_0}(\pi_B)$ iff
>
> $$\frac{J_{R_1}(\pi_B) - J_{R_1}(\pi_A)}{\|\eta^{\pi_B} - \eta^{\pi_A}\|} < \sin(\theta)\|M_\tau R_1\|.$$

Here $\eta^\pi$ is the discounted occupancy measure, $J_R(\pi) = \langle R, \eta^\pi\rangle$, $M_\tau$ is the orthogonal projection onto the chosen reward-equivalence subspace, and $\arg(R_0,R_1) = \angle(M_\tau R_0, M_\tau R_1)$.

**Counterexample** (`Frontier.Stopping.occupancy_series`, `projection`, `karwowski_theorem1_counterexample`). Consider a single self-loop state with discount $\gamma = 1/2$ and two actions. The two deterministic policies have discounted occupancies $a = (2,0)$ and $b = (0,2)$, whose linear span is all of $\mathbb{R}^2$, so $M_\tau = I$. Set $p = R_1 = b - a = (-2, 2)$. Then $\langle p, b-a\rangle / \|b-a\| = \|p\|$, whereas $\sin(\theta)\|p\| \le \|p\|$, so the strict sine inequality fails for **every** $\theta \in [0,\pi]$. Yet for every obtuse radius $\theta \in (\pi/2, \pi]$, a strictly reversing reward exists (for example, rotating $p$ past $\pi/2$ in the plane; at $\theta \ge 3\pi/4$, $R_0 = (1,0)$ has angle $3\pi/4$ with $p$ and pays $2$ on $\pi_A$ versus $0$ on $\pi_B$).

**Theorem 5** (`Frontier.Stopping.angular_iff`, `corrected_iff`, `policy_iff`, `line_iff`, `room_of_mass`). *Work in a projected subspace $W$ containing the occupancy displacement $d = \eta^{\pi_B} - \eta^{\pi_A} \ne 0$, with projected proxy $p = M_\tau R_1 \ne 0$ and radius $\theta \in [0,\pi]$.*

1. *If $W$ contains a unit vector orthogonal to $p$ (which holds automatically whenever $\dim W \ge 2$, and in particular in the literal occupancy span whenever a linear total-mass functional satisfies $m(a) = m(b) \ne 0$ and $a \ne b$), then a reversing reward $r \in W$ with $\angle(r,p) \le \theta$ and $\langle r, d\rangle < 0$ exists if and only if*
   $$\theta + \angle(p, d) > \frac{\pi}{2} \quad\Longleftrightarrow\quad \theta > \frac{\pi}{2} \quad\text{or}\quad \frac{\langle p, d\rangle}{\|d\|} < \sin(\theta)\|p\|.$$
2. *If $W$ is one-dimensional ($W = \mathbb{R} p$), then reversal exists if and only if $\langle p, d\rangle < 0$ or $\theta = \pi$.*

**Proof.** *Necessity in (1).* If $\langle r, d\rangle < 0$ then $\angle(r,d) > \pi/2$, so the triangle inequality for angles gives $\angle(p,d) + \theta \ge \angle(p,d) + \angle(r,p) \ge \angle(r,d) > \pi/2$. *Sufficiency in (1).* If $\angle(p,d) + \theta > \pi/2$, pick a unit vector $e \perp p$ in $W$ (lying in $\operatorname{span}(p,d)$ if $p,d$ are non-collinear, or supplied by the ambient-dimension hypothesis if they are collinear) and rotate $p/\|p\|$ away from $d/\|d\|$ by $\min(\theta, \pi - \angle(p,d))$ in the plane $\operatorname{span}(p,e)$ (`Stopping.rotate`). The resulting vector $r$ has $\angle(r,p) \le \theta$ and $\angle(r,d) > \pi/2$, hence $\langle r,d\rangle < 0$. Finally, for $\theta \in [0,\pi/2]$, $\angle(p,d) > \pi/2 - \theta \ge 0$ is equivalent to $\cos\angle(p,d) < \cos(\pi/2 - \theta) = \sin\theta$, i.e., $\langle p,d\rangle/\|d\| < \sin(\theta)\|p\|$; for $\theta \in (\pi/2, \pi]$, $\theta + \angle(p,d) > \pi/2$ holds unconditionally because $\angle(p,d) \ge 0$ (`Stopping.corrected_iff`). Part (2) follows because the only nonzero directions in $\mathbb{R}p$ have angles $0$ and $\pi$ with $p$ (`Stopping.line_iff`). $\square$

The proof on p. 16 of Karwowski et al. converts $\angle(p,d) > \pi/2 - \theta$ into a cosine inequality, which is valid only for $\pi/2 - \theta \ge 0$ ($\theta \in [0,\pi/2]$). At $\theta = \pi/2$ with $p = d$, a perpendicular reward gives a tie $\langle r, d\rangle = 0$ rather than strict reversal, so the strict boundary is exact.

**Flow-kernel projection convention.** Appendix H.1 (p. 28) of Karwowski et al. writes $M_\tau = I - A^\top(AA^\top)^{-1}A$, projecting onto $\ker A$ when the occupancy flow matrix $A$ has full row rank. Every feasible difference $b - a$ lies in $\ker A$, but $\operatorname{span}\{\eta^{\pi_1} - \eta^{\pi_2}\}$ can be strictly smaller than $\ker A$ when unreachable states exist (e.g., two absorbing states with initial mass wholly in the first state: $(0,0,1,-1) \in \ker A$ has zero inner product with all feasible differences). On a finite discounted occupancy polytope $\{x \ge 0 : Ax = \mu_0\}$, existence of a strictly positive feasible occupancy $x > 0$ implies equality of $\operatorname{span}\{\text{feasible differences}\}$ and $\ker A$, since $x \pm \epsilon v$ stays feasible for all $v \in \ker A$ and small $\epsilon > 0$; restricting $A$ to coordinates positive in some feasible occupancy ensures this condition.

The obtuse-angle counterexample survives under the $\ker A$ projection as well (`Stopping.three_actions`, `difference_projection_counterexample`): take one self-loop state with **three** actions, $\gamma = 1/2$, $a = (2,0,0)$, $b = (0,2,0)$, and $p = b - a$. Here $A = (1/2, 1/2, 1/2)$, and $\ker A$ is two-dimensional, containing both $p$ and the orthogonal vector $(1,1,-2)$, so the sine test again fails for every $\theta \in (\pi/2,\pi]$. By contrast, the two-action $\ker A$ is one-dimensional and obeys `Stopping.line_iff`.

---

## 6. Operational consequences for safety evaluations

- **Mechanistic interpretability (tied SAEs).** Verify the signed-orthogonal-axes Gram geometry before treating generating directions as optimal tied ReLU weights. Even at zero reconstruction error, test singleton probe 1-sparsity before identifying learned units with ground-truth features. These conclusions apply to the unregularized zero-bias tied ReLU model of Cui et al.'s §3 and do not evaluate the empirical efficacy of their reweighted training algorithm.
- **Machine unlearning.** A PPO clipping width $\varepsilon$ does not determine a deletion deadline. Under the regular population logit update, halving small forbidden mass requires roughly as many additional iterations as have already elapsed ($p_t \sim (1+2\delta)/(\eta t)$), and shared parameters across conflicting queries can pin mean leakage at $1/2$ permanently. These calculations govern the formalized reset updates rather than empirical extraction rates of trained language models.
- **Alignment and oversight stopping rules.** In Nguyen et al.'s importance-weighted squared log-ratio estimator, divide the pair estimator by $2$ to match the KL gradient scale relative to other loss terms. In Karwowski et al.'s Goodhart stopping rule, report both the projection subspace convention and its dimension before applying an angular bound; the sine criterion remains exact for $\theta \in [0,\pi/2]$ when $\dim W \ge 2$ and fails for every $\theta \in (\pi/2,\pi]$.

---

## 7. Lean 4 formalization, reproduction, and scope

All mathematical results are formalized in Lean 4 (`v4.33.0`) under `Frontier/` with `moreLeanArgs = ["--trust=0"]`. Running `./run.sh` builds all libraries and executes `Audit.lean`, verifying **8 modules, 426 declarations, 290 theorem declarations** (124 authored theorems: 88 public, 36 private), zero custom axioms, zero `sorry`/`admit`/`native_decide`, and exact axiom closure `{propext, Classical.choice, Quot.sound}`.

| Paper result | Lean module(s) | Exact Lean symbols (`Frontier.` prefix) |
|---|---|---|
| Theorem 1 (signed axes optimality) | `Autoencoder.lean`, `Population.lean` | `SAE.population_optimal_iff_axes`, `SAE.population_improvement`, `SAE.optimal_iff_axes`, `SAE.strict_improvement`, `SAE.gain_formula`, `SAE.support_zero` |
| §1.3 Triangle counterexample ($20\%$ drop) | `Autoencoder.lean` | `SAE.triangle_scale_loss`, `SAE.triangle_optimal_scale`, `SAE.cui_theorem1_counterexample` |
| §2.1 Rotated zero-loss frames | `Identifiability.lean` | `SAE.rotated_identity`, `SAE.rival_not_permuted`, `SAE.cui_theorem3_counterexample` |
| Theorem 2 (singleton 1-sparsity repair) | `Identifiability.lean`, `Population.lean` | `SAE.singleton_optimal_iff`, `SAE.permuted_iff_one_sparse`, `SAE.iid_permuted_iff`, `SAE.population_permuted_iff` |
| Theorem 3 (inverse-time unlearning rate) | `Dynamics.lean`, `Unlearning.lean` | `Purge.kl_grad`, `Purge.score_grad`, `Purge.batch_grad`, `Purge.population_grad`, `Purge.population_rate` |
| §3.3 Unlearning counterexamples | `Unlearning.lean`, `Dynamics.lean` | `Purge.zaradoukas_theorem1_counterexample`, `Purge.zaradoukas_corollary1_counterexample`, `Purge.shared_epsilon_counterexample`, `Purge.exact_max_counterexample`, `Purge.corollary1_limit_counterexample`, `Purge.fixed_leakage`, `Purge.two_query_max` |
| Proposition 1 (odds equivalence & envelope) | `Unlearning.lean` | `Purge.suppression_iff`, `Purge.boundary_step`, `Purge.envelope_step`, `Purge.sharp_envelope`, `Purge.envelope_limit`, `Purge.unmixed_limit` |
| Theorem 4 (KL gradient factor of 2) | `Importance.lean` | `IS.change_of_law`, `IS.label_invariance`, `IS.corrected_gradient`, `IS.prompts`, `IS.eq12_iff_stationary`, `IS.unique_scaling`, `IS.nguyen_theorem1_counterexample` |
| Theorem 5 (reward-reversal boundary) | `Stopping.lean` | `Stopping.room_of_mass`, `Stopping.angular_iff`, `Stopping.corrected_iff`, `Stopping.policy_iff`, `Stopping.line_iff`, `Stopping.karwowski_theorem1_counterexample`, `Stopping.difference_projection_counterexample` |

**Scope and limitations.** Lean verifies all mathematical definitions, counterexamples, and implications listed above. Mapping each published paper's prose and equation numbering onto the formalized definitions, diagnosing specific appendix proof steps, and discussing unreachable states in flow matrices are mathematical arguments in this manuscript and [LITERATURE.md](LITERATURE.md). None of the four papers' empirical experiments were rerun.

---

## References

- Y. Y. Bay and K. A. Yearick. *GRPO, Dr. GRPO, and DAPO Are Three Operations on One Number: The Group-Standard-Deviation Identity*. arXiv:2607.00152v1, 2026. https://arxiv.org/pdf/2607.00152v1
- J. Cui, Q. Zhang, Y. Wang, and Y. Wang. *On the Limits of Sparse Autoencoders: A Theoretical Framework and Reweighted Remedy*. In *ICLR*, 2026 (arXiv:2506.15963). https://proceedings.iclr.cc/paper_files/paper/2026/file/fc6bd0eef19459655d5b097af783661d-Paper-Conference.pdf
- J. Karwowski, O. Hayman, X. Bai, K. Kiendlhofer, C. Griffin, and J. Skalse. *Goodhart's Law in Reinforcement Learning*. In *ICLR*, 2024 (arXiv:2310.09144). https://proceedings.iclr.cc/paper_files/paper/2024/file/6ad68a54eaa8f9bf6ac698b02ec05048-Paper-Conference.pdf
- Y. Mroueh. *Reinforcement Learning with Verifiable Rewards: GRPO's Loss, Dynamics, and Success Amplification*. In *ICML*, PMLR 306:90821–90847, 2026. https://proceedings.mlr.press/v306/mroueh26a.html
- P. M. Nguyen, N.-H. Nguyen, D. H. M. Nguyen, A. Liu, A. Mai, B. T. Nguyen, D. Sonntag, and K. D. Doan. *Mitigating Reward Over-optimization in Direct Alignment Algorithms with Importance Sampling*. In *NeurIPS*, 2025 (arXiv:2506.08681). https://proceedings.neurips.cc/paper_files/paper/2025/file/8f6c674a7edf57912f1a5830f4a66e3f-Paper-Conference.pdf
- M. Puthawala, K. Kothari, M. Lassas, I. Dokmanić, and M. de Hoop. *Globally Injective ReLU Networks*. *JMLR*, 2022 (arXiv:2006.08464v4). https://arxiv.org/pdf/2006.08464v4
- W. Shang, K. Sohn, D. Almeida, and H. Lee. *Understanding and Improving Convolutional Neural Networks via Concatenated Rectified Linear Units*. In *ICML*, 2016 (arXiv:1603.05201v2). https://arxiv.org/pdf/1603.05201v2
- Y. Tang, Z. D. Guo, Z. Zheng, D. Calandriello, R. Munos, M. Rowland, P. H. Richemond, M. Valko, B. Á. Pires, and B. Piot. *Generalized Preference Optimization: A Unified Approach to Offline Alignment*. arXiv:2402.05749v2, 2024. https://arxiv.org/pdf/2402.05749v2
- W. Wang, X. Zhou, J. He, and X. Duan. *Analysis of On-policy Policy Gradient Methods under the Distribution Mismatch*. arXiv:2503.22244v3, 2026. https://arxiv.org/pdf/2503.22244v3
- E. Zaradoukas, B. Prenkaj, and G. Kasneci. *Reinforcement Unlearning via Group Relative Policy Optimization*. In *ICLR*, 2026 (arXiv:2601.20568). https://proceedings.iclr.cc/paper_files/paper/2026/file/71dbba3a3731f8eb9dcfa682460627a3-Paper-Conference.pdf
