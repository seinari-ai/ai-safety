# Smoothness, Uniqueness, and the Prediction Dimension of Regret Transfer

**Seinari Research**  
December 2026

## Abstract

How many real prediction coordinates does a convex surrogate loss require when we impose gradient smoothness, unique conditional optima, strict convexity, strong convexity, or a prescribed conditional regret transfer rate? We separate three distinct geometric costs: smoothing an existing finite polyhedral surrogate, requiring optima to be unique, and enforcing linear rather than square-root regret transfer.

First, for any finite polyhedral loss $L_y = \max_j D_{jy}$ on a finite-dimensional Euclidean space $E$ and any factor $\alpha \in (0,1)$, there exist $M_0 > 0$ and a single rounding map $r : E \to E$—independent of the experiment, target, link, penalty, and $M \ge M_0$—such that the sectionwise Moreau envelopes $K_y(x) = \inf_h \{L_y(x+h) + M\|h\|^2\}$ are convex, $2M$-smooth, and satisfy $e_p^K(x) \ge \alpha e_p^L(r(x))$ for every nonnegative weighting $p$ with finite infimum $H_p^L$. Smoothness therefore adds zero coordinates to any finite polyhedral surrogate while preserving every conditional calibration and regret-transfer guarantee up to an arbitrarily small multiplicative factor. Second, for every finite decision loss with no universally optimal action on the full simplex, strictly convex linear regret transfer in dimension $n+1$ is equivalent to convex linear regret transfer in dimension $n$ (with or without global smoothness), and every such strictly convex surrogate fails to attain its infimum at every distribution; strong convexity rules out linear transfer in every finite dimension and enforces an $\Omega(\sqrt{\epsilon})$ conditional transfer floor even without differentiability or consistency. Third, on the full simplex for every ordinal quantile $\tau \in (0,1)$ on $K \ge 2$ labels, we obtain an exact regularity and attainment hierarchy: dimension $1$ for polyhedral or smooth convex linear transfer, $\min(2, K-1)$ for strictly convex calibration (with or without smoothness), $2$ for strictly convex linear transfer (with or without smoothness), and $K-1$ for strongly convex calibration or square-root transfer (with a sharp $O(\sqrt{e})$ rate); under uniqueness of attained optima, attainment at either extreme label $\delta_0$ or $\delta_{K-1}$ alone already forces dimension $K-1$. Fourth, an off-promise inverse-scale tangent obstruction (valid on arbitrary convex report domains) and a finite-winner-list polyhedral obstruction yield a restricted full-support experiment on $K \ge 1$ binary questions where smooth strongly convex square-root dimension is $1$ while convex linear-transfer dimension and finite polyhedral calibration dimension are both $K$. Finally, bipartite quadratic interpolation combined with Helly affine panel systems characterizes calibration, attained indirect elicitation, and prescribed regret rates under any curvature window $0 \le m < M$, and proves that all qualitative regularity hierarchies collapse on finitely many distributions. Every theorem in this paper is machine-checked in Lean 4 (`v4.33.0`) under `--trust=0` using only standard axioms.

---

## 1. Introduction

Convex surrogate losses mediate between discrete decision problems and continuous optimization: a predictor outputs a real report vector $u \in E \cong \mathbb{R}^d$, suffers a convex outcome-indexed loss $L_y(u)$, and a link $\psi : E \to A$ decodes $u$ into an action. The *prediction dimension* (or report dimension) of a decision task is the smallest $d$ admitting a convex surrogate that is calibrated—or achieves a specified conditional regret transfer rate—on a promised class of distributions.

In practice and in theory, surrogates are rarely unconstrained convex functions. Gradient-based optimization favors globally smooth surrogates (differentiable with Lipschitz gradient), uniqueness of Bayes-optimal reports motivates strictly or strongly convex sections, and fast statistical rates motivate linear rather than square-root conditional regret transfer ($e_p(u) \ge c\,\Delta(p, \psi(u))$ versus $e_p(u) \ge c\,\Delta(p, \psi(u))^2$). Prior work established smooth linear-regret constructions in the target's full affine dimension via convolutional Fenchel–Young losses (Cao, Bao, Feng, and An, 2025) and linear-core surrogates (Mohri and Zhong, 2026), differentiable scalar calibration for orderable targets alongside strong-convexity obstructions (Khurana et al., 2025), and local-curvature $\Omega(\sqrt{\epsilon})$ rate lower bounds versus polyhedral linear transfer (Frongillo and Waggoner, 2021). Yet the exact report-dimension price of smoothness, strictness, strong convexity, attainment, and transfer exponent remained open:

- Does requiring global smoothness ever increase the minimum dimension above that of a finite polyhedral surrogate?
- What is the exact dimension price of strict convexity or strong convexity, and how does attainment interact with uniqueness?
- Can a smooth strongly convex surrogate achieve a strictly smaller prediction dimension than every finite polyhedral surrogate, or can changing the transfer rate from $O(\sqrt{e})$ to $O(e)$ force an arbitrarily large dimension jump on the same experiment?
- What exact geometric test characterizes existence of a surrogate in fixed dimension $d$ under prescribed strong-convexity and smoothness bounds $0 \le m < M$?

| Experiment and surrogate class | Exact dim. | Transfer guarantee |
|---|---:|---|
| Ordinal quantile ($K \ge 2$), full simplex, polyhedral or smooth convex | $1$ | linear ($O(e)$) |
| Ordinal quantile ($K \ge 2$), full simplex, strictly convex ($\pm$ smooth) | $\min(2, K-1)$ | calibration |
| Ordinal quantile ($K \ge 2$), full simplex, strictly convex ($\pm$ smooth) | $2$ | linear ($O(e)$) |
| Ordinal quantile ($K \ge 2$), unique if attained, attained at $\delta_0$ or $\delta_{K-1}$ | $K-1$ | calibration |
| Ordinal quantile ($K \ge 2$), full simplex, strongly convex ($\pm$ smooth) | $K-1$ | $O(\sqrt{e})$; sharp |
| Tagged confidence shells ($K \ge 1$ binary questions), smooth strongly convex | $1$ | $O(\sqrt{e})$ |
| Tagged confidence shells ($K \ge 1$), finite polyhedral | $K$ | calibration or linear |
| Tagged confidence shells ($K \ge 1$), convex or smooth convex | $K$ | linear ($O(e)$) |

*Table 1: Exact minimum Euclidean prediction dimensions across regularity, attainment, and transfer-rate constraints (Theorems 4 and 7; packaged as seven `IsLeast` theorems in `SmoothRates/Results.lean`). Here $e$ denotes conditional surrogate excess risk and smooth means globally Lipschitz gradient.*

**Overview of main results.** Five structural mechanisms drive Table 1:

1. **Zero-dimension-cost smoothing of finite polyhedral losses (Theorem 1, Section 3).** Additive uniform approximation of a polyhedral surrogate fails for calibration because conditional excess-risk gaps can approach zero across distributions. By instead rounding all affine slacks simultaneously via a projection lemma from Farkas-type elimination, we prove that sufficiently narrow sectionwise Moreau envelopes $K_y(x) = \inf_h\{L_y(x+h) + M\|h\|^2\}$ satisfy the pointwise risk-excess dominance $e_p^K(x) \ge \alpha e_p^L(r(x))$ for one fixed map $r : E \to E$ across every nonnegative weighting $p$, every target, every link, and every transfer bound.
2. **Strict convexity adds exactly one coordinate for linear transfer, at the price of universal nonattainment (Theorems 2–3, Section 4).** For any nontrivial finite loss matrix on the full simplex, localization around a full-support tie shows that no strictly convex surrogate with linear transfer can attain a minimum at that tie. A recession-ray argument forces a single escape direction shared by all outcome sections, ruling out attainment at *every* law and allowing a transversal hyperplane quotient that drops the dimension by one while preserving both the transfer constant and global smoothness. Conversely, a hyperbolic lift $\sqrt{1+\|u\|^2+t^2}-t$ restores strict convexity and smoothness in one extra coordinate. Under global strong convexity, every law attains its minimum, ruling out linear transfer at every finite dimension and enforcing a universal $\Omega(\sqrt{\epsilon})$ floor without differentiability or consistency.
3. **Support-flag dimension collapse for ordinal quantiles (Theorem 4, Section 5).** Although real pinball loss is one-dimensional and smoothable to $1$ coordinate with linear transfer, requiring unique optima propagates excluded simplex faces along a nested flag of quantile strata $S_0 \subseteq \overline{S_1} \subseteq \cdots \subseteq \overline{S_{K-1}}$ until an optimal fiber avoids every proper face of the simplex, forcing $\dim E \ge K-1$. Because nonattainment at $p_0 = \tau\delta_0 + (1-\tau)\delta_{K-1}$ yields a shared escape ray for $\delta_0$ and $\delta_{K-1}$, attainment at *either* extreme label alone triggers the full $K-1$ bound. Dropping attainment lets strict smooth surrogates succeed in dimension $\min(2, K-1)$ for calibration and $2$ for linear transfer.
4. **Inverse-scale tangent obstructions and reverse smooth-vs-polyhedral separation (Theorems 5–7, Sections 6–7).** Extending off-promise flat lower bounds from our companion work (`ConvexReports`) to priced inverse-scale exclusions (Theorem 5, valid on arbitrary convex report domains) and to finite optimal-report lists (Theorem 6, covering all finite polyhedral surrogates), we construct a restricted full-support family of $K$-question laws—tagged confidence shells—whose entire $K$-bit answer is encoded in the scale of one coordinate bias. Smooth strongly convex square-root dimension is $1$, whereas convex linear-transfer dimension and finite polyhedral calibration dimension are both $K$.
5. **Bipartite curvature interpolation and finite-law collapse (Theorems 8–10, Section 8).** Extending smooth strongly convex interpolation (Taylor, Hendrickx, and Glineur, 2017) from point-gradient data to infinite families of affine lower obstacles and upper marks yields a bipartite pairwise quadratic criterion (Theorem 8). Combining it with Helly affine panel separation gives exact necessary and sufficient geometric tests in fixed dimension $d$ for calibration, attained indirect elicitation, and prescribed regret transfer under any curvature window $0 \le m < M$ (Theorem 9). On finitely many laws, all qualitative regularity classes collapse to the same dimension (Theorem 10).

---

## 2. Setup and Preliminaries

Let $Y$ be a finite outcome set and $A$ an action set. An *experiment* is a nonempty indexed family $(p_i, \Gamma_i)_{i \in I}$, where each $p_i \in \mathbb{R}_{\ge 0}^Y$ is a nonnegative weight vector on $Y$ and $\Gamma_i \subseteq A$ is the set of allowed (optimal) actions at index $i$. On the full probability simplex $\Delta_Y = \{p \in \mathbb{R}_{\ge 0}^Y : \sum_y p_y = 1\}$, a finite loss matrix $T : Y \times A \to \mathbb{R}$ induces target excess risk

$$\Delta(p, a) = p \cdot T_a - \min_{b \in A} p \cdot T_b, \qquad \Gamma(p) = \{a \in A : \Delta(p, a) = 0\}.$$

A *surrogate* on a finite-dimensional real Euclidean space $E$ (or, where stated, a nonempty convex subset $S \subseteq E$ of a finite-dimensional normed space) consists of finite-valued convex outcome sections $L_y : E \to \mathbb{R}$ ($y \in Y$) and an arbitrary link $\psi : E \to A$. For any weight vector $p \in \mathbb{R}_{\ge 0}^Y$, write

$$R_p(u) = \sum_{y \in Y} p_y L_y(u), \qquad H_p = \inf_{u \in E} R_p(u), \qquad e_p(u) = R_p(u) - H_p.$$

We require $H_{p_i} > -\infty$ for all $i \in I$.

- **Calibration:** for every $i \in I$, $\inf_{u : \psi(u) \notin \Gamma_i} R_{p_i}(u) > H_{p_i}$; equivalently, there exist a witness report $u_i$ and $\epsilon_i > 0$ such that $R_{p_i}(u_i) + \epsilon_i \le R_{p_i}(u)$ whenever $\psi(u) \notin \Gamma_i$.
- **Attained indirect elicitation:** for every $i \in I$, $R_{p_i}$ attains its infimum on $E$, and every minimizer $u \in \arg\min R_{p_i}$ satisfies $\psi(u) \in \Gamma_i$.
- **Regret transfer:** for a penalty $D : I \times A \to \mathbb{R}$ and constant $c > 0$,

$$e_{p_i}(u) \ge c\,D(i, \psi(u)) \qquad \text{for all } i \in I \text{ and all } u \in E. \tag{1}$$

Equivalently (formalized as `Tangent.Transfer`), $H_{p_i} > -\infty$ and every lower bound $b \le \inf_v R_{p_i}(v)$ satisfies $R_{p_i}(u) - b \ge c\,D(i, \psi(u))$. Taking $D = \Delta$ gives *linear transfer*; taking $D = \Delta^2$ gives *square-root transfer* ($\Delta \le \sqrt{e/c}$). All statements are conditional; for normalized laws and measurable rules they integrate immediately (using Cauchy–Schwarz for $D = \Delta^2$).

A function $f : E \to \mathbb{R}$ is *$L$-smooth* if it is Fréchet differentiable everywhere on $E$ with $\|\nabla f(x) - \nabla f(z)\| \le L\|x - z\|$. It is *strictly convex* if $f((1-\lambda)x + \lambda z) < (1-\lambda)f(x) + \lambda f(z)$ for all $x \ne z$ and $\lambda \in (0,1)$, and *$\mu$-strongly convex* ($\mu > 0$) if $f - \frac{\mu}{2}\|\cdot\|^2$ is convex. A *finite polyhedral loss* has $L_y(u) = \max_{j \in J} D_{jy}(u)$ for finitely many affine panels $D_{jy}(u) = b_{jy} + g_{jy}(u)$ on all of $E$.

---

## 3. Smoothing Finite Polyhedral Surrogates Without Increasing Dimension

**Theorem 1 (Same-dimension polyhedral smoothing; `Polyhedral.smooth`).** *Let $L_y(u) = \max_{j \in J} D_{jy}(u)$ be a finite polyhedral loss on a finite-dimensional Euclidean space $E$, and fix $\alpha \in (0,1)$. There exist $M_0 > 0$ and a single rounding map $r : E \to E$ such that for every $M \ge M_0$, the sectionwise Moreau envelopes*

$$K_y(x) = \inf_{h \in E} \bigl\{ L_y(x + h) + M\|h\|^2 \bigr\}$$

*are finite, convex, and $2M$-smooth on $E$, and for every nonnegative weight vector $p \in \mathbb{R}_{\ge 0}^Y$ with $H_p^L > -\infty$, one has $H_p^K > -\infty$ and*

$$e_p^K(x) \ge \alpha\, e_p^L\bigl(r(x)\bigr) \qquad \text{for all } x \in E. \tag{2}$$

*Consequently, pairing $K$ with the composed link $\psi \circ r$ preserves calibration and maps any transfer bound (1) with coefficient $c$ to a transfer bound with coefficient $\alpha c$, with $r$ independent of the experiment, target, link, penalty, and $M \ge M_0$.*

**Proof.**

*Step 1 (Simultaneous slack rounding, `Projection.round`).* Let $A : E \to \mathbb{R}^T$ be linear ($T$ finite), $c \in \mathbb{R}^T$, and $\alpha \in (0,1)$. By Fourier–Motzkin elimination, the feasibility cone $\{b \in \mathbb{R}^T : \exists u \in E,\, Au \le b\}$ is defined by finitely many linear inequalities $g_k(b) \ge 0$ with each $g_k$ nonnegative on $\mathbb{R}_{\ge 0}^T$. Choose $\delta > 0$ with $\delta \le (1-\alpha)g_k(c)/(g_k(\mathbf{1})+1)$ simultaneously for all $k$ with $g_k(c) > 0$. Whenever $s$ is feasible ($g_k(s) \ge g_k(c)$), $w = (s - \delta \mathbf{1})_+$ satisfies $g_k(w) \ge 0$ when $g_k(c) \le 0$ and $g_k(w) \ge g_k(s) - \delta g_k(\mathbf{1}) \ge \alpha g_k(c)$ when $g_k(c) > 0$. Hence $g_k(w - \alpha c) \ge 0$ for all $k$, yielding $r \in E$ with $\alpha(Ar + c) \le (s - \delta \mathbf{1})_+$.

*Step 2 (Robust sectionwise inequality, `Polyhedral.shrink`, `robust`).* Write $D_{jy}(u) = b_{jy} + g_{jy}(u)$ and pick $B > 0$ bounding $\|g_{ky} - g_{jy}\|$ and $\|g_{jy}\|$. Applying Step 1 to the rows $D_{ky} - D_{jy}$ with feasible right-hand side $s_{yj}(x) = L_y(x) - D_{jy}(x)$ gives $r = r(x)$ with $\alpha s_{yj}(r) \le (s_{yj}(x) - \delta)_+$. For $\rho = \delta/(2B)$ and $\|h\| \le \rho$, $s_{yj}(x+h) \ge (s_{yj}(x) - \delta)_+ \ge \alpha s_{yj}(r)$. Expanding each affine piece yields, for every competitor $v \in E$, outcome $y \in Y$, and $\|h\| \le \rho$,

$$L_y\bigl(x + \alpha(v - r) + h\bigr) \le L_y(x + h) + \alpha\bigl(L_y(v) - L_y(r)\bigr). \tag{3}$$

*Step 3 (Moreau envelope and dominance, `Moreau.formula`, `window`, `comparison`).* For $M \ge M_0 := B/\rho$, displacements $\|h\| > \rho$ cannot beat $h = 0$. Adding $M\|h\|^2$ and infimizing (3) over $\|h\| \le \rho$ gives $K_y(x + \alpha(v - r)) \le K_y(x) + \alpha(L_y(v) - L_y(r))$ with the *same* competing report $x + \alpha(v - r)$ across every outcome $y$. Summing against $p_y \ge 0$ and infimizing over $v$ yields (2). Lowering each affine piece by $\|g_{jy}\|^2/(4M)$ identifies $K_y$ via Theorem 8 as a finite, convex, $2M$-smooth loss satisfying the exact Moreau formula without a proximal selection premise. $\square$

---

## 4. Strict Convexity, Universal Nonattainment, and the Strong-Convexity Floor

Throughout this section, $Y$ and $A$ are finite and nonempty, the experiment is the full probability simplex $\Delta_Y$, and the finite loss matrix $T : Y \times A \to \mathbb{R}$ has no universally optimal action (`Switches`). Let $\Delta$ dominate all pairwise risk differences: $\Delta(p, a) \ge p \cdot (T_a - T_b)$ (`Beats`).

**Theorem 2 (Strict +1 dimension law and universal nonattainment; `Model.plus_one`, `smooth_plus_one`, `Quotient.nowhere`).** *Fix $n \ge 0$ and $c > 0$. There exists a strictly convex surrogate on $\mathbb{R}^{n+1}$ satisfying linear transfer $e_p(u) \ge c\,\Delta(p, \psi(u))$ on $\Delta_Y$ if and only if there exists a convex surrogate on $\mathbb{R}^n$ satisfying linear transfer with the same constant $c$. The equivalence also holds with global smoothness imposed on both sides. Moreover, every strictly convex surrogate achieving linear transfer on $\Delta_Y$ fails to attain its risk infimum at every distribution $p \in \Delta_Y$ (and therefore cannot exist in dimension $0$).*

**Proof.**

*Step 1 (Full-support tie, `Tie.boundary`, `ties`).* Because no action is universally optimal, partitioning $\mathrm{int}(\Delta_Y)$ by unique optimal loss columns cannot cover the connected open simplex with disjoint open cells. Hence some $p \in \mathrm{int}(\Delta_Y)$ has, for every $a \in A$, a competitor $b \in A$ with $T_b \ne T_a$ and $p \cdot T_b \le p \cdot T_a$; by full support of $p$, there exists $q \in \Delta_Y$ with $d := q \cdot (T_a - T_b) > 0$.

*Step 2 (No unique minimizer at $p$, `Single.localize`, `Tie.no_unique`).* If $x$ were the unique minimizer of $R_p$, set $a = \psi(x)$ and $p_t = (1-t)p + tq$. Compactness of small spheres $S(x, \eta)$ around $x$ forces interior minimizers $v_t \in B(x, \eta)$ of $R_{p_t}$ for sufficiently small $t > 0$, which are global by convexity. Linear transfer gives $ctd \le e_{p_t}(x) \le t(R_q(x) - R_q(v_t))$, contradicting continuity of $R_q$ as $\eta \downarrow 0$.

*Step 3 (Shared escape ray and universal nonattainment, `Escape.escape_support`, `Quotient.nowhere`).* Under strict convexity, $R_p$ is therefore unattained. The closed convex sublevel $\{u : R_p(u) \le R_p(0)\}$ must contain a ray $\{td : t \ge 0\}$ ($\|d\| = 1$), else a sphere strictly above $R_p(0)$ would force an interior minimizer. Boundedness below of vertex risks and full support of $p$ bound every $L_y(td)$ above, so every affine minorant of $L_y$ has nonpositive slope along $d$, giving $L_y(x + td) \le L_y(x)$ everywhere for all $y \in Y$. Thus any minimizer $x$ of any $R_r$ would share optimality with $x + d \ne x$, contradicting strict convexity.

*Step 4 (Transversal recession quotient, `Limit.Recedes.transfer`, `transversal`, `Quotient.drop`, `drop_smooth`).* On a complementary hyperplane $V$ ($\dim V = n$), $K_y(u) := \lim_{t \to \infty} L_y(u + td)$ is finite and convex with $H_r^K = H_r^L$ for all $r \in \Delta_Y$. Choosing an action $\varphi(u) \in A$ occurring arbitrarily far along $u + \mathbb{R}_{\ge 0} d$ preserves $e_r^K(u) \ge c\,\Delta(r, \varphi(u))$ for all $r \in \Delta_Y$. If $L_y$ is $2M$-smooth, convexity of $M\|u\|^2 - L_y(u + td)$ passes to the limit, preserving $2M$-smoothness.

*Step 5 (Hyperbolic strict lift, `Bump.lift_transfer`, `lift_smooth`).* Conversely, given convex $(L, \psi)$ on $\mathbb{R}^n$, setting $\widetilde{L}_y(u, t) = L_y(u) + \sqrt{1 + \|u\|^2 + t^2} - t$ and $\widetilde{\psi}(u, t) = \psi(u)$ adds a strictly convex, globally $1$-smooth, positive bump with $\inf_t b(u, t) = 0$, preserving $H_r$ and $c$ while increasing any smoothness bound by at most $1$. $\square$

**Theorem 3 (Nonsmooth strong-convexity rate floor; `Power.root_floor`, `Quotient.no_strong`).** *Under the same hypotheses on $(Y, A, T, \Delta)$, suppose every section $L_y : E \to \mathbb{R}$ is $\mu$-strongly convex for a common $\mu > 0$ (with no differentiability or consistency assumption). Then linear transfer is impossible in every finite dimension; moreover, for every link $\psi : E \to A$, there exist a single report $x \in E$ and constants $k, \epsilon_0 > 0$ such that for every $\epsilon \in (0, \epsilon_0]$, there is a distribution $r \in \Delta_Y$ satisfying*

$$e_r(x) \le \epsilon \qquad \text{and} \qquad \Delta\bigl(r, \psi(x)\bigr) \ge k\sqrt{\epsilon}.$$

**Proof.** At the full-support tie $p$ from Step 1 of Theorem 2, $\mu$-strong convexity gives a unique minimizer $x$ (`Strong.strong_min`), immediately ruling out linear transfer via Theorem 2 (`Quotient.no_strong`). Midpoint strong convexity yields $R_p(u) - R_p(x) \ge \frac{\mu}{4}\|u - x\|^2$ (`Power.growth`). Choosing $q, d > 0$ for $a = \psi(x)$ and an affine support slope $g$ of $R_q$ at $x$, for $t \in [0, 1/2]$ we get $R_{p_t}(x) - R_{p_t}(u) \le t\|g\|\|u-x\| - \frac{\mu}{8}\|u-x\|^2 \le B t^2$ with $B = (2\|g\|^2 + 1)/\mu$ (`Power.quadratic_path`). Setting $\epsilon_0 = B/4$, $k = d/\sqrt{B}$, and $t = \sqrt{\epsilon/B}$ gives $e_{p_t}(x) \le \epsilon$ and $\Delta(p_t, \psi(x)) \ge td = k\sqrt{\epsilon}$. $\square$

---

## 5. Ordinal Quantiles: Exact Regularity and Attainment Hierarchy

Fix $n = K - 1 \ge 1$ and $\tau \in (0,1)$. Let $Y = A = \{0, 1, \dots, n\}$ with pinball loss $T_y(a) = \max\{(1-\tau)(a-y),\, \tau(y-a)\}$ and Bayes-optimal quantile set $\Gamma_\tau(p) = \{a \in Y : F_p(a-1) \le \tau \le F_p(a)\}$. Call a surrogate *single-optimum* (`Single`) if every attained conditional risk $R_p$ has a unique minimizer on $E$.

**Theorem 4 (Ordinal quantile dimension hierarchy; `Ordinal.dimensions`, `OrdinalStrict.one_endpoint`).** *For every $K = n + 1 \ge 2$ and $\tau \in (0, 1)$ on the full probability simplex $\Delta_Y$:*

1. *The minimum finite polyhedral and smooth convex dimensions for calibration or linear transfer are both $1$.*
2. *Under `Single` (in particular, under strict convexity), calibration requires dimension at least $\min(2, K-1)$, attained by a smooth strictly convex surrogate.*
3. *Under `Single`, if $R_{\delta_0}$, $R_{\delta_n}$, or $R_{p_0}$ ($p_0 = \tau\delta_0 + (1-\tau)\delta_n$) attains a minimum, then calibration requires dimension at least $K-1$.*
4. *Under strict convexity (with or without smoothness), the minimum dimension for linear transfer is $2$.*
5. *Under strong convexity (with or without smoothness), the minimum dimension for calibration or square-root transfer is $K-1$, with a sharp $O(\sqrt{e})$ transfer rate.*

**Proof.** Write $C(u) = \{q \in \Delta_Y : u \in \arg\min R_q\}$ and $F_y = \{q \in \Delta_Y : q_y = 0\}$. Under `Single` and calibration: (a) closedness of the optimality graph and compactness of $F_y$ imply that if $C(u) \cap F_y = \varnothing$ then $C(v) \cap F_y = \varnothing$ for all $v$ near $u$, while localization gives nearby minimizers for nearby laws (`Single.persistent`, `near`, `stable`); (b) any $p, q \in C(u)$ satisfy $\Gamma_\tau(p) = \Gamma_\tau(q)$, proved by mixing $\lambda\delta_a$ into $p$ to isolate any $a \in \Gamma_\tau(p)$ (`Ordinal.refine_tie`, `same`); (c) if a nonempty fiber $C(u)$ avoids every proper face $F_y$, then supporting slopes at $p \in C(u)$ define a linear map $w \mapsto (\sum_y w_y g_y, \sum_y w_y)$ into $E^* \times \mathbb{R}$ that must be injective, else moving along a kernel direction produces a face law in $C(u)$, forcing $\dim E \ge K - 1$ (`Single.interior`).

For $0 \le k \le n$, let $S_k = \{p : F_p(i) < \tau\ (i < k),\ F_p(i) = \tau\ (k \le i < n)\}$. Every $p \in S_k$ has $\Gamma_\tau(p) = \{k, \dots, n\}$, which forces $q_k > 0$ and $q_n > 0$ for every law $q$ with the same quantile set, and $S_k \subseteq \overline{S_{k+1}}$ via small mixtures with $\tau\delta_{k+1} + (1-\tau)\delta_n$. Starting from an attained minimizer $u_0$ at $p_0 \in S_0$ and stepping successively into persistence neighborhoods along $S_0, S_1, \dots, S_{n-1}$ produces a fiber $C(u_{n-1})$ avoiding every proper face, yielding $\dim E \ge K-1$ (`Single.flag`, `Ordinal.lower`).

If $R_{p_0}$ is unattained, the escape-ray argument yields a common nonincreasing direction $d$ for $L_0$ and $L_n$; attainment at $\delta_0$ or $\delta_n$ then contradicts `Single` (`Endpoints.attained_on_support`, `OrdinalStrict.one_endpoint`). Without attainment, in dimension $1$ the calibrated sublevels for $\delta_0$ and $\delta_n$ must overlap along $\mathbb{R}_{\ge 0} d$, contradicting $\Gamma_\tau(\delta_0) \cap \Gamma_\tau(\delta_n) = \varnothing$ (`Endpoints.nonattained_face`, `OrdinalStrict.single_lower`).

*Matching constructions:* Real pinball rounded to the nearest integer gives $1$-dimensional polyhedral linear transfer with $c = 1/2$; Theorem 1 smooths it to $1$-dimensional smooth linear transfer with $c = \alpha/2$ (`Pinball.scalar_smooth`); Theorem 2 lifts it to $2$-dimensional smooth strict linear transfer and rules out dimension $1$ (`OrdinalStrict.strict_fast_lower`, `strict_fast_upper`); and squared loss $L_y(u) = \|u - v_y\|^2$ on $v_y = (T_y(i) - T_y(n))_{i < n}$ gives a $2$-strongly convex, $2$-smooth $(K-1)$-dimensional surrogate with $e_p(u) \ge \frac{1}{4}\Delta(p, \psi(u))^2$ (`Strong.Ordinal.sharp`), which also supplies the $1$-dimensional strict smooth calibrated construction at $K = 2$. $\square$

---

## 6. Inverse-Scale Tangent Obstructions

Let $p \in \mathbb{R}_{>0}^Y$ satisfy $H_p > -\infty$ (possibly outside the experiment and without attainment). A vector $x \in \mathbb{R}^Y$ has *recurrent exclusion* of $B \subseteq A$ if for every $W$ there exist $w \ge W$ and $i \in I$ with $wp_i = wp + x$ and $\Gamma_i \cap B = \varnothing$ ($B = \varnothing$ means $x$ *recurs*); it has *priced exclusion* of $B$ if there exists $m > 0$ such that for every $W$ there exist $w \ge W$ and $i \in I$ with $wp_i = wp + x$ and $wD(i, a) \ge m$ for all $a \in B$.

**Theorem 5 (Inverse-scale tangent rank bound; `Tangent.clash`, `Tangent.rank`).** *Let $S \subseteq E$ be any nonempty convex subset of a finite-dimensional normed space $E$, and let $(L, \psi)$ be a convex surrogate on $S$ satisfying transfer (1) with $c > 0$. Suppose $p \in \mathbb{R}_{>0}^Y$ has $H_p > -\infty$. Then there exists a linear map $G : \mathbb{R}^Y \to E^*$ with $Gp = 0$ such that $Gx \ne Gz$ whenever there exists $B \subseteq A$ such that $x$ has priced exclusion of $B$, $z$ has priced exclusion of $A \setminus B$, and $-x$ recurs. In particular, if $T : V \to \mathbb{R}^Y$ is linear and every nonzero $Tv$ is $x - z$ of this form, then $\dim E \ge \dim V$.*

**Proof.** Take an affine supporting panel $D_y(u) = b_y + g_y(u) \le L_y(u)$ at $p$ with $Gp = 0$ and $b \cdot p = H_p$ (`Domain.support`). Put $C_x(w, u) = R_{wp + x}(u) - b \cdot (wp + x)$ and $\mathcal{S}_x = \{s : \exists w,\, \forall u \in S,\, C_x(w, u) \ge s\}$. If $Gx = Gz$, strict positivity of $p$ gives $(v - w)p + z - x \ge 0$ for all large $v$ with zero $G$-image, so

$$C_x(w, u) \le C_z(v, u) \qquad \forall u \in S \text{ and all sufficiently large } v. \tag{4}$$

Recurrence of $x$ and $-x$ makes $\mathcal{S}_x, \mathcal{S}_{-x}$ nonempty with pairwise sums $\le 0$ (since $C_x(w, u) + C_{-x}(r, u) = (w+r)e_p(u)$), so $\sup \mathcal{S}_x \in \mathbb{R}$. For any $s \in \mathcal{S}_x$, transferring $s$ to a recurrent sample on $z$ via (4) raises the bound by $cm_z$ on $\{u : \psi(u) \in A \setminus B\}$, transporting back to $x$ via (4), and combining with a recurrent sample on $x$ yields $s + c\min(m_x, m_z) \in \mathcal{S}_x$, contradicting $\sup \mathcal{S}_x < \infty$. Hence $G \circ T$ is injective. $\square$

**Theorem 6 (Finite-winner-list and polyhedral calibration rank bound; `Tangent.list_rank`, `Polyhedral.list`).** *Let $(L, \psi)$ be a calibrated full-space convex surrogate on $E$ with $p \in \mathbb{R}_{>0}^Y$ and $H_p > -\infty$. Suppose some finite set $U \subset E$ contains a minimizer of $R_{p_i}$ for every $i \in I$. Then there exists a linear map $G : \mathbb{R}^Y \to E^*$ with $Gp = 0$ such that $Gx \ne Gz$ whenever $x$ has recurrent exclusion of $B$ and $z$ has recurrent exclusion of $A \setminus B$. Moreover, every finite polyhedral loss whose infima are finite on a family of strictly positive laws admits such a finite winner list $U$.*

**Proof.** Some $u^* \in U$ minimizes $R_{w_k p + x}$ along $w_k \to \infty$, forcing $u^* \in \arg\min R_p$, $\psi(u^*) \notin B$, and constant $C_x(w, u^*)$. If $Gx = Gz$, sandwiching with (4) in both directions forces $u^*$ to minimize $R_{vp + z}$ for all large $v$, contradicting recurrent exclusion of $A \setminus B$ on $z$. For finite polyhedral losses on strictly positive laws, applying slack rounding to the panel excesses above a balanced supporting panel yields attainment, and picking one representative per realized active-piece pattern yields a finite winner list $U$ (`Polyhedral.list`). $\square$

---

## 7. Tagged Confidence Shells: Rate-Dependent and Smooth-vs-Polyhedral Separations

Take $K \ge 1$ binary questions indexed by $J$ with distinguished index $j \in J$, outcomes $(i, b) \in J \times \{-1, 1\}$, unnormalized weights $P_x(i, b) = 1 + bx_i$ (mass $2K$), actions $a \in \{-1, 1\}^J$, and target excess $D(x, a) = \sum_{i : a_i \ne a(x)_i} |x_i|$ (unnormalized excess $2D$, normalized $\Delta = D/K$). Choose an injection $N : \{-1, 1\}^J \times \mathbb{N} \to \mathbb{N}_{\ge 1}$ tending to $\infty$ with $n$, set $r_{a,n} = 8^{-N(a,n)}$, and restrict to bias vectors $x \in \mathbb{R}^J$ with

$$0 < |x_j| = \|x\|_\infty, \qquad r_{a(x), n} \le |x_j| \le 2r_{a(x), n} \quad \text{for some } n \in \mathbb{N}.$$

Every law in the promise has $|x_i| \le 1/4$ and hence full support; $x = 0$ is excluded.

**Theorem 7 (Tagged confidence shells separation; `Shells.dimensions`, `Shells.lower`, `Shells.poly_lower`).** *On the tagged confidence shells experiment for any $K = |J| \ge 1$:*

1. *The minimum smooth strongly convex dimension for calibration or square-root transfer is $1$.*
2. *The minimum convex dimension and smooth convex dimension for linear transfer are both $K$ (with the lower bound holding on every nonempty convex report domain $S \subseteq E$).*
3. *The minimum finite polyhedral dimension even for calibration (or linear transfer) is $K$.*

**Proof.** *Upper bounds:* The scalar $2$-strongly convex, $2$-smooth square loss $L_{i,b}(u) = (u - Kb\,\mathbf{1}_{i=j})^2$ has normalized excess $(u - x_j)^2$; decoding from the disjoint enlarged bands $(r_{a,n}/2, 3r_{a,n})$ gives $\Delta \le 4\sqrt{e}$ (`Shells.root_rate`, `regular`). On $\mathbb{R}^J$, both the smooth linear-core loss $L_{i,b}(u) = 2 + (u_i - 1)_+^2 + (-u_i - 1)_+^2 - bu_i$ and the polyhedral hinge $(1 - bu_i)_+$ with coordinate-sign link give normalized linear transfer $\Delta \le e$ (`Shells.linear_rate`, `hinge_rate`).

*Lower bounds:* With excluded center $p(i, b) = 1$ and $Tv(i, b) = bv_i$, every $x$ in the cone $0 < |x_j| = \|x\|_\infty$ recurs with priced exclusion $|x_i|$ on any wrong nonzero coordinate $i$, and $-x$ also recurs. Every nonzero $v \in \mathbb{R}^J$ decomposes as $v = x - z$ in this cone with some strict coordinate disagreement ($x = v/2, z = -v/2$ if $v$ is supported on $j$; else $x = te_j + v/2, z = te_j - v/2$ with $t = 1 + \sum_k |v_k|$). Theorems 5 and 6 immediately give $\dim E \ge K$ for convex linear transfer (on arbitrary convex domains) and for finite polyhedral calibration. $\square$

---

## 8. Exact Geometric Characterization at Prescribed Curvature and Finite-Law Collapse

Fix $0 \le m < M$ and call $L$ *$(2m, 2M)$-curved* if every section $L_y$ is $2m$-strongly convex and $2M$-smooth.

### 8.1 Bipartite Curvature Interpolation

**Theorem 8 (Bipartite curvature interpolation; `Interpolation.window_iff`, `iff_loss`, `pairwise`).** *Fix $0 \le m < M$ and put $C = M - m > 0$. Given nonempty (possibly infinite) families of affine lower panels $D_{jy}(u) = b_{jy} + g_{jy}(u)$ and marked sites $(s_i, h_{iy})$, there exists a $(2m, 2M)$-curved loss $L$ with $D_{jy} \le L_y$ and $L_y(s_i) \le h_{iy}$ for all $i, j, y$ if and only if for each $y$ there exist vectors $(w_{jy})$ and $(a_{iy})$ in $E$ such that (suppressing $y$), with $F_j(u) = D_j(u) + m\|u - w_j\|^2 - m\|u\|^2$ and $q_j = g_j - 2mw_j$,*

$$F_j(a_i) + \frac{\|q_j\|^2}{4C} + C\|s_i - a_i\|^2 \le h_i - m\|s_i\|^2 \qquad \forall i, j. \tag{5}$$

**Proof.** $(2m, 2M)$-curvature is equivalent to the quadratic jet window $m\|z-x\|^2 \le f(z) - f(x) - g_x(z-x) \le M\|z-x\|^2$ (`window_iff`, `Smooth.sharp`). Necessity raises each floor $D_j$ to $D_j + m\|\cdot - w_j\|^2$, subtracts $m\|\cdot\|^2$, and completes the square for the upper $C$-paraboloid at each mark $s_i$. Sufficiency takes the pointwise infimum of all translated $C$-paraboloids dominating every $F_j$ (`Envelope.Caps.interpolate`), proves convexity via the convex admissible set of $(a, b)$ and $2C$-smoothness via convexity of $C\|\cdot\|^2 - \tilde{L}$, and restores $m\|\cdot\|^2$. $\square$

### 8.2 Combining Curvature Interpolation with Decision Constraints

**Theorem 9 (Exact curvature-constrained geometric criteria; `Programs.test_iff`, `calibration_iff`, `indirect_iff`, `rate_iff`, `Interpolation.calibration_iff`).** *Fix $0 \le m < M$, an experiment $(p_i, \Gamma_i)_{i \in I}$, and real targets $(l_i, h_i, b_i)_{i \in I}$. A $(2m, 2M)$-curved surrogate $(L, \psi)$ on $E$ ($\dim E = d$) satisfies $R_{p_i}(u) \ge l_i$ ($\forall u$), $\exists s_i,\, R_{p_i}(s_i) \le h_i$, and $R_{p_i}(u) \le b_i \Rightarrow \psi(u) \in \Gamma_i$ if and only if there exist marked sites $s_i$, heights $h_{iy}$ with $\sum_y p_{iy} h_{iy} \le h_i$, and a pointwise-bounded-above book of affine panels $(D_{jy})_{j \in J}$ such that: (1) all panels lie below the marks and each law has a balanced floor panel with weighted intercept $\ge l_i$; (2) for every forbidden family $S \subseteq I$ ($\bigcap_{i \in S} \Gamma_i = \varnothing$) and closed integer ball $\overline{B}(0, R)$, at most $d+1$ law-panel pairs have empty halfspace intersection on $\overline{B}(0, R)$; and (3) (5) holds for the book and marks. Specializing $(l, h, b)$ characterizes calibration ($h_i < b_i$), attained indirect elicitation ($l_i = h_i = b_i$), and prescribed transfer (1) via copies over $(\eta, t) \in (0, \infty) \times \mathbb{R}$. Under finite forbidden-family witnesses (e.g., finite $A$ or $I$), calibration reduces to the smaller balanced-cut `Design` test augmented with (5).*

**Proof.** Necessity collects all affine minorant panels of $L$, applies convex duality for balanced floors, Helly's theorem on compact integer balls, and Theorem 8. Sufficiency reconstructs $L$ via Theorem 8 and decodes each $u \in E$ using `Portfolio.Separates` and `decode` from `ConvexReports`. $\square$

### 8.3 Collapse on Finite Experiments

**Theorem 10 (Finite-law collapse; `Finite.finite_iff`, `finite_transfer`).** *If $I$ is finite and nonempty, existence of a calibrated convex surrogate on $E$ is equivalent to existence on $E$ of a calibrated smooth strongly convex surrogate. If $A$ is also finite, every calibrated surrogate on $E$ transfers any finite penalty $D$ vanishing on $\Gamma_i$ with some uniform positive coefficient $c > 0$.*

**Proof.** Extract a finite polyhedral surrogate in the same dimension via `ConvexReports.finite_polyhedral`, smooth it via Theorem 1, add a sufficiently small quadratic $m\|u\|^2$ preserving every finite calibration gap, and take $c$ below the minimum gap-to-penalty ratio over finite $I \times A$. $\square$

---

## 9. Limitations and Open Problems

1. **Conditional versus statistical guarantees.** All ten theorems concern conditional risk and pointwise regret transfer; statistical guarantees additionally require measurable decision rules and hypothesis-class control.
2. **Smoothing arbitrary non-polyhedral convex losses.** Theorem 1 begins from a finite polyhedral loss and lets $2M$ grow as $\alpha \uparrow 1$. Whether unrestricted convex calibration dimension always equals smooth convex calibration dimension on every full-simplex task remains open.
3. **Intermediate rates and full-simplex exponent gaps.** Theorem 7 separates $O(\sqrt{e})$ from $O(e)$ on a restricted full-support experiment using a scale-sensitive decoder. Intermediate exponents $e^\theta$ ($\theta \in (1/2, 1)$) and full-simplex exponent separations remain open.
4. **Coordinate dimension versus computation and sample complexity.** Dimensions count real output coordinates only, not conditioning of $M$, decoder complexity, or sample complexity.

---

## 10. Machine-Checked Verification (Lean 4)

Every theorem in this paper (Theorems 1–10 and all seven exact minima in Table 1) is machine-checked in Lean 4 (`v4.33.0`) under `--trust=0`. Running `./run.sh` builds all project libraries with `moreLeanArgs = ["--trust=0"]` and runs `Audit.lean` via `Seinari.auditProject`, checking 33 modules, 582 declarations, and 398 theorems in `SmoothRates` alongside 10 imported modules, 298 declarations, and 138 theorems in `ConvexReports` against only `Quot.sound`, `Classical.choice`, and `propext`, with zero errors, warnings, `sorry`, custom axioms, or unsafe escape hatches.

| Paper Result | Lean Module(s) (`SmoothRates/`) | Exact Lean Symbols |
|---|---|---|
| Theorem 1 | `Projection.lean`, `Round.lean`, `Moreau.lean`, `Polyhedral.lean` | `Projection.round`, `Polyhedral.{shrink, robust, smooth}`, `Moreau.{formula, window, comparison}`, `Dominates.{calibration, transfer}` |
| Theorem 2 | `Unique.lean`, `Tie.lean`, `Escape.lean`, `Limit.lean`, `Bump.lean`, `Quotient.lean`, `Strict.lean` | `Single.localize`, `Tie.{boundary, ties, no_unique}`, `Escape.escape_support`, `Limit.{Recedes.transfer, transversal}`, `Bump.{lift_transfer, lift_smooth}`, `Quotient.{nowhere, drop, drop_smooth}`, `Model.{plus_one, smooth_plus_one}` |
| Theorem 3 | `Power.lean`, `Strong.lean`, `Quotient.lean` | `Power.{growth, quadratic_path, root_floor}`, `Strong.strong_min`, `Quotient.no_strong` |
| Theorem 4 | `Flags.lean`, `Endpoints.lean`, `Ordinal.lean`, `OrdinalStrict.lean`, `Pinball.lean`, `Strong.lean`, `Results.lean` | `Single.{persistent, interior, flag}`, `Ordinal.{refine_tie, same, lower, dimensions}`, `Endpoints.{attained_on_support, nonattained_face}`, `OrdinalStrict.{one_endpoint, single_lower, strict_fast_lower, strict_fast_upper}`, `Pinball.scalar_smooth`, `Strong.Ordinal.{strong_lower, sharp}` |
| Theorem 5 | `Tangent.lean` | `Tangent.{clash, rank}` |
| Theorem 6 | `Fan.lean`, `PolyRank.lean` | `Polyhedral.list`, `Tangent.list_rank` |
| Theorem 7 | `Shells.lean`, `Scalar.lean`, `Linear.lean`, `ShellRank.lean`, `Results.lean` | `Shells.{scaled, chord, center, lower, root_rate, regular, linear_smooth, linear_rate, hinge_rate, poly_lower, dimensions}` |
| Theorem 8 | `Geometry.lean`, `Quadratic.lean`, `Envelope.lean`, `Interpolation.lean` | `Geometry.Window.smooth`, `Quadratic.Window.lift_floor`, `Envelope.Caps.interpolate`, `Interpolation.{Smooth.sharp, window_iff, iff_loss, pairwise}` |
| Theorem 9 | `Programs.lean`, `Interpolation.lean` | `Programs.{test_iff, calibration_iff, indirect_iff, rate_iff}`, `Interpolation.calibration_iff` |
| Theorem 10 | `Finite.lean` | `Finite.{finite_iff, finite_transfer}` |

---

## References

1. A. Agarwal and S. Agarwal. On consistent surrogate risk minimization and property elicitation. In *COLT*, PMLR 40:4–22, 2015. <https://proceedings.mlr.press/v40/Agarwal15.pdf>
2. H. Bao. Proper losses, moduli of convexity, and surrogate regret bounds. In *COLT*, PMLR 195:525–547, 2023. <https://proceedings.mlr.press/v195/bao23a/bao23a.pdf>
3. H. Bao, C. Scott, and M. Sugiyama. Calibrated surrogate losses for adversarially robust classification. In *COLT*, PMLR 125:408–451, 2020. <https://proceedings.mlr.press/v125/bao20a/bao20a.pdf>
4. Y. Cao, H. Bao, and B. An. Toward minimal-dimensional convex calibrated surrogate losses for classification with rejection. Manuscript, 2026. <https://www3.ntu.edu.sg/home/boan/papers/NeurIPS26_CwR.pdf>
5. Y. Cao, H. Bao, L. Feng, and B. An. Establishing linear surrogate regret bounds for convex smooth losses via convolutional Fenchel–Young losses. In *NeurIPS*, 38, 2025. <https://papers.neurips.cc/paper_files/paper/2025/file/2fbeed1dd7162f91804e7b9246e0c1a8-Paper-Conference.pdf>
6. M. Dudík, R. E. Schapire, and M. Telgarsky. Astral space: Convex analysis at infinity. arXiv:2205.03260, 2022. <https://arxiv.org/abs/2205.03260>
7. J. Finocchiaro, R. Frongillo, and B. Waggoner. Unifying lower bounds on prediction dimension of consistent convex surrogates. In *NeurIPS*, 34, 2021 (arXiv:2102.08218). <https://proceedings.neurips.cc/paper_files/paper/2021/file/b91a76b0b2fa7ce160212f53f3d2edba-Paper.pdf>
8. J. Finocchiaro, R. M. Frongillo, and B. Waggoner. An embedding framework for the design and analysis of consistent polyhedral surrogates. *JMLR*, 25(63):1–60, 2024. <https://jmlr.org/papers/volume25/22-0743/22-0743.pdf>
9. R. Frongillo and B. Waggoner. Surrogate regret bounds for polyhedral losses. In *NeurIPS*, 34, 2021. <https://proceedings.neurips.cc/paper_files/paper/2021/file/b4572f47b7c69e27b8e46646d9579e67-Paper.pdf>
10. D. Khurana, A. Thilagar, D. Kimpara, and R. Frongillo. Consistency conditions for differentiable surrogate losses. In *NeurIPS*, 38, 2025. <https://proceedings.neurips.cc/paper_files/paper/2025/file/c52d0836624a1f7c55cfc5aed8c501f4-Paper-Conference.pdf>
11. M. Mohri and Y. Zhong. Linear-core surrogates. In *ICML*, PMLR 306, 2026. <https://proceedings.mlr.press/v306/mohri26d.html>
12. E. Nueve, B. Waggoner, D. Kimpara, and J. Finocchiaro. Trading off consistency and dimensionality of convex surrogates for multiclass classification. In *NeurIPS*, 37, 2024. <https://proceedings.neurips.cc/paper_files/paper/2024/file/ba9e6976157ee25a10c2e9d95102590f-Paper-Conference.pdf>
13. F. Pedregosa, F. Bach, and A. Gramfort. On the consistency of ordinal regression methods. *JMLR*, 18(55):1–35, 2017. <https://jmlr.org/papers/volume18/15-495/15-495.pdf>
14. H. G. Ramaswamy and S. Agarwal. Convex calibration dimension for multiclass loss matrices. *JMLR*, 17(14):1–45, 2016. <https://www.jmlr.org/papers/volume17/14-316/14-316.pdf>
15. Seinari Research. Exact prediction dimension of convex surrogates. Companion paper and Lean 4 library (`ConvexReports`, `06-convex-surrogate-complexity`), December 2026.
16. A. B. Taylor, J. M. Hendrickx, and F. Glineur. Smooth strongly convex interpolation and exact worst-case performance of first-order methods. *Mathematical Programming*, 161(1–2):307–345, 2017 (arXiv:1502.05666). <https://arxiv.org/abs/1502.05666>
17. Y. Wang and C. D. Scott. Weston–Watkins hinge loss and ordered partitions. In *NeurIPS*, 33, 2020. <https://proceedings.neurips.cc/paper_files/paper/2020/file/e5e6851e7f7ffd3530e7389e183aa468-Paper.pdf>
18. Y. Wang and C. D. Scott. On classification-calibration of gamma-phi losses. In *COLT*, PMLR 195:4929–4951, 2023. <https://proceedings.mlr.press/v195/wang23c/wang23c.pdf>
19. Y. Wang and C. D. Scott. Unified binary and multiclass margin-based classification. *JMLR*, 25(143):1–51, 2024. <https://jmlr.org/papers/v25/23-1599.html>
