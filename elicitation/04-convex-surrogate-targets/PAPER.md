# Exact Convex Surrogate Dimensions for Tail Risk, Selective Prediction, and Pairwise Preference Learning

Seinari Research · December 2026 · [PDF](PAPER.pdf) · [Source](PAPER.tex)

# Abstract

Expected shortfall ($`\mathrm{CVaR}_\alpha`$) over all integrable real distributions can be learned with a convex surrogate loss on an open half-plane in $`\mathbb{R}^2`$, yet requiring a finite convex loss defined everywhere on $`\mathbb{R}^2`$ makes two coordinates impossible; three suffice. We determine the minimum *report* dimension $`d`$—the number of real coordinates a convex loss asks a model to predict before applying an unrestricted decoder—under both attained indirect elicitation (correctness at exact optima) and conditional calibration (guarantees for nearly optimal reports) across three settings: tail-risk estimation, multiclass selective prediction, and curved pairwise preference learning.

First, for $`\mathrm{CVaR}_\alpha`$ ($`\kappa=1`$) and positive combinations of $`\kappa \ge 1`$ expected shortfalls, exact dimension on arbitrary convex domains over all integrable laws $`\mathcal{P}_1`$ is $`\kappa+1`$ (attained on an open half-space), and on $`n`$ ordered components is $`\min(n-1,\kappa+1)`$. Requiring full-space finite losses on $`\mathbb{R}^d`$ separates support classes: a shared one-sided bound ($`Y \ge b_-`$ or $`Y \le b_+`$, even with an unbounded adverse tail) restores $`\kappa+1`$ on full $`\mathbb{R}^{\kappa+1}`$ (refuting $`\mathrm{elic}_{\mathrm{cvx}}(\mathrm{CVaR}_\alpha) \ge 3`$ on bounded and one-sided intervals), whereas over all integrable laws $`\kappa+2`$ coordinates suffice and for $`\mathrm{CVaR}_\alpha`$ no finite convex loss on $`\mathbb{R}^2`$ works even on finitely supported laws, pinning full-space dimension to $`3`$ (leaving the continuous full-support density subclass open). Second, for $`n`$-class selective prediction at rejection cost $`c = 1 - \tau \in (0,1)`$ with $`m\tau < 1 \le (m+1)\tau`$, the exact dimension is $`\min(n-1, 2m)`$ on every open step $`m\tau < 1 < (m+1)\tau`$ for both criteria and at every breakpoint $`\tau = 1/(m+1)`$ for attained elicitation (giving $`d=2`$ at $`c=1/2`$ for all $`n\ge 3`$ and refuting a recent prose impossibility claim), while on $`n=4`$ labels no decoder calibrates the $`2`$D fractional-arc loss (even though a separate $`2`$D calibrated surrogate exists for $`n=4`$). By contrast, top-$`k`$ prediction with abstention ($`2 \le k < n`$) costs $`n-1`$ for every $`c > 0`$. Third, on any connected balanced monotone comparison graph over $`n`$ items, picking the best item, pairwise ranking, and Best-of-$`N`$ ($`N \ge 2`$) all cost exactly $`n-1`$. Every theorem is machine-checked in Lean 4 (`--trust=0`, standard axioms).

# Introduction

Expected shortfall over all integrable real distributions can be learned with a convex loss on an open half-plane. Requiring a finite convex loss defined everywhere on the plane makes two coordinates impossible. Three suffice.

Why can a boundary wall around a report domain save an entire dimension? Across this series, a *report* is the vector $`u \in S \subseteq \mathbb{R}^d`$ that a convex surrogate loss $`L : \mathcal{Y}\times S \to \mathbb{R}`$ asks a model to predict, paired with an unrestricted decoder (link) $`\psi : S \to \mathcal{A}`$. We distinguish correctness at *exact conditional optima* (attained indirect elicitation) from guarantees for *nearly optimal reports* (conditional calibration); report dimension counts real coordinates alone and gives no runtime or sample-complexity bound. Our companion paper \[14\] establishes exact ranking dimensions and initial constructions for bounded-support $`\mathrm{CVaR}_\alpha`$ ($`d=2`$) and half-cost rejection ($`d=3`$); here we establish the sharper domain, support, cost, and curved-preference boundaries.

## Main Results and Reading Route

We lead with expected shortfall and its domain/support contrast (Section 3), then present the topological paired-sublevel proof mechanism (Section 4) that drives selective prediction and its half-cost boundary (Section 5) as well as curved pairwise preference learning (Section 6). Table [1](PAPER.pdf#page=2) places the three expected-shortfall regimes (Theorems [1](PAPER.pdf#page=4) and [2](PAPER.pdf#page=6)) at the top before listing multi-level spectral risk, selective prediction, and pairwise preference dimensions.

<div id="tab:summary">

| Problem & Target | Law Class / Report Domain | Exact Dimension $`d`$ | Result |
|:---|:---|:---|:---|
| Expected shortfall ($`\mathrm{CVaR}_\alpha`$) | All integrable laws $`\mathcal{P}_1`$, open half-plane $`\mathbb{R}{\times}(0,\infty)`$ | **2** | Thm. [1](PAPER.pdf#page=4)(a) |
| Expected shortfall ($`\mathrm{CVaR}_\alpha`$) | All $`\mathcal{P}_1`$ (finitely supported), full plane $`\mathbb{R}^2`$/$`\mathbb{R}^3`$ | **3** (no loss on $`\mathbb{R}^2`$) | Thm. [2](PAPER.pdf#page=6) |
| Expected shortfall ($`\mathrm{CVaR}_\alpha`$) | Shared one-sided bound ($`Y{\ge}b_-`$ or $`Y{\le}b_+`$), full $`\mathbb{R}^2`$ | **2** | Thm. [1](PAPER.pdf#page=4)(c) |
| Spectral risk ($`\kappa{\ge}1`$ levels) | All $`\mathcal{P}_1`$, open half-space / one-sided bound on $`\mathbb{R}^{\kappa+1}`$ | $`\kappa + 1`$ | Thm. [1](PAPER.pdf#page=4)(a,c) |
| Spectral risk ($`\kappa{\ge}1`$ levels) | $`n`$ ordered components, $`\mathbb{R}^d`$ | $`\min(n-1, \kappa+1)`$ | Thm. [1](PAPER.pdf#page=4)(b) |
| Spectral risk ($`\kappa{\ge}2`$ levels) | All $`\mathcal{P}_1`$, full $`\mathbb{R}^d`$ | $`\in [\kappa+1,\kappa+2]`$ (open) | Thm. [1](PAPER.pdf#page=4)(d) |
| Selective pred. ($`c{=}1{-}\tau`$) | Open steps $`m\tau < 1 < (m+1)\tau`$ | $`\min(n-1, 2m)`$ (elicit & cal.) | Thm. [5](PAPER.pdf#page=9)(a) |
| Selective pred. ($`c{=}1{-}\tau`$) | Breakpoints $`\tau = 1/(m+1)`$ | $`\min(n-1,2m)`$ (elicit; **2** at $`c{=}1/2`$, $`n{\ge}3`$) | Thm. [5](PAPER.pdf#page=9)(b) |
| Fractional-arc loss ($`c{=}1/2`$) | $`n = 4`$ labels | Elicits in $`2`$D; **no link calibrates** | Prop. [4](PAPER.pdf#page=9) |
| Top-$`k`$ abstain ($`2{\le}k{<}n`$) | Every cost $`c > 0`$ ($`\tau < 1`$) | $`n - 1`$ | Thm. [6](PAPER.pdf#page=11) |
| Curved design on $`V`$ | Identifiable; diffs. span $`V^*`$ | $`\dim V`$ (impossible if non-ident.) | Thm. [7](PAPER.pdf#page=12) |
| Connected graph ($`n`$ items) | Policy, ranking, Best-of-$`N`$ ($`N{\ge}2`$) | $`n - 1`$ | Cor. [8](PAPER.pdf#page=12) |

Exact convex surrogate dimensions proved in this paper, opening with the shared expected-shortfall display of Theorems [1](PAPER.pdf#page=4) and [2](PAPER.pdf#page=6) before multi-level spectral risk, selective prediction, and pairwise preferences. Lower bounds hold against both attained indirect elicitation and conditional calibration on arbitrary convex domains unless full $`\mathbb{R}^d`$ is specified.

</div>

## Positioning Against Prior Art

#### CVaR conjecture \[5\].

Our results split the conjecture along domain and support lines. On any common bounded interval or one-sided half-line—including a half-line $`Y \le b_+`$ with an unbounded adverse tail—two full-space coordinates suffice (Theorem [1](PAPER.pdf#page=4)(c)), refuting $`\mathrm{elic}_{\mathrm{cvx}}(\mathrm{CVaR}_\alpha) \ge 3`$ on bounded-from-one-side common-interval families in \[5, Corollary 4; preprint Corollary 19\]. On all integrable laws, two coordinates suffice on an open half-space (Theorem [1](PAPER.pdf#page=4)(a)), whereas on full $`\mathbb{R}^2`$ no finite convex loss succeeds on finitely supported laws (Theorem [2](PAPER.pdf#page=6)), pinning the full-space dimension on $`\mathcal{P}_1`$ to $`3`$. Because Theorem [2](PAPER.pdf#page=6) tests finitely supported atomic laws, the restricted subclass of continuous Lebesgue densities supported on all of $`\mathbb{R}`$ is open. The bounded-below single-knot construction builds on the perspective transform in our companion paper \[14\]; the shared-scale $`\kappa`$-knot generalization, the upper-endpoint exponential construction, the half-space universal loss, the learned-baseline loss, and the $`\mathbb{R}^2`$ impossibility are proved here.

#### Selective prediction at $`c \in (0,1)`$ and $`c = 1/2`$ \[1\].

Cao, Bao, and An \[1, Corollary 15\] established exact calibration dimension $`2`$ on the first open step $`c \in (0, 1/2)`$ ($`m=1`$). Theorem [5](PAPER.pdf#page=9)(a) extends this to the complete staircase $`\min(n-1, 2m)`$ across all $`c \in (0, 1)`$ via the topological Radon obstruction and an $`m`$-grid quantile probe. At $`c = 1/2`$, Cao, Bao, and An \[1, Theorem 16\] ruled out $`2`$D convex elicitation of their specific intermediate property $`\tilde{\Gamma}`$, and asserted in §6.1 (p. 8) that combining Theorem 16 with \[4, Proposition 20\] precludes eliciting Chow’s rule in dimension $`\le 2`$. Theorem [5](PAPER.pdf#page=9)(b) refutes that prose claim for every $`n \ge 3`$ via an explicit $`2`$D finite convex loss eliciting Chow’s rule at $`c = 1/2`$. Proposition [4](PAPER.pdf#page=9) proves no decoder calibrates this $`2`$D fractional-arc loss on $`n=4`$ labels. Together with the $`4`$D calibrated loss of \[1, Theorem 19\] (and a $`3`$D calibrated polyhedral probe in our companion paper \[14\]), the calibration dimension at $`c = 1/2`$ for $`n \ge 5`$ is open in $`\{2, 3\}`$ (and in $`\{2, 3, 4\}`$ from published bounds alone).

#### Top-$`k`$ with abstention and RLHF preferences.

Top-$`k`$ consistency without abstention \[16, 15\] achieves dimension $`n-1`$ via ties at the uniform law, while structured abstention on binary vectors was studied via the Lovász hinge \[3\]; adding multiclass abstention at small cost $`c < 1 - k/n`$ destroys the uniform tie, yet Theorem [6](PAPER.pdf#page=11) restores exact dimension $`n-1`$ for every $`c > 0`$ via an interior spike tie. For RLHF, prior analyses \[17, 10\] measure sample complexity or alignment bits; Theorem [7](PAPER.pdf#page=12) and Corollary [8](PAPER.pdf#page=12) measure the prompt-conditional convex surrogate report dimension. One scalar per *prompt* fails for $`n \ge 3`$ responses; a per-response scalar reward model outputs $`n`$ scores, supplying the $`n-1`$ centered coordinates required.

# Problem Setup and Criteria

Fix an observation space $`\mathcal{Y}`$ (either a finite set of size $`n`$ or $`\mathbb{R}`$), an index set $`\mathcal{I}`$, and a family of observation laws $`\{P_i\}_{i \in \mathcal{I}}`$. For finite $`\mathcal{Y}`$, each $`P_i \in \mathbb{R}_+^{\mathcal{Y}}`$ is a nonnegative mass vector (positive rescaling preserves minimizers and strict excess gaps); the probability simplex is $`\Delta_{\mathcal{Y}} = \{p \in \mathbb{R}_+^{\mathcal{Y}} : \sum_{y \in \mathcal{Y}} p_y = 1\}`$. For $`\mathcal{Y}= \mathbb{R}`$, let $`\mathcal{P}_1`$ denote the class of all Borel probability measures on $`\mathbb{R}`$ with finite first moment ($`\int_{\mathbb{R}} |y|\,d\mu(y) < \infty`$).

A *convex surrogate* on a nonempty convex report domain $`S \subseteq \mathbb{R}^d`$ is a function $`L : \mathcal{Y}\times S \to \mathbb{R}`$ such that $`u \mapsto L(y, u)`$ is convex on $`S`$ for every $`y \in \mathcal{Y}`$. When $`\mathcal{Y}= \mathbb{R}`$, we require $`y \mapsto L(y, u)`$ to be $`\mu`$-integrable for every $`\mu`$ in the law class $`\mathcal{C}\subseteq \mathcal{P}_1`$ and every $`u \in S`$. The conditional surrogate risk is $`R_P(u) = \sum_{y \in \mathcal{Y}} P(y) L(y, u)`$ for finite $`\mathcal{Y}`$ and $`R_\mu(u) = \mathbb{E}_{Y \sim \mu}[L(Y, u)]`$ for $`\mathcal{Y}= \mathbb{R}`$. A *link* (decoder) is an arbitrary map $`\psi : S \to \mathcal{A}`$ (for decision targets $`G_i \subseteq \mathcal{A}`$) or $`\psi : S \to \mathbb{R}`$ (for real-valued targets $`v : \mathcal{C}\to \mathbb{R}`$), fixed across all laws.

<div class="definition">

**Definition 1** (Indirect elicitation and conditional calibration). Fix a surrogate $`(S, L, \psi)`$.

1.  *Attained indirect elicitation:* for every $`i \in \mathcal{I}`$, $`\arg\min_{u \in S} R_{P_i}(u)`$ is nonempty, and every minimizer $`u^*`$ satisfies $`\psi(u^*) \in G_i`$ (or $`\psi(u^*) = v(P_i)`$ in the real-valued case).

2.  *Conditional calibration:* for every $`i \in \mathcal{I}`$, $`\inf_{u \in S} R_{P_i}(u) > -\infty`$, and:

    - *(Discrete target)* there exist $`u_0 \in S`$ and $`\delta > 0`$ such that $`R_{P_i}(u_0) + \delta \le R_{P_i}(u)`$ for all $`u \in S`$ with $`\psi(u) \notin G_i`$.

    - *(Real-valued target)* for every $`\varepsilon > 0`$, there exist $`u_0 \in S`$ and $`\delta > 0`$ such that $`R_{P_i}(u_0) + \delta \le R_{P_i}(u)`$ for all $`u \in S`$ with $`|\psi(u) - v(P_i)| \ge \varepsilon`$.

</div>

Calibration does not require minimizer attainment: a competitor may approach its infimum at infinity or at the boundary of $`S`$. Unless stated otherwise, every lower bound rules out *both* criteria on *arbitrary* nonempty convex domains $`S \subseteq \mathbb{R}^d`$, while every upper bound constructs a single finite convex loss on all of $`\mathbb{R}^d`$ satisfying *both* criteria (except Theorem [1](PAPER.pdf#page=4)(a) on an open half-space and Theorem [5](PAPER.pdf#page=9)(b) for attained elicitation at breakpoints). Dimensions count real coordinates of one shared report per law, not model parameters, sample size, or decoder runtime.

# Expected Shortfall and Spectral Risk Measures

Following Rockafellar and Uryasev \[13\] and Finocchiaro, Frongillo, and Waggoner \[5, Eq. (3); preprint Eq. (4)\], define for $`\alpha \in (0, 1)`$ and $`\mu \in \mathcal{P}_1`$,
``` math
\mathrm{CVaR}_\alpha(\mu) = g_\alpha(\mu) = \inf_{q \in \mathbb{R}} \bigl\{ \alpha^{-1} \mathbb{E}_\mu[(q - Y)_+] - q \bigr\}, \qquad g(\mu) = \sum_{j=1}^\kappa w_j g_{\alpha_j}(\mu),
```
where $`\kappa \ge 1`$, $`0 < \alpha_1 < \dots < \alpha_\kappa < 1`$, and $`w_1, \dots, w_\kappa > 0`$. Negating $`Y`$ recovers upper-loss-tail $`\mathrm{CVaR}_\alpha`$. No continuity, unique-quantile, or second-moment hypotheses are imposed.

## Exact Dimensions Across Domains, Mixtures, and Support Bounds

Set $`F_y(x, t) = \sum_{j=1}^\kappa w_j \{\alpha_j^{-1}(x_j - t y)_+ - x_j\}`$ for $`(x, t) \in \mathbb{R}^\kappa \times \mathbb{R}`$. For any $`t > 0`$ and $`\mu \in \mathcal{P}_1`$, $`\min_{x \in \mathbb{R}^\kappa} \mathbb{E}_\mu[F_Y(x, t)] = t\,g(\mu)`$, attained at $`x = t q^*`$ for any optimal quantile vector $`q^*`$. By convexity of $`F_y`$ on $`\mathbb{R}^{\kappa+1}`$, evaluating at $`(1-\theta)(x, t) + \theta(q^*, 1)`$ for $`\theta \in (0, 1)`$ close enough to $`1`$ that $`(1-\theta)t + \theta > 0`$, applying the positive-scale bound, subtracting $`\theta g(\mu)`$, and dividing by $`1-\theta`$ shows that the lower bound $`\mathbb{E}_\mu[F_Y(x, t)] \ge t\,g(\mu)`$ holds for *all* $`t \in \mathbb{R}`$, including $`t \le 0`$.

<div id="thm:risk" class="theorem">

**Theorem 1** (Exact spectral risk dimensions across domains and support regimes). *Let $`g = \sum_{j=1}^\kappa w_j g_{\alpha_j}`$ with $`\kappa \ge 1`$, $`0 < \alpha_1 < \dots < \alpha_\kappa < 1`$, and $`w_j > 0`$.*

1.  **Convex domains on $`\mathcal{P}_1`$.* Allowing arbitrary convex report domains $`S \subseteq \mathbb{R}^d`$, the exact convex surrogate dimension of $`g`$ on $`\mathcal{P}_1`$ is $`\kappa + 1`$, attained on the open half-space $`S = \mathbb{R}^\kappa \times (0, \infty)`$ by
    ``` math
    L_{\mathrm{half}}(y; x, t) = F_y(x, t) + \tfrac12 t^2 - \log t, \qquad \psi_{\mathrm{half}}(x, t) = t^{-1} - t.
    ```*

2.  **Ordered mixtures and discrete outcomes.* Let $`M_1, \dots, M_n \in \mathcal{P}_1`$ ($`n \ge 1`$) be integrable components separated by cuts $`c_1 < \dots < c_{n-1}`$ satisfying $`M_i((-\infty, c_r)) = 1`$ ($`i \le r`$) and $`M_i((c_r, \infty)) = 1`$ ($`i > r`$), which forces strictly increasing means and includes $`n`$ distinct real atoms. Observing the component index $`i`$ as $`p`$ varies over $`\Delta_n`$, the exact full-space convex dimension of $`p \mapsto g(\sum_{i=1}^n p_i M_i)`$ is $`\min(n-1, \kappa+1)`$.*

3.  **Full $`\mathbb{R}^{\kappa+1}`$ under one-sided support bounds.* Let $`\mathcal{C}\subseteq \mathcal{P}_1`$. If either (i) $`g(\mu) < B`$ uniformly on $`\mathcal{C}`$ (e.g., $`Y \ge b_-`$ a.s.), or (ii) $`Y \le b_+`$ a.s. on $`\mathcal{C}`$ (leaving the adverse tail and $`g`$ unbounded above), then $`g`$ is both elicited and calibrated on $`\mathcal{C}`$ by a finite convex loss on all of $`\mathbb{R}^{\kappa+1}`$:
    ``` math
    \begin{aligned}
    L_{\mathrm{lo}}(y; x, t) &= F_y(x, t) + \tfrac12(t - B)^2, & \psi_{\mathrm{lo}}(x, t) &= B - t, \\
    L_{\mathrm{hi}}(y; x, u) &= \sum_{j=1}^\kappa w_j \bigl\{\alpha_j^{-1}\bigl(x_j + (b_+ - y)_+ e^u\bigr)_+ - x_j\bigr\} + \tfrac12 u^2, & \psi_{\mathrm{hi}}(x, u) &= -u e^{-u} - B_+,
    \end{aligned}
    ```
    where $`B_+ = b_+ \sum_{j=1}^\kappa w_j`$.*

4.  **Full $`\mathbb{R}^{\kappa+2}`$ on $`\mathcal{P}_1`$.* With learned baseline $`M_y = 1 + F_y(0, 1)`$, the finite convex loss on $`\mathbb{R}^{\kappa+2}`$
    ``` math
    L_{\mathrm{base}}(y; x, t, r) = 2\bigl[F_y(x, t) + \tfrac12(t^2 + r^2) - (t + r) M_y\bigr], \qquad \psi_{\mathrm{base}}(x, t, r) = r - t,
    ```
    both elicits and calibrates $`g`$ on all of $`\mathcal{P}_1`$.*

</div>

<div class="proof">

*Proof.* *Upper bounds.* For (a), minimizing over $`x`$ on $`t > 0`$ gives $`\phi(t) = t g(\mu) + \tfrac12 t^2 - \log t`$, minimized uniquely at $`t_* = (\sqrt{g(\mu)^2 + 4} - g(\mu))/2 > 0`$ with $`t_*^{-1} - t_* = g(\mu)`$. By $`-\log(t/t_*) \ge 1 - t/t_*`$, excess risk is at least $`\tfrac12(t - t_*)^2`$; continuity of $`t \mapsto t^{-1} - t`$ at $`t_*`$ gives attainment and calibration.

For (c)(i), $`\mathbb{E}_\mu[F_Y(x, t)] \ge t g(\mu)`$ for all $`t \in \mathbb{R}`$ and $`t_* = B - g(\mu) > 0`$ yield excess risk at least $`\tfrac12(t - t_*)^2 = \tfrac12(\psi_{\mathrm{lo}}(x, t) - g(\mu))^2`$; if $`Y \ge b_-`$ a.s., evaluating at $`q = b_-`$ gives $`g(\mu) \le -b_- \sum_j w_j < 1 - b_- \sum_j w_j =: B`$. For (c)(ii), nonnegativity of $`(b_+ - y)_+`$ makes $`L_{\mathrm{hi}}(y; \cdot)`$ convex and continuous on $`\mathbb{R}^{\kappa+1}`$. For $`y \le b_+`$, $`L_{\mathrm{hi}}(y; x, u) = F_y(x + b_+ e^u \mathbf{1}, e^u) + B_+ e^u + \tfrac12 u^2`$. Setting $`G = g(\mu) + B_+ \ge 0`$, minimizing over $`x`$ yields $`G e^u + \tfrac12 u^2`$, whose derivative $`u + G e^u`$ vanishes at a unique $`u_* \in [-G, 0]`$ with $`-u_* e^{-u_*} - B_+ = g(\mu)`$. Using $`e^u \ge e^{u_*}(1 + u - u_*)`$ gives excess risk at least $`\tfrac12(u - u_*)^2`$, yielding attainment and calibration.

For (d), set $`M = \mathbb{E}_\mu[M_Y] = 1 + \mathbb{E}_\mu[F_Y(0, 1)] > g(\mu)`$ and $`t_* = M - g(\mu) > 0`$. Expanding squares around $`((t_* q^*, t_*), M)`$ gives excess risk at least $`(t - t_*)^2 + (r - M)^2 \ge \tfrac12((r - t) - g(\mu))^2`$. For (b), finiteness of the component family bounds $`g`$ above (giving $`\kappa + 1`$ by (c)(i)), while squared-loss estimation of $`p \in \Delta_n`$ followed by the continuous decoder $`p \mapsto \sum_{j=1}^\kappa w_j \min_{q_j \in K_j} \sum_{i=1}^n p_i \mathbb{E}_{M_i}[\alpha_j^{-1}(q_j - Y)_+ - q_j]`$ over uniform compact quantile intervals $`K_j`$ (derived from uniform component first-moment bounds) gives $`n - 1`$.

*Lower bounds for (a) and (b).* Fix $`p \in \operatorname{relint}(\Delta_n)`$. By the supporting-flat theorem for finite-alphabet convex surrogates \[11, 5\] (holding for calibration by applying compatibility at tolerance $`|v_1 - v_2|/2`$ to any purportedly distinct values on a balancing flat), there is a subspace of $`\{\delta \in \mathbb{R}^n : \sum_i \delta_i = 0\}`$ of codimension at most $`d`$ (dimension at least $`n-1-d`$) along which $`p' \mapsto g(\sum_i p'_i M_i)`$ is constant near $`p`$. Constancy along $`p \pm t\delta`$ keeps every quantile vector $`q^*`$ optimal at $`p`$ optimal at both endpoints, hence each $`q^*_j`$ optimal individually. When $`q^*_j`$ equals an atom-free separating cut $`c_r`$, differentiation under the integral fixes $`\sum_{i \le r} p'_i = \alpha_j`$, freezing $`\sum_{i \le r} \delta_i = 0`$.

- If $`n - 1 \le \kappa`$, set the $`n-1`$ cumulative prefix masses of $`p`$ to $`\alpha_1, \dots, \alpha_{n-1}`$. Every prefix sum of $`\delta`$ is zero, so $`\delta = 0`$ and $`d \ge n - 1`$.

- If $`n \ge \kappa + 2`$, restrict to $`\kappa + 2`$ components with prefix masses $`\alpha_1/2, \alpha_1, \dots, \alpha_\kappa`$. All prefix sums except $`\delta_1`$ vanish, leaving $`\delta_2 = -\delta_1`$ and $`\delta_i = 0`$ ($`i \ge 3`$). Both $`M_1`$ and $`M_2`$ lie below every optimal cut $`c_2, \dots, c_{\kappa+1}`$, changing expected hinge cost by $`-\delta_1(\mathbb{E}M_1 - \mathbb{E}M_2)\sum_{j=1}^\kappa w_j/\alpha_j \ne 0`$ unless $`\delta_1 = 0`$, giving $`d \ge \kappa + 1`$.

Finally, restricting any real-draw surrogate $`(S, L, \psi)`$ on $`\mathcal{P}_1`$ to mixtures of $`\kappa + 2`$ real atoms via $`L_{\mathrm{comp}}(i, u) = \mathbb{E}_{M_i}[L(Y, u)]`$ preserves convexity and conditional risk (without attainment), yielding $`d \ge \kappa + 1`$. ◻

</div>

## Full-Plane Impossibility for Expected Shortfall

A reader may naturally ask why one cannot simply reparameterize the open half-plane $`\mathbb{R}\times (0, \infty)`$ as the full plane $`\mathbb{R}^2`$ (for example via $`(x, u) \mapsto (x, e^u)`$) and inherit Theorem [1](PAPER.pdf#page=4)(a) in two coordinates. Such a nonlinear change of coordinates need not preserve convexity of $`u \mapsto L(y; x, t)`$ simultaneously for every outcome $`y \in \mathbb{R}`$: in Theorem [1](PAPER.pdf#page=4)(c)(ii), replacing $`t`$ by $`e^u`$ preserves convexity only because a shared upper bound $`Y \le b_+`$ keeps the coefficient $`(b_+ - y)_+`$ nonnegative. Without support bounds, the half-space boundary $`t = 0`$ acts as a wall converting a perspective scale into a value readout. On all of $`\mathbb{R}^2`$, varying the quantile cut $`q`$ at fixed low-tail mean $`\mu_- < q`$ pushes optimal reports along a ray in $`\mathbb{R}^2`$; full-plane convexity restricts all such rays across $`\mu_-`$ to at most two directions, pinning one direction on an unbounded-below set of means, forcing the transverse coordinate into a compact interval, and producing an affine minorant whose slope diverges as $`\mu_- \to -\infty`$. Crucially, this lower bound already uses *finitely supported* distributions (three-point atomic laws) and leaves the *continuous full-support density subclass* on full $`\mathbb{R}^2`$ open.

<div id="thm:plane" class="theorem">

**Theorem 2** (Exact full-space dimension of $`\mathrm{CVaR}_\alpha`$). *Fix $`\alpha \in (0, 1)`$. No finite convex loss $`L : \mathbb{R}\times \mathbb{R}^d \to \mathbb{R}`$ with $`d \le 2`$ and link $`\psi : \mathbb{R}^d \to \mathbb{R}`$ either indirectly elicits or calibrates $`\mathrm{CVaR}_\alpha`$ on all finitely supported Borel probability laws (hence on $`\mathcal{P}_1`$). Combined with Theorem [1](PAPER.pdf#page=4)(d), the exact full-space convex surrogate dimension of $`\mathrm{CVaR}_\alpha`$ on $`\mathcal{P}_1`$ is $`3`$.*

</div>

<div class="proof">

*Proof.* Precomposing with a linear surjection $`\mathbb{R}^2 \to \mathbb{R}^d`$ reduces to $`d = 2`$. Assume $`(L, \psi)`$ on $`\mathbb{R}^2`$ elicits or calibrates $`\mathrm{CVaR}_\alpha`$ on all finitely supported laws. Each Dirac mass $`\delta_y`$ has finite infimum, so every $`L(y, \cdot)`$ is bounded below and finite convex, hence continuous on $`\mathbb{R}^2`$.

*Step 1 (Global contact charts).* For $`\mu_- < q`$, define $`\sigma_{\mu_-, q} : \mathbb{R}\to \mathbb{R}^2`$ by $`\sigma_{\mu_-, q}(y) = (1-\alpha,\, y - \mu_-)`$ for $`y < q`$ and $`(-\alpha, 0)`$ for $`y \ge q`$. On any finite support $`\{y_i\}`$ avoiding $`q`$, a probability vector $`p`$ satisfies $`\sum_i p_i \sigma_{\mu_-, q}(y_i) = (0, 0)`$ iff $`\sum_{y_i < q} p_i = \alpha`$ and $`\mathrm{CVaR}_\alpha(\sum_i p_i \delta_{y_i}) = -\mu_-`$ with optimal pinball knot $`q`$. At any strictly positive such $`p`$ with at least two distinct outcomes below $`q`$, Hahn–Banach separation provides a supporting affine panel $`w \mapsto \beta_i + \xi_i(w) \le L(y_i, w)`$ balanced at $`p`$ ($`\sum_i p_i \xi_i = 0`$) and matching $`\inf R_p`$. Exactness along small zero-sum weight chords in the kernel of the price map $`x \mapsto \sum_i x_i \xi_i \in (\mathbb{R}^2)^*`$ keeps $`\sum_i x_i \sigma_{\mu_-, q}(y_i) = 0`$; since $`p`$ ($`\sum_i p_i = 1`$) lies in both kernels, the inclusion extends to all weight vectors $`x`$. Because $`\dim(\mathbb{R}^2)^* = 2`$ and $`x \mapsto \sum_i x_i \sigma_{\mu_-, q}(y_i)`$ maps onto $`\mathbb{R}^2`$ (as at least two distinct $`y_i < q`$ and at least one $`y_i > q`$ occur), the price map factors as $`\xi_i = \langle \sigma_{\mu_-, q}(y_i), (\varphi_1, \varphi_2) \rangle`$ with linearly independent $`\varphi_1, \varphi_2 \in (\mathbb{R}^2)^*`$ (so the price map is surjective onto $`(\mathbb{R}^2)^*`$), where $`\langle (a_1, a_2), (\varphi_1, \varphi_2) \rangle := a_1 \varphi_1 + a_2 \varphi_2`$. For any $`f \in (\mathbb{R}^2)^*`$, picking $`x`$ with $`\sum_i x_i \xi_i = f`$ and setting $`z = x + c p \ge 0`$ (leaving $`\sum_i z_i \xi_i = f`$ by balance) with $`z \le M p`$ and lower floors $`L(y_i, \cdot) \ge b_i`$ bounds $`f(w)`$ above on every sublevel $`\{w : R_p(w) \le r\}`$. Hence sublevels are compact, so $`R_p`$ attains its minimum at a point $`u \in \mathbb{R}^2`$ touching every affine minorant $`\beta_i + \xi_i(u) = L(y_i, u)`$:
``` math
\label{eq:touch}
L(y, w) \ge L(y, u) + \bigl\langle \sigma_{\mu_-, q}(y), (\varphi_1, \varphi_2) \bigr\rangle(w - u) \qquad \forall w \in \mathbb{R}^2
```
on that support. Fixing one three-point test law uniformly bounds $`(u, \varphi_1, \varphi_2)`$; finite intersection on a compact set yields a *global chart* $`z = (u, \varphi_1, \varphi_2)`$ satisfying [1](PAPER.pdf#page=6) for *every* $`y \ne q`$, with $`\varphi_1, \varphi_2`$ linearly independent.

*Step 2 (Mesh invariance and baselines).* For any finitely supported low transfer $`d`$ supported on $`(-\infty, q)`$ with $`\sum d_i = \sum d_i y_i = 0`$ (or high transfer on $`(q, \infty)`$ with $`\sum d_i = 0`$), comparing global charts along an $`N`$-step uniform interpolation $`P_{j/N} = (1-j/N)P_0 + (j/N)P_1`$ perturbed by $`\pm \varepsilon d`$ telescopes to $`2\varepsilon(R_d(u_0) - R_d(u_1)) \le \frac{1}{N}(R_{P_1-P_0}(u_0) - R_{P_1-P_0}(u_1))`$. Letting $`N \to \infty`$ shows $`R_d(u)`$ is chart-independent. Fixing reference baselines $`\ell(y), h(y)`$ yields coefficients $`A(z), B_0(z), C_0(z) \in \mathbb{R}`$ for every global chart $`z`$ at $`(\mu_-, q)`$ such that
``` math
\label{eq:baselines}
L(y, u) = \ell(y) + A(z)\,y + B_0(z) \quad (y < q), \qquad L(y, u) = h(y) + C_0(z) \quad (y > q).
```

*Step 3 (Concave value curve and cutoff growth).* Comparing charts on three-point laws shows $`V(\mu_-) := A(z)\mu_- + B_0(z) + \frac{1-\alpha}{\alpha} C_0(z)`$ depends solely on $`\mu_-`$ and is strictly concave, with every $`A(z)`$ a supergradient of $`V`$ at $`\mu_-`$ ($`V(\mu'_-) \le V(\mu_-) + A(z)(\mu'_- - \mu_-)`$). Outside a countable set of kinks (leaving a dense set of *generic* means), $`A(z) = A_0(\mu_-)`$ is independent of $`q`$ and strictly decreasing in $`\mu_-`$. Writing $`K = h - \ell`$, comparing cutoffs $`q_1 < y < q_2`$ via optimality and [2](PAPER.pdf#page=6) brackets $`B_0(z) - C_0(z)`$ by $`K(y) - A_0(\mu_-)y`$, so $`y \mapsto K(y) - A_0(\mu_-)y`$ is nondecreasing on $`(\mu_-, \infty)`$. Hence: (i) $`A_0(\mu_-) \le K(1) - K(0)`$ for all generic $`\mu_- < 0`$; and (ii) for each generic $`\mu_-`$, picking a lower generic mean $`\mu_1 < \mu_-`$ (so $`A_0(\mu_1) > A_0(\mu_-)`$) and applying monotonicity of $`K(y) - A_0(\mu_1)y`$ on the trisection points of $`(q_1, q_2)`$ yields $`(B_0(z_2) - C_0(z_2)) - (B_0(z_1) - C_0(z_1)) \ge \tfrac13(A_0(\mu_1) - A_0(\mu_-))(q_2 - q_1)`$, which by constancy of $`V(\mu_-)`$ in $`q`$ gives $`B_0(z_2) - B_0(z_1) \ge \delta(q_2 - q_1)`$ for $`\mu_- < q_1 < q_2`$ with $`\delta = \tfrac{1-\alpha}{3}(A_0(\mu_1) - A_0(\mu_-)) > 0`$.

*Step 4 (Rays and two-direction rigidity).* At any generic $`\mu_-`$, cutoffs $`\mu_- < q_1 < q_2`$ share an optimal three-point law, forcing equality in [1](PAPER.pdf#page=6) and placing $`u(z)`$ on a single ray $`u(z_2) - u(z_1) = (B_0(z_2) - B_0(z_1)) v(\mu_-)`$ where $`(1-\alpha)\varphi_1(v(\mu_-)) = 1`$ and $`\varphi_2(v(\mu_-)) = 0`$. Since $`B_0(z) \to +\infty`$ as $`q \to \infty`$, any supporting slope $`\xi \in (\mathbb{R}^2)^*`$ of any $`L(y, \cdot)`$ satisfies $`\xi(v(\mu_-)) \le 1`$. Applying this to low slopes $`(1-\alpha)\varphi_1^{(n)} + (y - n)\varphi_2^{(n)}`$ (valid for all $`y < q`$) at $`y = n`$ yields $`(1-\alpha)\varphi_1^{(n)}(v(\mu_-)) \le 1`$, and letting $`y \to -\infty`$ forces $`\varphi_2^{(n)}(v(\mu_-)) \ge 0`$ for all generic $`\mu_-, n`$, alongside $`\varphi_2^{(n)}(v(n)) = 0`$, $`\varphi_2^{(n)} \ne 0`$, and $`(1-\alpha)\varphi_1^{(n)}(v(n)) = 1`$. In $`\mathbb{R}^2`$, at most two distinct vectors $`v`$ can satisfy this system: $`(1-\alpha)\varphi_1^{(i)}(v_j) \le 1`$ with equality at $`j=i`$ ensures each $`v_i \ne 0`$ and forbids two distinct vectors on the same positive ray. Any three nonzero vectors in $`\mathbb{R}^2`$ satisfy a nontrivial relation $`c_1 v_1 + c_2 v_2 + c_3 v_3 = 0`$; since no two lie on the same positive ray, negating if needed yields an index $`i`$ with $`c_j, c_k > 0`$ for the other two indices and $`v_j, v_k \notin \mathbb{R}v_i`$. Because $`\ker \varphi_2^{(i)} = \mathbb{R}v_i`$, applying $`\varphi_2^{(i)}`$ gives $`c_j \varphi_2^{(i)}(v_j) + c_k \varphi_2^{(i)}(v_k) = 0`$ with nonzero terms, contradicting $`\varphi_2^{(i)}(v_j), \varphi_2^{(i)}(v_k) \ge 0`$. Thus one fixed vector $`v \in \mathbb{R}^2`$ occurs on an unbounded-below set $`S_v`$ of generic means.

*Step 5 (Transverse slice contradiction).* Decompose $`\mathbb{R}^2 = \mathbb{R}v \oplus \mathbb{R}e`$, writing $`u(z) = (x_0(\mu_-) + B_0(z)) v + \theta(\mu_-) e`$ for $`\mu_- \in S_v`$. Convexity of $`t \mapsto L(y, tv + \theta(\mu_-)e) - t`$ along the ray and equality at arbitrarily large $`B_0(z)`$ force
``` math
L\bigl(y, tv + \theta(\mu_-)e\bigr) - t = \ell(y) + A_0(\mu_-)\,y - x_0(\mu_-) \qquad \forall t \ge T(\mu_-, y).
```
Convexity across any three transverse slices at large $`t`$ forces $`(A_0(\mu_2) - (1-\lambda)A_0(\mu_1) - \lambda A_0(\mu_3))y`$ to stay bounded above for all $`y \in \mathbb{R}`$, hence vanish. Because $`A_0`$ is strictly decreasing on $`S_v`$, $`\theta`$ is injective on $`S_v`$ and $`A_0(\mu_-) = \gamma \theta(\mu_-) + \beta`$ with $`\gamma \ne 0`$. Fix $`\mu_{\mathrm{hi}} \in S_v`$ with $`\mu_{\mathrm{hi}} < 0`$. By Step 3, $`A_0(\mu_{\mathrm{hi}}) < A_0(\mu_-) \le K(1) - K(0)`$ for all $`\mu_- < \mu_{\mathrm{hi}}`$ in $`S_v`$, so $`|\theta(\mu_-)| \le \Lambda`$ for a uniform constant $`\Lambda`$.

At cutoff $`q = 1`$, comparing [1](PAPER.pdf#page=6) against charts at $`\mu_{\mathrm{hi}}`$ and a lower $`\mu_{\mathrm{lo}} < \mu_-`$ in $`S_v`$ as $`y \to -\infty`$ pins $`\varphi_2(e) = \gamma`$. Combining $`\alpha`$ times [1](PAPER.pdf#page=6) at $`y = 0`$ with $`1-\alpha`$ times [1](PAPER.pdf#page=6) at $`y = 2`$, evaluated at $`w = s e`$, cancels $`\varphi_1`$ and $`v`$ identically:
``` math
\Phi(s) := \alpha L(0, s e) + (1-\alpha) L(2, s e) \ge D(\mu_-) + (-\alpha \mu_- \gamma)\bigl(s - \theta(\mu_-)\bigr),
```
where $`D(\mu_-) = \alpha \ell(0) + (1-\alpha) h(2) + \alpha(V(\mu_-) - \mu_- A_0(\mu_-))`$. Strict concavity of $`V`$, $`A_0(\mu_{\mathrm{hi}}) < A_0(\mu_-)`$, and $`\mu_{\mathrm{hi}} < 0`$ give $`D(\mu_-) > D(\mu_{\mathrm{hi}})`$. Setting $`s_* = \operatorname{sgn}(\gamma)(\Lambda + 1)`$ yields $`\Phi(s_*) \ge D(\mu_{\mathrm{hi}}) + \alpha |\gamma|(-\mu_-)`$, which diverges to $`+\infty`$ as $`\mu_- \to -\infty`$ in $`S_v`$, contradicting finiteness of $`\Phi(s_*)`$. ◻

</div>

# Antipodal Paired-Sublevel Obstruction and Topological Radon Test

Standard subgradient-flat lower bounds rely on an attained minimizer or a fixed interior law. To handle curved observation manifolds and moving supports across simplex faces without assuming attainment, continuity, or decoder regularity, we pass to *pairs* of reports that strictly beat every common report.

<div id="thm:topo" class="theorem">

**Theorem 3** (Paired-sublevel obstruction and topological Radon test). *Let $`\mathcal{Y}`$ be finite, let $`V`$ be an $`r`$-dimensional real normed space with unit sphere $`\mathbb{S}^{r-1} = \{x \in V : \|x\| = 1\}`$, and let $`p : \mathbb{S}^{r-1} \to \mathbb{R}_+^{\mathcal{Y}}`$ be continuous. Suppose a convex surrogate $`(S, L, \psi)`$ on $`S \subseteq \mathbb{R}^d`$ either indirectly elicits or calibrates a target family $`G`$ with $`G(p(x)) \cap G(p(-x)) = \emptyset`$ for all $`x \in \mathbb{S}^{r-1}`$.*

1.  **Fixed midpoint.* If $`p(\mathbb{S}^{r-1})`$ lies in the experiment and there exists a law $`P_0`$ in the experiment with $`\tfrac12(p(x) + p(-x)) = P_0`$ for all $`x \in \mathbb{S}^{r-1}`$, then $`d \ge r`$.*

2.  **Full simplex.* If $`p(\mathbb{S}^{r-1}) \subseteq \Delta_{\mathcal{Y}}`$ and the experiment is $`\Delta_{\mathcal{Y}}`$, then $`d \ge r`$.*

3.  **Topological Radon test.* On $`\Delta_{\mathcal{Y}}`$ with $`|\mathcal{Y}| = n \ge 1`$, if every pair $`P, Q \in \Delta_{\mathcal{Y}}`$ with $`\operatorname{supp}(P) \cap \operatorname{supp}(Q) = \emptyset`$ satisfies $`G(P) \cap G(Q) = \emptyset`$, then $`d \ge n - 1`$.*

</div>

<div class="proof">

*Proof.* Fix $`x \in \mathbb{S}^{r-1}`$ and write $`P = p(x)`$, $`Q = p(-x)`$. We first establish that there exist $`u, v \in S`$ and $`\eta > 0`$ such that
``` math
\label{eq:split}
R_P(u) + R_Q(v) + \eta \le R_P(w) + R_Q(w) \qquad \forall w \in S.
```
Under attained elicitation, pick minimizers $`u`$ of $`R_P`$, $`v`$ of $`R_Q`$, and $`w_0`$ of $`R_{(P+Q)/2}`$ (present in the experiment under both (a) and (b)). Equality $`R_P(u) + R_Q(v) = R_P(w_0) + R_Q(w_0)`$ would make $`w_0`$ optimal for both $`P`$ and $`Q`$, giving $`\psi(w_0) \in G(P) \cap G(Q) = \emptyset`$; thus $`\eta = R_P(w_0) + R_Q(w_0) - R_P(u) - R_Q(v) > 0`$ yields [3](PAPER.pdf#page=8). Under calibration, let $`a_P, a_Q > 0`$ be the gaps at $`P, Q`$, set $`\delta = \min(a_P, a_Q)/4`$, and pick $`u, v \in S`$ within $`\delta`$ of $`\inf R_P`$ and $`\inf R_Q`$. Every $`w \in S`$ fails at least one of $`G(P), G(Q)`$, incurring excess at least $`4\delta`$ there, yielding [3](PAPER.pdf#page=8) with $`\eta = \delta/2`$.

Define the strict paired-improvement set
``` math
\Pi(x) = \bigl\{(u, v) \in S \times S : R_{p(x)}(u) + R_{p(-x)}(v) < R_{p(x)}(w) + R_{p(-x)}(w) \;\; \forall w \in S\bigr\}.
```
Convexity of $`R_{p(x)}`$ and $`R_{p(-x)}`$ on $`S`$ makes each $`\Pi(x)`$ convex. We show every $`x \in \mathbb{S}^{r-1}`$ admits a fixed pair $`(u, v)`$ belonging to $`\Pi(y)`$ on a neighborhood of $`x`$:

- Under (a), $`R_{p(y)}(w) + R_{p(-y)}(w) = 2 R_{P_0}(w)`$ is constant in $`y`$, while $`y \mapsto R_{p(y)}(u) + R_{p(-y)}(v)`$ is continuous and strictly below $`2\inf R_{P_0}`$ at $`y = x`$ by [3](PAPER.pdf#page=8).

- Under (b), each pure law $`\delta_i`$ has finite infimum $`b_i = \inf_{w \in S} L(i, w) > -\infty`$. Writing $`r(y) = p(y) + p(-y)`$, subtracting the floors $`b_i`$ yields $`R_{r(y)}(w) \ge \theta(R_{r(x)}(w) - \sum_i r_i(x) b_i) + \sum_i r_i(y) b_i`$ whenever $`r_i(y) \ge \theta r_i(x)`$ for all $`i \in \mathcal{Y}`$. Picking $`\theta \in (0, 1)`$ close to $`1`$ ensures this dominance holds on a neighborhood of $`x`$ (including at zero coordinates, where $`\theta r_i(x) = 0 \le r_i(y)`$) and keeps $`(u, v) \in \Pi(y)`$ there.

By paracompactness of $`\mathbb{S}^{r-1}`$ and convexity of $`\Pi(x)`$, a continuous partition of unity gives a continuous map $`x \mapsto (u(x), v(x)) \in \Pi(x)`$. If $`d < r`$, the Borsuk–Ulam theorem applied to $`x \mapsto u(x) - v(x) \in \mathbb{R}^d`$ gives $`x \in \mathbb{S}^{r-1}`$ with $`u(x) - v(x) = u(-x) - v(-x)`$, so
``` math
w := \tfrac12\bigl(u(x) + v(-x)\bigr) = \tfrac12\bigl(v(x) + u(-x)\bigr) \in S.
```
Convexity of $`R_{p(x)}`$ and $`R_{p(-x)}`$ gives
``` math
R_{p(x)}(w) + R_{p(-x)}(w) \le \tfrac12\bigl(R_{p(x)}(u(x)) + R_{p(-x)}(v(x))\bigr) + \tfrac12\bigl(R_{p(-x)}(u(-x)) + R_{p(x)}(v(-x))\bigr),
```
contradicting $`(u(x), v(x)) \in \Pi(x)`$ and $`(u(-x), v(-x)) \in \Pi(-x)`$. This proves (a) and (b). For (c), take $`V = \{x \in \mathbb{R}^{\mathcal{Y}} : \sum_i x_i = 0\}`$ ($`\dim V = n-1`$) and $`p(x)_i = (x_i)_+ / \sum_j (x_j)_+`$; then $`p`$ is continuous with disjoint antipodal supports, so (b) yields $`d \ge n-1`$. ◻

</div>

# Selective Prediction and Top-$`k`$ Abstention

Let $`|\mathcal{Y}| = n`$ and rejection cost $`c \in (0, 1)`$, with threshold $`\tau = 1 - c \in (0, 1)`$. Chow’s rule \[2\] selects an action maximizing score among labels $`i \in \mathcal{Y}`$ (score $`p_i`$) and rejection $`\bot`$ (score $`\tau`$).

## Exact Optima vs. Calibration at Half Cost, and the Complete Cost Staircase

Why must we distinguish correctness at exact optima from conditional calibration when studying low-dimensional selective prediction? With four classes ($`n = 4`$) at half cost $`c = 1/2`$ ($`\tau = 1/2`$), the two-coordinate *fractional-arc loss* defined below gives correct answers at exact optima for every distribution (Theorem [5](PAPER.pdf#page=9)(b)), yet no decoder can calibrate it (Proposition [4](PAPER.pdf#page=9)). Walk through two four-class laws: the uniform law $`p_{\mathrm{flat}} = (\tfrac14,\tfrac14,\tfrac14,\tfrac14)`$ (whose unique optimal action is abstention $`\bot`$) and the family $`p_\varepsilon = (0, \tfrac12+\varepsilon, \tfrac12-\varepsilon, 0)`$ (whose unique optimal action is label $`2`$). Under the fractional-arc loss, the unique optimal reports $`z(\varepsilon)`$ for $`p_\varepsilon`$ converge to an optimal report $`z_0 = (e_2 + 1, 0)`$ of $`p_{\mathrm{flat}}`$ as $`\varepsilon \downarrow 0`$; any decoder assigning $`2`$ to $`z(\varepsilon)`$ therefore drives the risk of $`p_{\mathrm{flat}}`$ arbitrarily close to its minimum while returning an incorrect action, ruling out a positive calibration gap. Crucially, this impossibility is specific to the fractional-arc surrogate and does *not* rule out two-coordinate calibration for four classes: binary encoded predictions \[12\] already supply a known two-coordinate calibrated convex surrogate for $`n = 4`$ labels ($`\lceil\log_2 4\rceil = 2`$), while our companion paper \[14\] provides a three-coordinate calibrated polyhedral surrogate for every finite $`n`$, leaving $`2`$ vs. $`3`$ open starting at $`n \ge 5`$.

Formally, place spaced label codes $`e_1 < \dots < e_n`$ with $`|e_a - e_b| \ge 4`$ (spacing $`32`$ in the formalization), and for any grid fraction $`\eta_j = j/(m+1)`$ define the finite convex *fractional-arc loss* on $`(x, t) \in \mathbb{R}^2`$:
``` math
\label{eq:arc}
\ell_j(y; x, t) = \max_{\sigma \in [0, 1]} \bigl\{(\sigma - \eta_j)(x - e_y) + (1 + t)\sigma(1 - \sigma)\bigr\} + \tfrac12 t^2.
```

<div id="prop:arcfail" class="proposition">

**Proposition 4** (Non-calibration of the $`2`$D fractional arc at $`c=1/2`$). *Let $`n = 4`$ with increasing spaced codes $`e_1 < e_2 < e_3 < e_4`$ ($`|e_a - e_b| \ge 4`$; spacing $`32`$ in the formalization). For $`\ell_1(y; x, t)`$ at $`\eta_1 = 1/2`$ in [4](PAPER.pdf#page=9), no decoder $`\psi : \mathbb{R}^2 \to \{1,2,3,4,\bot\}`$ calibrates Chow’s rule at $`c = 1/2`$.*

</div>

<div class="proof">

*Proof.* Consider $`p_{\mathrm{flat}} = (\tfrac14,\tfrac14,\tfrac14,\tfrac14)`$ (unique optimal action $`\bot`$) and $`p_\varepsilon = (0, \tfrac12+\varepsilon, \tfrac12-\varepsilon, 0)`$ for $`\varepsilon \in (0, \tfrac12)`$ (unique optimal action $`2`$). At $`p_{\mathrm{flat}}`$, the $`1/2`$-cut hits the right endpoint of atom $`2`$ ($`\sigma = 1`$), so $`z_0 = (e_2 + 1, 0)`$ minimizes $`R_{p_{\mathrm{flat}}}`$. At $`p_\varepsilon`$, the $`1/2`$-cut lies strictly inside atom $`2`$ at $`\sigma_\varepsilon = \frac{1/2}{1/2+\varepsilon} \in (0,1)`$, so $`z(\varepsilon) = (e_2 + (2\sigma_\varepsilon - 1)(1+t_\varepsilon),\, t_\varepsilon)`$ with $`t_\varepsilon = -(\tfrac12+\varepsilon)\sigma_\varepsilon(1-\sigma_\varepsilon)`$ uniquely minimizes $`R_{p_\varepsilon}`$. As $`\varepsilon \downarrow 0`$, $`z(\varepsilon) \to z_0`$. Calibration at $`p_\varepsilon`$ forces $`\psi(z(\varepsilon)) = 2`$, while continuity of $`R_{p_{\mathrm{flat}}}`$ at $`z_0`$ drives $`R_{p_{\mathrm{flat}}}(z(\varepsilon)) \to \min R_{p_{\mathrm{flat}}}`$, contradicting a positive gap at $`p_{\mathrm{flat}}`$. ◻

</div>

We now establish the complete cost staircase across all rejection costs $`c = 1 - \tau \in (0, 1)`$, proving that the fractional-arc loss [4](PAPER.pdf#page=9) attains exact dimension $`\min(n-1, 2m)`$ at every breakpoint $`\tau = 1/(m+1)`$ for attained elicitation while an $`m`$-grid quantile probe achieves both attained elicitation and calibration on every open step.

<div id="thm:stair" class="theorem">

**Theorem 5** (Exact selective-prediction staircase). *Fix $`n = |\mathcal{Y}| \ge 1`$, $`\tau = 1 - c \in (0, 1)`$, and integer $`m \ge 1`$ with $`m\tau < 1 \le (m+1)\tau`$.*

1.  **Open steps.* Whenever $`m\tau < 1 < (m+1)\tau`$, the exact convex surrogate dimension of Chow’s rule—for both attained indirect elicitation and conditional calibration—is $`\min(n-1, 2m)`$. (For $`m=1`$, i.e. $`0 < c < 1/2`$, this recovers \[1, Corollary 15\].)*

2.  **Reciprocal breakpoints (attained elicitation).* For every $`m \ge 1`$ and $`m\tau < 1 \le (m+1)\tau`$, including every boundary $`\tau = 1/(m+1)`$, the exact convex dimension for attained indirect elicitation is $`\min(n-1, 2m)`$. In particular, at half cost $`c = 1/2`$ ($`\tau = 1/2`$) and every $`n \ge 3`$, Chow’s rule is attained-indirectly elicited by a $`2`$-dimensional finite convex loss on $`\mathbb{R}^2`$.*

</div>

<div class="proof">

*Proof.* *Lower bound (for all $`m\tau < 1`$, both criteria, any convex domain).* If $`\bot`$ is optimal at $`p`$, then $`p_i \le \tau`$ for all $`i \in \operatorname{supp}(p)`$, so $`1 \le |\operatorname{supp}(p)|\tau`$ and $`|\operatorname{supp}(p)| \ge m+1`$; any optimal label lies in $`\operatorname{supp}(p)`$. Restricting a surrogate to a face of size $`n' = \min(n, 2m+1)`$ preserves correctness. On $`n' \le 2m+1`$ labels, disjoint supports cannot both have size $`\ge m+1`$ and cannot share a supported label, so Theorem [3](PAPER.pdf#page=8)(c) gives $`d \ge n' - 1 = \min(n-1, 2m)`$.

*Upper bound for (a) ($`1 < (m+1)\tau`$, both criteria).* Least squares on $`\Delta_{\mathcal{Y}}`$ gives $`n-1`$ coordinates. For $`2m`$ coordinates, choose distinct real codes $`e_y`$ with $`|e_y - e_{y'}| \ge 4`$ for $`y \ne y'`$ (our formalization uses spacing $`32`$). Set $`M_{\mathrm{grid}} = m+1`$, $`\delta = (M_{\mathrm{grid}}\tau - 1)/2 > 0`$, and $`\lambda = 2/\delta`$. On $`z = (x_1, h_1, \dots, x_m, h_m) \in (\mathbb{R}^2)^m`$, define the finite convex loss
``` math
L_{\mathrm{grid}}(y; z) = \sum_{j=1}^m \Bigl[\lambda\bigl\{M_{\mathrm{grid}}(x_j - e_y)_+ - j(x_j - e_y)\bigr\} + \max\{|x_j - e_y|,\, h_j\} + \tfrac12(h_j - 1)^2\Bigr].
```
Decode by maximizing $`s_{i, j}(z) = 1 - (h_j)_+ - |x_j - e_i|`$ over $`i \in \mathcal{Y}, j \in \{1,\dots,m\}`$ against $`\tau`$ for $`\bot`$. At any minimizer $`z^*`$ of $`R_p`$, every $`s_{i, j}(z^*) \le p_i`$: otherwise $`|x^*_j - e_i| \le 1`$ and $`h^*_j < 1 - p_i`$, so moving $`h^*_j \to 1 - p_i`$ cannot increase $`\max\{|x^*_j - e_a|, h\}`$ for $`a \ne i`$ (as $`|x^*_j - e_a| \ge 3 \ge 1 - p_i`$), increases $`\max\{|x^*_j - e_i|, h\}`$ by at most $`(1 - p_i) - h^*_j`$, and lowers risk by at least $`\tfrac12(h^*_j - (1-p_i))^2`$; at $`x^*_j = e_i`$, since $`\max\{0, 1 - p_i\} - \max\{0, h^*_j\} \le (1 - p_i) - h^*_j`$ for every $`h^*_j \in \mathbb{R}`$, the same move forces $`h^*_j = 1 - p_i`$ and $`s_{i,j}(z^*) = p_i`$. Every label with $`p_i \ge \tau`$ occupies a CDF interval $`[a_i, a_i + p_i]`$ whose trimmed interval $`[M_{\mathrm{grid}} a_i + \delta,\, M_{\mathrm{grid}}(a_i + p_i) - \delta]`$ has length $`\ge 1`$, hence contains an integer $`j \in \{1,\dots,m\}`$. Moving $`x_j \to e_i`$ saves at least $`\lambda\delta|x_j - e_i| = 2|x_j - e_i|`$ in the pinball term and costs at most $`|x_j - e_i|`$ in the second term, forcing $`x^*_j = e_i`$ and $`s_{i,j}(z^*) = p_i`$. Coercivity of $`L_{\mathrm{grid}}`$ gives compact sublevels, and incorrect decisions lie in a finite union of closed score-comparison sets disjoint from the optimal set, yielding calibration.

*Upper bound for (b) ($`1 \le (m+1)\tau`$, attained elicitation).* Sum the fractional-arc losses [4](PAPER.pdf#page=9), $`\sum_{j=1}^m \ell_j(y; x_j, t_j)`$, across the grid fractions $`\eta_j = j/(m+1)`$ ($`j = 1,\dots,m`$). Cutting the CDF of $`p`$ in code order at $`\eta_j \in (0, 1)`$ lands in a unique atom $`i`$ ($`p_i > 0`$) with fraction $`\sigma \in (0, 1]`$ satisfying $`\sum_{e_a < e_i} p_a + p_i \sigma = \eta_j`$. Choosing supporting slopes $`1`$ ($`e_a < e_i`$), $`\sigma`$ ($`a = i`$), and $`0`$ ($`e_a > e_i`$) inside [4](PAPER.pdf#page=9) yields zero weighted first slope and excess risk at least $`\tfrac12(t - t_*)^2`$, tight at
``` math
t_* = -p_i \sigma(1 - \sigma) \in [-\tfrac14, 0], \qquad x_* = e_i + (2\sigma - 1)(1 + t_*).
```
Every minimizer has $`t = t_*`$ and makes the $`\sigma`$-plane active at atom $`i`$. When $`0 < \sigma < 1`$ (a strict cut), stationarity of the $`\sigma`$-derivative forces $`x = x_*`$. Decode $`(x, t)`$ as follows: if $`t \in (-1, 0)`$ and $`|x - e_a| < 1 + t`$ (at most one code $`a`$ qualifies since $`|e_a - e_{a'}| \ge 4`$), set $`\hat{\sigma}_a = \tfrac12(\frac{x - e_a}{1+t} + 1) \in (0, 1)`$ and read mass $`-t / (\hat{\sigma}_a(1 - \hat{\sigma}_a))`$ for label $`a`$, and read mass $`0`$ for all other labels (and whenever $`t \notin (-1, 0)`$). At any minimizer, $`t_* \in [-\tfrac14, 0]`$, so every label reading is $`\le p_a`$, and equals $`p_i`$ at a strict cut (where $`t_* \in [-\tfrac14, 0)`$ and $`|x_* - e_i| = |2\sigma - 1|(1 + t_*) < 1 + t_*`$). Whenever $`p_i > \tau`$, $`(m+1)p_i > (m+1)\tau \ge 1`$ guarantees an integer $`j \in \{1,\dots,m\}`$ strictly inside $`((m+1)a_i, (m+1)(a_i + p_i))`$, certifying $`p_i`$ exactly. Maximizing mass readings against $`\tau`$ recovers an optimal action at every minimizer. Setting $`m=1, \tau=1/2`$ yields $`d=2`$ for all $`n \ge 3`$. ◻

</div>

<div class="remark">

*Remark 1*. For $`\tau \ge 1`$ ($`c \le 0`$), dimension is $`0`$. For $`n\tau < 2`$, Theorem [5](PAPER.pdf#page=9) gives $`n - 1`$. At $`\tau = 1/r`$ ($`r \ge 2`$), calibration dimension lies in $`[\min(n-1, 2r-2),\, \min(n-1, 2r)]`$. At $`c = 1/2`$, binary encoded predictions \[12\] calibrate $`n=4`$ in $`2`$D, Cao, Bao, and An \[1, Theorem 19\] calibrate every finite $`n`$ in $`4`$D, and our companion paper \[14\] constructs a $`3`$D calibrated polyhedral probe, leaving the convex calibration dimension at $`c = 1/2`$ open in $`\{2, 3\}`$ for $`n \ge 5`$ (and in $`\{2, 3, 4\}`$ from published results alone).

</div>

## Top-$`k`$ Prediction with Abstention

In top-$`k`$ classification with abstention, the learner outputs either a $`k`$-element subset $`T \subseteq \mathcal{Y}`$ (score $`\sum_{i \in T} p_i`$) or $`\bot`$ (score $`\tau = 1 - c`$). Moving from $`k=1`$ to $`k=2`$ eliminates every dimension reduction.

<div id="thm:slate" class="theorem">

**Theorem 6** (Exact dimension of top-$`k`$ with abstention). *Let $`|\mathcal{Y}| = n`$ and $`2 \le k < n`$. For every positive rejection cost $`c > 0`$ ($`\tau = 1 - c < 1`$), the exact convex surrogate dimension of top-$`k`$ prediction with abstention is $`n - 1`$. (The degenerate cases $`\tau \ge 1`$, $`k = 0`$ with $`\tau \ge 0`$, and $`k = n`$ with $`\tau \le 1`$ have dimension $`0`$.)*

</div>

<div class="proof">

*Proof.* Squared loss achieves $`n-1`$ coordinates. For the lower bound, we construct $`p \in \operatorname{relint}(\Delta_{\mathcal{Y}})`$ whose optimal-action ties force any zero-sum tangent $`x \in \mathbb{R}^{\mathcal{Y}}`$ preserving all optimal ties at $`p`$ to vanish; the supporting-flat theorem \[11, 5\] then gives $`d \ge n-1`$.

- *Case 1 ($`\tau \le k/n`$).* Take $`p_i = 1/n`$; every $`k`$-set ties at $`k/n \ge \tau`$. For any $`i \ne j`$, pick a $`(k-1)`$-set $`U \subseteq \mathcal{Y}\setminus \{i, j\}`$ ($`k < n`$); equating $`U \cup \{i\}`$ and $`U \cup \{j\}`$ yields $`x_i = x_j`$, so $`\sum_a x_a = 0`$ gives $`x = 0`$.

- *Case 2 ($`k/n < \tau < 1`$).* Fix a head $`h \in \mathcal{Y}`$, put $`b = (1-\tau)/(n-k) > 0`$, set $`p_i = b`$ ($`i \ne h`$) and $`p_h = 1 - (n-1)b = b + (n\tau - k)/(n-k) > b`$. Then $`p \in \operatorname{relint}(\Delta_{\mathcal{Y}})`$, and every $`k`$-set containing $`h`$ scores $`\tau`$, tying $`\bot`$ and beating all $`k`$-sets omitting $`h`$. For any $`i, j \ne h`$, picking a $`(k-2)`$-set $`U \subseteq \mathcal{Y}\setminus \{h, i, j\}`$ ($`2 \le k < n`$) and comparing $`U \cup \{h, i\}`$ with $`U \cup \{h, j\}`$ forces $`x_i = x_j =: \xi`$. Comparing an optimal $`k`$-set $`T \ni h`$ to $`\bot`$ gives $`x_h + (k-1)\xi = 0`$, while $`\sum_a x_a = 0`$ gives $`x_h + (n-1)\xi = 0`$. Subtracting yields $`(n-k)\xi = 0`$, hence $`\xi = 0`$ and $`x_h = 0`$.

 ◻

</div>

# Curved Pairwise Comparisons, RLHF, and Best-of-$`N`$

Why does picking the single best item from pairwise comparisons cost as many report coordinates as recovering a full pairwise ranking? Under any connected comparison graph over $`n`$ items with balanced monotone response curves $`f_b(t) + f_b(-t) = 1`$, both best-item selection and full pairwise ranking (as well as Best-of-$`N`$ for every $`N \ge 2`$) require exactly $`n - 1`$ convex report coordinates (Theorem [7](PAPER.pdf#page=12) and Corollary [8](PAPER.pdf#page=12)); the antipodal sphere obstruction (Theorem [3](PAPER.pdf#page=8)(a)) forces the full $`(n-1)`$-dimensional centered utility space even when only a single winner is output. RLHF reward modeling and Best-of-$`N`$ reranking follow directly as applications.

Let $`V`$ be an $`r`$-dimensional real normed space of latent utility parameters, and let $`\mathcal{B}`$ be a finite set of comparison queries with known positive weights $`w_b > 0`$ and linear margin functionals $`a_b \in V^*`$. Each query $`b \in \mathcal{B}`$ has a known *balanced monotone response curve* $`f_b : \mathbb{R}\to [0, 1]`$ that is continuous, strictly increasing, and satisfies
``` math
f_b(t) + f_b(-t) = 1 \qquad \forall t \in \mathbb{R}.
```
Examples include the logistic Bradley–Terry link $`f(t) = (1 + e^{-t})^{-1}`$, the probit link, and known independent edge-flip noise $`\rho_b \in [0, 1/2)`$ via $`\tilde{f}_b(t) = \rho_b + (1 - 2\rho_b) f_b(t)`$. At parameter $`x \in V`$, the observation alphabet is $`\mathcal{B}\times \{0, 1\}`$ with masses
``` math
P_x(b, 1) = w_b f_b(a_b(x)), \qquad P_x(b, 0) = w_b f_b(-a_b(x)).
```
The design *identifies* $`V`$ if $`\bigcap_{b \in \mathcal{B}} \ker a_b = \{0\}`$.

<div id="thm:design" class="theorem">

**Theorem 7** (Curved comparison design dimension). *Fix a comparison design $`(V, \mathcal{B}, w, a, f)`$ with $`\dim V = r`$, and a decision target $`G : V \to 2^{\mathcal{A}}`$ satisfying $`G(x) \cap G(-x) = \emptyset`$ for all $`x \ne 0`$.*

1.  *If the design does not identify $`V`$, then no surrogate loss (even nonconvex, on any report set) indirectly elicits or calibrates $`G`$.*

2.  *If the design identifies $`V`$ and admits a locally correct decoder $`\psi_0 : V \to \mathcal{A}`$ (for each $`x \in V`$, $`\psi_0(z) \in G(x)`$ on a neighborhood of $`x`$), then the exact convex surrogate dimension of $`G`$ is $`r = \dim V`$.*

</div>

<div class="proof">

*Proof.* For (a), any nonzero $`v \in \bigcap_b \ker a_b`$ satisfies $`P_v = P_{-v}`$ while $`G(v) \cap G(-v) = \emptyset`$, ruling out both criteria on any report set.

For (b), the lower bound follows from Theorem [3](PAPER.pdf#page=8)(a): because $`f_b(t) + f_b(-t) = 1`$ and $`f_b(0) = 1/2`$, every antipodal pair $`(x, -x)`$ on $`\mathbb{S}^{r-1} \subset V`$ satisfies $`\tfrac12(P_x + P_{-x}) = P_0`$ in the curved model. Since $`x \mapsto P_x`$ is continuous and $`G(x) \cap G(-x) = \emptyset`$ on $`\mathbb{S}^{r-1}`$, Theorem [3](PAPER.pdf#page=8)(a) yields $`d \ge r`$. (The lower bound tests the unit sphere and the origin, not unbounded parameters.)

For the upper bound, set $`S = V \cong \mathbb{R}^r`$ and define the convex integral loss
``` math
L((b, \omega), z) = \int_0^{a_b(z)} f_b(t)\,dt - \omega\,a_b(z), \qquad \omega \in \{0, 1\}.
```
Strict monotonicity of $`f_b`$ makes $`F_b(s) = \int_0^s f_b(t)\,dt`$ strictly convex with $`F'_b = f_b`$, so $`R_{P_x}(z) = \sum_{b \in \mathcal{B}} w_b (F_b(a_b(z)) - f_b(a_b(x)) a_b(z))`$ has $`z = x`$ as its unique global minimizer by identifiability and $`w_b > 0`$. For calibration with $`\psi_0`$, choose $`r_x > 0`$ with $`\psi_0(z) \in G(x)`$ on $`B(x, r_x)`$. If $`r = 0`$, then $`B(x, r_x) = V`$ and calibration is immediate; for $`r \ge 1`$, compactness of $`\partial B(x, r_x)`$, continuity, and strict optimality yield $`\eta_x = \min_{z \in \partial B(x, r_x)} (R_{P_x}(z) - R_{P_x}(x)) > 0`$, and convexity extends this excess bound to all $`z \notin B(x, r_x)`$. ◻

</div>

Consider a finite family of deployment menus $`\{u_{t, j} \in V^* : t \in \mathcal{T}, j \in \mathcal{K}\}`$ with finite $`\mathcal{T}`$ and finite nonempty $`\mathcal{K}`$, where the target selects a utility maximizer $`j \in \arg\max_{j' \in \mathcal{K}} u_{t, j'}(x)`$ on each menu $`t`$. Whenever the within-menu differences $`\{u_{t, j} - u_{t, j'}\}`$ span $`V^*`$, any choice rule optimal at both $`x`$ and $`-x`$ forces all within-menu differences to vanish at $`x`$, hence $`x = 0`$; breaking ties by a fixed maximizer yields a locally correct decoder because strict utility gaps persist on a neighborhood of $`x`$.

For unrestricted item rewards on a finite set $`\mathcal{X}`$ of $`n`$ candidate responses, centering removes one additive prompt baseline, yielding $`V = \{x \in \mathbb{R}^{\mathcal{X}} : \sum_{i \in \mathcal{X}} x_i = 0\}`$ ($`\dim V = n-1`$). On a comparison graph with edges $`b = (\ell_b, r_b)`$ and rows $`a_b(x) = x_{\ell_b} - x_{r_b}`$, identifiability of $`V`$ is equivalent to connectedness of the undirected comparison graph.

<div id="cor:graph" class="corollary">

**Corollary 8** (Connected comparison graphs: policy, ranking, and Best-of-$`N`$). *Let $`|\mathcal{X}| = n \ge 1`$ with a comparison graph of balanced monotone links $`f_b`$ and positive edge weights $`w_b > 0`$.*

1.  *If the comparison graph is connected, the exact convex surrogate dimension is $`n - 1`$ for best-item policy ($`\arg\max_{i \in \mathcal{X}} x_i`$), pairwise ranking (answering every pair $`(a, b) \in \mathcal{X}^2`$), and Best-of-$`N`$ for every $`N \ge 2`$ (selecting a reward maximizer on every length-$`N`$ list $`t \in \mathcal{X}^N`$ with repetition allowed, matching i.i.d. full-support draws). For $`N = 1`$, dimension is $`0`$.*

2.  *If the comparison graph is disconnected, Best-of-$`N`$ ($`N \ge 2`$) is unelicitable and uncalibratable in every dimension, even by nonconvex losses.*

</div>

<div class="proof">

*Proof.* Connectedness is equivalent to identifiability of $`V = \{x : \sum_i x_i = 0\}`$. For each deployment family in (a), within-menu utility differences span $`V^*`$ (for Best-of-$`N`$ with $`N \ge 2`$, any pair $`a, b \in \mathcal{X}`$ forms a list by repeating one item), so any optimal choice rule at $`x`$ and $`-x`$ forces $`x = 0`$, and picking a maximizer yields a locally correct decoder from finitely many strict utility gaps. Apply Theorem [7](PAPER.pdf#page=12). ◻

</div>

<div class="remark">

*Remark 2* (Prompt-conditional report vs. per-response reward model). Corollary [8](PAPER.pdf#page=12) shows that a single scalar report for an *entire prompt* fails once $`n \ge 3`$ candidate responses exist. A standard RLHF reward model $`r_\theta(\text{prompt}, y) \in \mathbb{R}`$ evaluated *per response* outputs $`n`$ scores per prompt, supplying the exact $`n - 1`$ centered coordinates required. A spanning tree and a complete graph incur the same exact dimension $`n - 1`$.

</div>

# Open Problems and Machine-Checked Verification

Three exact questions are open:

1.  *Continuous densities for $`\mathrm{CVaR}_\alpha`$ on full $`\mathbb{R}^2`$.* Does a $`2`$D finite convex surrogate exist on the restricted subclass of continuous Lebesgue densities supported on all of $`\mathbb{R}`$ \[5, Corollary 4\]?

2.  *Full-space spectral risk for $`\kappa \ge 2`$.* Theorem [1](PAPER.pdf#page=4) bounds the full-space dimension on $`\mathcal{P}_1`$ to $`[\kappa + 1, \kappa + 2]`$. Does $`\kappa + 2`$ hold for every $`\kappa \ge 2`$?

3.  *Calibration at half cost $`c = 1/2`$ for $`n \ge 5`$.* Is the convex calibration dimension of Chow’s rule at $`c = 1/2`$ equal to $`2`$ or $`3`$ for $`n \ge 5`$ (given the $`3`$D calibrated probe of \[14\], or in $`\{2, 3, 4\}`$ from published bounds \[1\])?

## One-Command Lean 4 Verification (`--trust=0`)

All numbered theorems, propositions, and corollaries in Sections 3–6 are verified in Lean 4.33.0 with `--trust=0` enabled in `lakefile.toml`, separately from informal remarks, prior-art comparisons, and open questions. From the project directory, run:

    lake build && lake env lean --trust=0 Audit.lean
    # TargetReports: 38 modules, 1119 declarations, 873 theorems;
    # axioms [Quot.sound, Classical.choice, propext]

The audit passes with 0 errors, 0 warnings, and 0 `sorry`, `admit`, or `native_decide` (verified 2026-12-22). The Borsuk–Ulam dependency backports three Apache 2.0 modules from Tau Ceti (`Flag.lean`, `Lattice.lean`, and `BorsukUlam.lean` under `TargetReports/TauCeti/`), audited in the same run. Table [2](PAPER.pdf#page=14) maps each numbered result to its Lean symbols.

<div id="tab:lean">

| Paper Result | Formal Lean Symbol(s) | Module(s) |
|:---|:---|:---|
| Thm. [3](PAPER.pdf#page=8)(a)–(b) | `Sphere.obstruction`, `fixed_center`, `simplex` | `Separation.lean` |
| Thm. [3](PAPER.pdf#page=8)(c) | `Sphere.radon` | `Radon.lean` |
| Thm. [1](PAPER.pdf#page=4)(a) | `Observation.exact`, `cvar`, `universal` | `Real`, `Barrier`, `Spectra` |
| Thm. [1](PAPER.pdf#page=4)(b) | `Experiment.exact`, `discrete`, `ConvexReports.Targets.cvar` | `Atoms`, `Discrete`, `Experiment`, `Cuts`, `Knot` |
| Thm. [1](PAPER.pdf#page=4)(c) | `Observation.bounded`, `floor`, `Ceiling.full` | `Real`, `Ceiling` |
| Thm. [1](PAPER.pdf#page=4)(d) | `Baseline.full`, `Baseline.three` | `Baseline.lean` |
| Thm. [2](PAPER.pdf#page=6) | `Plane.full_space_impossible`, `full_space_exact`, `Test.impossible` | `Plane`–`Whole` (8 modules) |
| Thm. [5](PAPER.pdf#page=9)(a) | `Reject.staircase_lower`, `staircase`, `Gate.upper` | `Radon`, `Gate`, `Grids`, `Estimation` |
| Thm. [5](PAPER.pdf#page=9)(b) | `Arc.exact`, `Arc.half` | `Local`, `Reciprocal` |
| Prop. [4](PAPER.pdf#page=9) | `Arc.Four.crosses` | `ArcFailure.lean` |
| Thm. [6](PAPER.pdf#page=11) | `Slate.exact`, `free`, `empty`, `all` | `Selection.lean` |
| Thm. [7](PAPER.pdf#page=12) | `Comparison.Design.exact`, `impossible` | `Preferences`, `Reward` |
| Cor. [8](PAPER.pdf#page=12) | `Comparison.identifies_iff`, `graph_policy`, `graph_ranking`, `graph_bestOf`, `singleton`, `disconnected` | `Reward.lean` |

Theorem-to-Lean map in `TargetReports/` (namespace `ConvexReports.Targets`).

</div>

## References

17 **[1]** Y. Cao, H. Bao, and B. An. Toward minimal-dimensional convex calibrated surrogate losses for classification with rejection. In *NeurIPS*, 2026. **[2]** C. K. Chow. On optimum recognition error and reject tradeoff. *IEEE Trans. Inf. Theory*, 16(1):41–46, 1970. **[3]** J. Finocchiaro, R. Frongillo, and E. Nueve. The structured abstain problem and the Lovász hinge. In *COLT*, PMLR 178:3718–3740, 2022. **[4]** J. Finocchiaro, R. Frongillo, and B. Waggoner. Embedding dimension of polyhedral losses. In *COLT*, PMLR 125:1558–1585, 2020. **[5]** J. Finocchiaro, R. Frongillo, and B. Waggoner. Unifying lower bounds on prediction dimension of convex surrogates. In *NeurIPS*, 34:22046–22057, 2021 (preprint arXiv:2102.08218). **[6]** J. Finocchiaro, R. Frongillo, and B. Waggoner. An embedding framework for the design and analysis of consistent polyhedral surrogates. *J. Mach. Learn. Res.*, 25(63):1–60, 2024. **[7]** T. Fissler. *On Higher Order Elicitability and Some Limit Theorems on the Poisson and Wiener Space*. PhD thesis, University of Bern, 2017. **[8]** T. Fissler and J. F. Ziegel. Higher order elicitability and Osband’s principle. *Ann. Statist.*, 44(4):1680–1707, 2016. **[9]** R. Frongillo and I. A. Kash. Elicitation complexity of statistical properties. *Biometrika*, 108(4):857–879, 2021. **[10]** X. Li, L. Zhao, D. Shi, J. Jiang, J. Gao, and A. Han. Alignment modulo prompt baselines: Learning Best-of-$`k`$ selection from one reward bit. *arXiv:2612.26595*, 2026. **[11]** H. G. Ramaswamy and S. Agarwal. Convex calibration dimension for multiclass loss matrices. *J. Mach. Learn. Res.*, 17(14):1–45, 2016. **[12]** H. G. Ramaswamy, A. Tewari, and S. Agarwal. Consistent algorithms for multiclass classification with an abstain option. *Electron. J. Stat.*, 12(1):530–554, 2018. **[13]** R. T. Rockafellar and S. Uryasev. Optimization of conditional value-at-risk. *J. Risk*, 2(3):21–41, 2000. **[14]** Seinari Research. Exact prediction dimension of convex surrogates. Companion manuscript, 2026. **[15]** A. Thilagar, R. Frongillo, J. Finocchiaro, and E. Goodwill. Consistent polyhedral surrogates for top-$`k`$ classification and variants. In *ICML*, PMLR 162:21329–21359, 2022. **[16]** F. Yang and S. Koyejo. On the consistency of top-$`k`$ surrogate losses. In *ICML*, PMLR 119:10727–10735, 2020. **[17]** B. Zhu, M. I. Jordan, and J. Jiao. Principled reinforcement learning with human feedback from pairwise or $`K`$-wise comparisons. In *ICML*, PMLR 202:43037–43067, 2023 (arXiv:2301.11270).
