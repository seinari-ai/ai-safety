# Exact Prediction Dimension of Convex Surrogates

Seinari Research · December 2026 · [PDF](PAPER.pdf) · [Source](PAPER.tex)

# Abstract

How many real coordinates must a convex surrogate loss ask a model to predict (its *report* dimension) to recover an optimal decision on a given class of distributions? Even over identical $`n=10`$ items and rankings, exact convex calibration on the full binary simplex takes $`9`$ coordinates for binary NDCG, $`53`$ for mean average precision, and $`1{,}013`$ for mean reciprocal rank (formulas established on the full simplex by *Ranking is Not Scoring*, ICLR 2027, Theorem 6 and Table 1). Existing lower-bound frameworks rely on subgradient flats at attained minimizers inside the promised distribution class, while existing characterizations describe polyhedral embeddings of a fixed discrete loss—a strictly stronger requirement than calibration. We address both gaps by separating two geometric tasks: (i) an off-promise flat obstruction supported at a *deleted* strictly positive distribution where the surrogate need not attain a minimum, yielding a radial rank lower bound valid on arbitrary convex report domains; and (ii) exact necessary and sufficient characterizations of attained indirect elicitation (correctness at exact optima) and calibration (guarantees for nearly optimal reports) without an embedding assumption, via one-mark lower hulls on arbitrary convex domains and sparse Helly affine panels on $`\mathbb{R}^d`$ (realizable by at most $`m + \sum_{k=1}^{d+1}\binom{m}{k}`$ pieces per outcome for $`m`$ laws).

We apply these tools to four problems: (a) we recover the exact convex dimensions for binary DCG/NDCG ($`n-1`$), MAP ($`n+\binom{n}{2}-2`$), and first-hit rewards including MRR ($`2^n-n-1`$)—matching the full-simplex formulas of *Ranking is Not Scoring* (ICLR 2027) while proving via our off-promise obstruction that all three survive deletion of the entire all-actions-tied locus, boundary, or empty-relevance outcome—and establish exact dimensions for overlapping hypergraph exact agreement ($`|(\bigcup_{T\in\mathcal{H}} 2^T)\setminus\{\varnothing\}|`$) and fixed-design pairwise-feedback Borda ($`n-c`$) versus Kemeny ($`|E(G)|`$); (b) on a finite union of open boxes in the positive $`K`$-simplex with uniform mode margin, one identifiable scalar report works on the entire family (via a continuous nonnegative piecewise-polynomial score and Borel identifier) and every finite subexperiment admits a $`1`$-dimensional convex surrogate, yet any convex surrogate on the full family needs $`K-1`$ coordinates; (c) for $`K`$-class rejection at cost $`1/2`$, we construct a $`3`$-dimensional nonnegative polyhedral surrogate with constant-$`1`$ linear conditional regret transfer for every finite $`K`$—improving the $`4`$-dimensional bound of Cao, Bao, and An (2026) and tightening the separation from embedding dimension $`\lceil\log_2 K\rceil`$ to $`K>8`$—together with a lower bound of $`2`$ for $`K\ge 3`$ (leaving the open $`\{2,3\}`$ range at $`K\ge 5`$ once $`K\in\{3,4\}`$ are accounted for); and (d) via a one-coordinate perspective lift, we show that $`\mathop{\mathrm{CVaR}}_\alpha`$ has convex elicitation and consistency dimension at most $`2`$ on $`\mathbb{R}^2`$ (with squared error at most twice excess risk) for every class of integrable laws with uniformly bounded oriented shortfall—giving exact dimension $`2`$ on every sufficiently rich common bounded-interval class and refuting the $`\mathop{\mathrm{elic}}_{\mathrm{cvx}}(\mathop{\mathrm{CVaR}}_\alpha)\ge 3`$ conjecture of Finocchiaro, Frongillo, and Waggoner (2021) on every such class (while full-plane impossibility over all integrable laws is resolved in our companion paper on tail risk and abstention). All main theorems except the analytic unbounded-$`\mathop{\mathrm{CVaR}}`$ remark are machine-checked in Lean 4 with `--trust=0`.

# Introduction

For ten items, exact convex calibration on the full binary simplex takes $`9`$ prediction coordinates for binary NDCG, $`53`$ for mean average precision, and $`1{,}013`$ for mean reciprocal rank, even though the items and possible rankings are identical and only the reward changes. These three full-simplex binary ranking formulas were established in *Ranking is Not Scoring: From A Permutation Space Perspective* (Anonymous Authors, ICLR 2027, Theorem 6 and Table 1, submitted August 19, 2026).

Table [1](PAPER.pdf#page=2) summarizes these exact ranking dimensions alongside the off-promise strengthening proved in Theorem [5](PAPER.pdf#page=10). The jump from linear to quadratic to exponential report width reflects which interactions of the binary relevance vector the reward queries: discounted gain aggregates individual item contributions, average precision adds unordered pairs of hits, and reciprocal rank asks whether whole prefixes miss every relevant item. Crucially, these formulas assume arbitrary joint distributions over binary relevance subsets $`2^X`$; restricting to a single relevant item per query changes the problem and collapses all three rewards to $`n-1`$ coordinates. What our geometric framework adds on ranking is that all three exact dimensions persist even when the *entire all-actions-tied locus* is deleted from the experiment (as well as on the nonempty-relevance face $`\{p_\varnothing = 0\}`$ or interior $`\Delta_{2^X}^\circ`$, where no minimizer need exist at the excluded tie center; by contrast, the neighborhood extension in *Ranking is Not Scoring*, Lemma 20, retains the tie point), together with unified machine-checked Lean 4 (`--trust=0`) proofs.

<div id="tab:ranking-open">

| Ranking metric | Exact dimension | At $`n=10`$ | What the reward depends on |
|:---|:--:|:--:|:---|
| Binary DCG / NDCG | $`n - 1`$ | $`9`$ | Individual item contributions |
| Binary MAP | $`n + \binom{n}{2} - 2`$ | $`53`$ | Individual items plus unordered pairs of hits |
| First-hit / MRR | $`2^n - n - 1`$ | $`1{,}013`$ | Whether whole prefixes miss every relevant item |

Exact convex surrogate dimensions for binary subset ranking over $`n`$ items. The full-simplex binary formulas ($`n-1`$, $`n+\binom{n}{2}-2`$, $`2^n-n-1`$; $`9`$, $`53`$, $`1{,}013`$ at $`n=10`$) are established by *Ranking is Not Scoring* (ICLR 2027, Theorem 6 and Table 1); Theorem [5](PAPER.pdf#page=10) proves them in a unified Lean 4 (`--trust=0`) framework and shows via our off-promise flat obstruction that all three survive deletion of the entire all-actions-tied locus, boundary, or empty-relevance outcome. Arbitrary joint distributions over $`2^X`$ are allowed; a single relevant item per query collapses all three to $`n-1`$.

</div>

## Scope, Definitions, and Series Coordination

In surrogate risk minimization, a *report* is the vector $`u \in S \subseteq \mathbb{R}^d`$ that a convex surrogate loss $`L_y: S \to \mathbb{R}`$ asks a model to predict, paired with a decoder (link) $`\psi: S \to A`$ mapping reports to actions. Throughout this series, we distinguish two consistency guarantees: *attained indirect elicitation*, which requires correctness at *exact conditional optima*, and *calibration*, which guarantees optimal decisions for all sufficiently *nearly optimal* reports without assuming attainment. Report dimension counts real output coordinates alone and by itself gives no runtime or sample-complexity bound (for example, Kemeny ranking has quadratic report dimension $`|E(G)|`$ despite NP-hard decoding).

Within our series of six companion papers, this manuscript establishes the exact ranking and structured-prediction dimension formulas alongside our initial convex constructions for half-cost rejection and expected shortfall. Companion papers extend these results in three directions: *Convex Surrogate Dimension under Additive Bayes Regret* (Seinari Research, 2026a) owns the approximate ($`\varepsilon`$-regret) question; *Convex Calibration Thresholds in Neural Prediction Heads* (Seinari Research, 2026b) tests what transfers to trained neural models; and *Exact Convex Surrogate Dimensions for Tail Risk, Selective Prediction, and Pairwise Preference Learning* (Seinari Research, 2026c) establishes sharper domain and cost boundaries for rejection and expected shortfall.

Two structural gaps motivated the geometric machinery below. First, existing convex lower bounds (Ramaswamy and Agarwal, 2016; Finocchiaro, Frongillo, and Waggoner, 2021) extract subgradient flats at distributions *inside* the promised class $`P`$ (and at attained minimizers in the continuous setting); when tie distributions are excluded—under low-noise or margin promises—on-promise bounds do not apply directly. Second, existing characterizations describe *polyhedral embeddings* of a fixed discrete loss (Finocchiaro, Frongillo, and Waggoner, 2020, 2024), which Cao, Bao, and An (2026) showed is strictly stronger than calibration for half-cost rejection when $`K>16`$.

## Reading Guide and Summary of Remaining Results

We separate the two jobs of the geometry so readers can move directly from the ranking puzzle to the lower-bound mechanism before entering the full duality theory:

1.  **Deleted-center flat obstruction (Section [3](PAPER.pdf#page=5), Theorem [1](PAPER.pdf#page=5)).** Even when a strictly positive tie center $`p`$ is *excluded* from the promised family and admits no minimizer, finiteness of $`\inf_S R_p`$ produces a supporting affine panel balanced at $`p`$ that links opposite rays $`p \pm tTx`$ quantitatively and forces $`\dim E \ge \dim V`$ on arbitrary convex report domains $`S\subseteq E`$.

2.  **Maximal convexity gap: scalar identifiable elicitation vs. $`K-1`$ convex coordinates (Section [3.2](PAPER.pdf#page=6), Theorem [2](PAPER.pdf#page=6)).** To motivate why a deleted-center obstruction is needed, we exhibit a finite union $`\mathcal{U}\subset\Delta_K^\circ`$ of open boxes with uniform mode margin where *one* identifiable scalar report works on the entire family (via a continuous nonnegative piecewise-polynomial score and Borel identifier), yet *any* convex surrogate on $`\mathcal{U}`$ requires $`K-1`$ coordinates. Every finite subset of $`\mathcal{U}`$ admits a $`1`$-dimensional convex surrogate—because a separating linear projection handles any finite subset, though the projection may change with the subset—showing that finite local tests cannot detect the global $`K-1`$ lower bound.

3.  **General geometric characterizations (Section [4](PAPER.pdf#page=7), Theorems [3](PAPER.pdf#page=8)–[4](PAPER.pdf#page=9)).** In a self-contained second technical part, we characterize attained elicitation and calibration without embeddings via one-mark lower hulls on arbitrary convex domains and sparse Helly affine panels (and compact-Helly portfolios) on $`\mathbb{R}^d`$.

4.  **Exact linear-decision dimensions and initial constructions for rejection and tail risk (Sections [5](PAPER.pdf#page=9)–[7](PAPER.pdf#page=13)).** Table [2](PAPER.pdf#page=3) summarizes the remaining non-ranking applications alongside prior bounds: overlapping hypergraph agreement, fixed-design pairwise feedback (Borda vs. Kemeny), three-coordinate half-cost rejection with constant-$`1`$ linear regret transfer, and two-coordinate convex elicitation of $`\mathop{\mathrm{CVaR}}_\alpha`$ on lower-bounded support classes.

<div id="tab:summary">

| Problem / Target | Prior Best Bounds | Our Exact / Improved Result | Ref. |
|:---|:---|:---|:---|
| Mode on open-box promise in $`\Delta_K^\circ`$ ($`K\ge 2`$) | — | Identifiable elic. $`=1`$; finite subexp. $`\le 1`$; convex dim $`=K-1`$ | Thm. [2](PAPER.pdf#page=6) |
| Hypergraph agreement ($`\mathcal{H}`$, $`w_T>0`$) | Implicit-embedding upper bounds | Exact $`\bigl|(\bigcup_{T\in\mathcal{H}} 2^T)\setminus\{\varnothing\}\bigr|`$ | Thm. [6](PAPER.pdf#page=11) |
| Fixed-design pairwise feedback | $`\ge \binom{n}{2}-2`$ on DAG outcomes (Ramaswamy & Agarwal, 2016) | Exact: Borda $`=n-c`$, Kemeny $`=|E(G)|`$ at arbitrary bias $`\rho>0`$ | Thm. [7](PAPER.pdf#page=11) |
| $`K`$-class rejection at $`c=1/2`$ | Upper $`4`$ (Cao, Bao & An, 2026); embed. $`\lceil\log_2 K\rceil`$ | Upper **3** (polyhedral, const-$`1`$ regret); lower $`2`$ ($`K\ge 3`$) | Thm. [8](PAPER.pdf#page=12) |
| $`\mathop{\mathrm{CVaR}}_\alpha`$ on bounded intervals | Lower $`2`$; conj. $`\ge 3`$ (Finocchiaro et al., 2021) | Upper **2** on $`\mathbb{R}^2`$ (exact $`=2`$); sq. error $`\le 2\times`$ excess risk | Thm. [9](PAPER.pdf#page=14) |

Summary of non-ranking dimension results in this paper (exact ranking dimensions appear in Table [1](PAPER.pdf#page=2)).

</div>

## Related Work

#### Convex calibration and elicitation dimension.

Ramaswamy and Agarwal (2016) introduced $`\mathop{\mathrm{CCdim}}(\ell)`$ for finite loss matrices, proving the affine-dimension upper bound (Theorem 12) and the feasible-subspace lower bound at an on-promise distribution $`p`$ (Theorems 16 and 18). Frongillo and Kash (2021) formalized intermediate elicitation complexity classes; Finocchiaro and Frongillo (2018) showed that on the full simplex, regular oriented scalar identifications integrate to convex losses. Finocchiaro, Frongillo, and Waggoner (2021) unified discrete and continuous lower bounds via subgradient $`d`$-flats at attained minimizers, proved $`\mathop{\mathrm{elic}}_{\mathrm{cvx}}(\mathop{\mathrm{CVaR}}_\alpha)\ge 2`$ on common-interval classes (Corollary 4), conjectured $`\mathop{\mathrm{elic}}_{\mathrm{cvx}}(\mathop{\mathrm{CVaR}}_\alpha)\ge 3`$, and left open both removing attainment and directly characterizing convex elicitation and consistency dimensions. Jia (2026) proved an unbounded gap between indirect identification ($`\le 2`$) and identifiable elicitation ($`n`$) for central moments; Theorem [2](PAPER.pdf#page=6) instead separates identifiable elicitation ($`1`$) from convex prediction ($`K-1`$) on a common promise.

#### Polyhedral embeddings and partial consistency.

Finocchiaro, Frongillo, and Waggoner (2020, 2024) established that polyhedral surrogates embed finite target losses and enjoy linear regret transfer, while Wang and Scott (2020) and Thilagar, Frongillo, Finocchiaro, and Goodwill (2022) analyzed ordered-partition and top-$`k`$ polyhedral surrogates. Nueve, Waggoner, Kimpara, and Finocchiaro (2024) studied dimensionality-consistency trade-offs under low noise; Khurana, Thilagar, Kimpara, and Frongillo (2025) characterized calibration versus indirect elicitation for differentiable surrogates.

#### Classification with rejection.

Ramaswamy, Tewari, and Agarwal (2018) introduced the $`\lceil\log_2 K\rceil`$-dimensional binary-encoded predictions (BEP) surrogate for $`K`$-class rejection at $`c\in(0,1/2]`$. Cao, Bao, and An (2026) proved $`\mathop{\mathrm{CCdim}}=2`$ for $`c\in(0,1/2)`$ and $`K\ge 3`$ (Corollaries 14–15), showed no $`2`$-dimensional convex loss elicits their median-quantile property at $`c=1/2`$ (Theorem 16), constructed a $`4`$-dimensional calibrated surrogate at $`c=1/2`$ (Theorems 18–19), proved exact embedding dimension $`\lceil\log_2 K\rceil`$ at $`c=1/2`$ (Theorem 23, separating embedding from calibration for $`K>16`$ in Theorem 24), and left open whether $`4`$ is optimal. Theorem [8](PAPER.pdf#page=12) reduces $`4`$ to $`3`$ for all finite $`K`$ with constant-$`1`$ linear regret transfer.

#### Ranking and structured losses.

Calauzènes, Usunier, and Gallinari (2012) ruled out convex score-based sorting for AP, ERR, and pairwise disagreement. Least-squares and implicit-embedding upper bounds were developed by Ramaswamy, Agarwal, and Tewari (2013), Ciliberto, Rudi, and Rosasco (2016), Nowak-Vila, Bach, and Rudi (2019), and Ciliberto, Rosasco, and Rudi (2020). Ramaswamy and Agarwal (2016, §§5.1–5.3) obtained $`\mathop{\mathrm{CCdim}}(\mathrm{NDCG})\le n`$ (citing Ravikumar, Tewari, and Yang, 2011; Buffoni et al., 2011), $`\mathop{\mathrm{CCdim}}\ge \binom{n}{2}-2`$ for pairwise disagreement on DAG outcomes, and $`\binom{n}{2}-4 \le \mathop{\mathrm{CCdim}}(\mathrm{MAP}) \le \binom{n+1}{2}`$ on nonzero binary relevance vectors. Most directly overlapping our ranking section, *Ranking is Not Scoring: From A Permutation Space Perspective* (Anonymous Authors, ICLR 2027, OpenReview id `2J9If8LIY9`, submitted August 19, 2026) established the exact full-simplex binary convex calibration dimensions $`n-1`$ for normalized AUC and binary NDCG with nonconstant discounts, $`n(n+1)/2-2 = n+\binom{n}{2}-2`$ for AP, and $`2^n-n-1`$ for RR and homogeneous cascades (Theorem 6 and Table 1), along with local Plackett–Luce derivative recovery and fixed-depth truncated-RR approximations (Theorems 12–13, with regret constant $`C_K \sim 1/(eK)`$). Even their local neighborhood extension (Lemma 20) retains the all-actions-tied center inside the promise. Theorem [5](PAPER.pdf#page=10) therefore does not claim priority for the full-simplex ranking formulas; instead, our new contributions are the off-promise deleted-center obstruction (proving all three dimensions survive deletion of the entire all-actions-tied locus, boundary, or empty-relevance face without an optimizer at the center), the general marking/Helly characterizations without embeddings, hypergraph agreement and fixed-design Borda/Kemeny, $`3`$-dimensional half-cost rejection, $`2`$-dimensional bounded $`\mathop{\mathrm{CVaR}}_\alpha`$, and unified Lean 4 (`--trust=0`) proofs. Independently for multi-label set losses, Zhang (2026a, 2026b) established $`\mathop{\mathrm{CCdim}}(F_1) = \Theta(s^2)`$ (upper $`s^2-s+1`$, lower $`(\frac{2}{3\sqrt{3}}-o(1))s^2`$) and $`2^{s-1} \le \mathop{\mathrm{CCdim}}(\mathrm{Jaccard}) \le 2^s - 1`$.

#### Expected shortfall.

Rockafellar and Uryasev (2000) gave the variational representation of $`\mathop{\mathrm{CVaR}}_\alpha`$; Fissler and Ziegel (2016) derived strictly consistent joint scores for $`(\mathop{\mathrm{CVaR}}_\alpha, q_\alpha)`$; Fissler (2017, Prop. 4.2.31) ruled out joint convexity in those original coordinates, prompting the reparameterized convex elicitation conjecture of Finocchiaro, Frongillo, and Waggoner (2021, §4.1) refuted by Theorem [9](PAPER.pdf#page=14) on common bounded (and integrable lower-bounded) intervals.

# Setup and Definitions

Let $`Y`$ be a finite nonempty outcome alphabet, $`I`$ a nonempty index set of distributions, and $`A`$ an arbitrary action space. An *experiment* supplies nonnegative mass vectors $`p_i\in\mathbb{R}_+^Y`$ and admissible action sets $`\Gamma_i\subseteq A`$ (including all allowed ties) for each $`i\in I`$. Working with nonnegative mass vectors loses no generality because positive rescaling of $`p_i`$ preserves minimizers and strict excess-risk gaps.

Let $`E`$ be a finite-dimensional real normed space (typically $`\mathbb{R}^d`$) and $`S\subseteq E`$ a nonempty convex report domain. A *report* is a vector $`u\in S`$ that a loss asks a model to predict. A *convex loss* on $`S`$ is a family $`L = (L_y)_{y\in Y}`$ of finite-valued convex functions $`L_y: S\to\mathbb{R}`$; when $`S = E`$, we call $`L`$ a *full-space convex loss*. For $`p\in\mathbb{R}^Y`$, write $`R_p(u) = \sum_{y\in Y} p_y L_y(u)`$ and $`R_i(u) = R_{p_i}(u)`$. Given a link $`\psi: S\to A`$:

- **Attained indirect elicitation (correctness at exact optima):** for every $`i\in I`$, $`R_i`$ attains its minimum on $`S`$, and $`\psi(u)\in\Gamma_i`$ for every $`u\in\mathop{\mathrm{arg\,min}}_S R_i`$.

- **Calibration (guarantees for nearly optimal reports):** for every $`i\in I`$, $`\inf_S R_i > -\infty`$ and there exist an anchor $`v_i\in S`$ and margin $`\varepsilon_i > 0`$ such that $`R_i(u) \ge R_i(v_i) + \varepsilon_i`$ whenever $`\psi(u)\notin\Gamma_i`$. Equivalently, there exist thresholds $`b_i > \inf_S R_i`$ with $`\{u\in S : R_i(u) < b_i\}\subseteq \psi^{-1}(\Gamma_i)`$.

We say $`(P,\Gamma)`$ has *exact convex dimension $`d`$* if: (1) there exist a full-space convex loss $`L`$ on $`\mathbb{R}^d`$ and link $`\psi:\mathbb{R}^d\to A`$ simultaneously satisfying attained indirect elicitation and calibration; and (2) whenever $`(P,\Gamma)`$ admits either attained indirect elicitation or calibration on any nonempty convex $`S\subseteq E`$, we have $`\dim E \ge d`$.

# Off-Promise Flats and a Maximal Convexity Gap

We lead our technical development with the lower-bound geometry, which operates directly on a *deleted* tie center before we turn to the full duality characterizations in Section [4](PAPER.pdf#page=7).

## Supporting Panels and Flat Transfer at a Deleted Center

How can a distribution $`p`$ *excluded* from the promised family still force a dimension lower bound? Even if $`p\notin P`$ and the surrogate risk $`R_p`$ attains no minimum on $`S`$, convexity along segments linking opposite promised laws $`p_i = p + tTx`$ and $`p_j = p - sTx`$ keeps $`\inf_S R_p`$ finite. Finiteness alone yields a single supporting affine panel $`D = (g, c)`$—that is, slopes $`g_y\in E^*`$ and intercepts $`c_y\in\mathbb{R}`$ defining $`D_y(u) = c_y + g_y(u) \le L_y(u)`$ with price $`G_D(q) = \sum_y q_y g_y \in E^*`$ and value $`V_D(q) = \sum_y q_y c_y`$—whose expected slope vanishes at the deleted center ($`G_D(p) = 0`$). Whenever a direction $`Tx`$ also lies in $`\ker G_D`$, both opposite laws $`p_i`$ and $`p_j`$ share that zero-slope flat, transferring near-optimal reports quantitatively from $`p`$ to both $`p_i`$ and $`p_j`$ and forcing $`\Gamma_i \cap \Gamma_j \ne \varnothing`$. Hence $`G_D \circ T: V \to E^*`$ must be injective, forcing $`\dim E \ge \dim V`$.

<div id="thm:radial" class="theorem">

**Theorem 1** (Off-promise flat transfer and radial rank bound). *Let $`S\subseteq E`$ be a nonempty convex report domain in a finite-dimensional normed space $`E`$, and $`L`$ a convex loss on $`S`$.*

1.  ***(Supporting panel on arbitrary convex $`S`$).** If $`p\in\mathbb{R}_{>0}^Y`$ and $`b = \inf_S R_p > -\infty`$, there exists an affine panel $`D`$ minorizing $`L`$ on $`S`$ with $`G_D(p) = 0`$ and $`V_D(p) = b`$.*

2.  ***(Quantitative flat transfer).** With $`D`$ as in Part 1, for any $`q, r\in\mathbb{R}_+^Y`$ with $`G_D(q) = G_D(r) = 0`$ and $`q \le C r`$ coordinatewise ($`C>0`$),
    ``` math
    R_q(u) - V_D(q) \le C\bigl(R_r(u) - V_D(r)\bigr) \qquad \forall u\in S.
    ```
    Hence every balanced $`q\in\mathbb{R}_+^Y`$ has $`\inf_S R_q = V_D(q)`$; every minimizer at a strictly positive balanced $`r`$ minimizes $`R_q`$; and under calibration every finite set of balanced promised laws shares a common admissible action.*

3.  ***(Radial rank obstruction).** Let $`V`$ be a finite-dimensional real vector space, $`T: V \to \mathbb{R}^Y`$ linear, and $`p\in\mathbb{R}_{>0}^Y`$. Suppose every $`p_i`$ ($`i\in I`$) is strictly positive, and every nonzero $`x\in V`$ admits $`i,j\in I`$ and $`t,s>0`$ with $`p_i = p + tTx`$, $`p_j = p - sTx`$, and $`\Gamma_i\cap\Gamma_j = \varnothing`$. If $`(P,\Gamma)`$ admits either attained convex indirect elicitation or convex calibration on any nonempty convex $`S\subseteq E`$, then $`\dim E \ge \dim V`$.*

</div>

<div class="proof">

*Proof.* *Part 1.* Consider the convex set
``` math
K = \Bigl\{(z,t)\in E^Y\times\mathbb{R}: \exists u\in S,\; (\forall y,\; z_y + u\in S)\text{ and } \sum_y p_y L_y(z_y + u) < b + t\Bigr\}.
```
Then $`(0,0)\notin K`$ while $`(0,t)\in K`$ for all $`t>0`$. Separating $`0`$ from $`K`$ inside $`W = \mathop{\mathrm{span}}(K) = \mathop{\mathrm{aff}}(K)`$ yields $`\Lambda(z,t) = \sum_y a_y(z_y) + \lambda t`$ nonnegative on $`K`$ and strictly positive at some point of $`K`$, with $`\lambda\ge 0`$. Suppose $`\lambda = 0`$, and fix $`u_0\in S`$. For any $`y_0\in Y`$ and $`v\in S`$, setting $`z_{y_0} = v - u_0`$ and $`z_y = 0`$ ($`y\ne y_0`$) puts $`(z,t)\in K`$ for large $`t`$ (using $`u=u_0`$), giving $`a_{y_0}(v - u_0)\ge 0`$; swapping $`u_0`$ and $`v`$ gives $`a_{y_0}(u_0 - v)\ge 0`$, so $`a_{y_0}(v - u_0) = 0`$. For any $`(z,t)\in K`$ witnessed by $`u\in S`$, writing $`z_y = ((z_y+u)-u_0) - (u-u_0)`$ forces $`\Lambda(z,t) = 0`$ identically on $`K`$, contradiction.

Thus $`\lambda > 0`$. Normalizing $`\lambda = 1`$ and substituting $`z_y = x_y - u`$ gives
``` math
\sum_{y\in Y} \bigl(p_y L_y(x_y) + a_y(x_y)\bigr) - \Bigl(\sum_{y\in Y} a_y\Bigr)(u) \ge b \qquad \forall x\in S^Y,\; u\in S.
```
Put $`\bar{a} = \sum_y a_y`$, $`M = \sum_y p_y > 0`$, and $`a'_y = a_y - \frac{p_y}{M}\bar{a}`$, so $`\sum_y a'_y = 0`$ on $`E`$. For any $`x\in S^Y`$, convexity of $`S`$ places the barycenter $`u = \frac{1}{M}\sum_y p_y x_y`$ in $`S`$; substituting this $`u`$ gives $`\sum_y(p_y L_y(x_y) + a'_y(x_y)) \ge b`$ for independent $`x_y\in S`$. Let $`m_y = \inf_{v\in S}(p_y L_y(v) + a'_y(v))`$, so $`\sum_y m_y \ge b`$. Setting $`g_y = -a'_y/p_y`$ and $`c_y = m_y/p_y`$ (using $`p_y > 0`$) yields $`D\le L`$ on $`S`$, $`G_D(p) = -\sum_y a'_y = 0`$, and $`b\le V_D(p)\le\inf_S R_p = b`$.

*Part 2.* Whenever $`G_D(s) = 0`$, $`R_s(u) - V_D(s) = \sum_y s_y(L_y(u) - D_y(u))`$ with nonnegative slacks $`L_y - D_y \ge 0`$, immediately yielding the comparison inequality. Since $`p>0`$, every $`q\in\mathbb{R}_+^Y`$ satisfies $`q\le C p`$ for some $`C>0`$, so minimizing sequences at $`p`$ simultaneously minimize at $`q`$, giving $`\inf_S R_q = V_D(q)`$. If $`r>0`$ is balanced and $`u^*`$ minimizes $`R_r`$, then $`R_r(u^*) = V_D(r)`$ forces $`R_q(u^*) = V_D(q)`$ for every balanced $`q`$. Under calibration, for any finite set $`F`$ of balanced promised laws with gaps $`\varepsilon_i>0`$, choosing $`u\in S`$ with $`R_p(u) - V_D(p) < \min_{i\in F}(\varepsilon_i/C_i)`$ places $`u`$ inside all strict calibration sublevels simultaneously, so $`\psi(u)\in\bigcap_{i\in F}\Gamma_i`$.

*Part 3.* If $`\dim V = 0`$ the claim is trivial; otherwise, for any nonzero $`x\in V`$ with opposite witnesses $`p_i = p + tTx`$ and $`p_j = p - sTx`$, writing $`p = \frac{s}{s+t}p_i + \frac{t}{s+t}p_j`$ gives $`\inf_S R_p > -\infty`$. Part 1 provides a panel $`D`$ balanced at $`p`$. If $`x\in V\setminus\{0\}`$ satisfied $`G_D(Tx) = 0`$, then $`G_D(p_i) = G_D(p_j) = 0`$; attained elicitation transfers a minimizer from $`p_i`$ to $`p_j`$, while calibration produces a common action in $`\Gamma_i\cap\Gamma_j`$, both contradicting $`\Gamma_i\cap\Gamma_j = \varnothing`$. Thus $`G_D\circ T: V\to E^*`$ is injective, giving $`\dim V \le \dim E^* = \dim E`$. ◻

</div>

## Identifiable Elicitation Dimension $`1`$ vs. Convex Dimension $`K-1`$

Theorem [2](PAPER.pdf#page=6) below motivates the deleted-center technique sharply by placing two facts on equal footing: on the constructed promise $`\mathcal{U}\subset\Delta_K^\circ`$, *one* identifiable scalar report works on the entire family (via a continuous nonnegative piecewise-polynomial score and Borel identifier), yet *any* convex surrogate on $`\mathcal{U}`$ requires $`K-1`$ coordinates. On the full simplex, regular oriented scalar identifications integrate to $`1`$-dimensional convex losses (Finocchiaro and Frongillo, 2018); deleting a single positive center breaks that equivalence maximally, even on a finite union of open boxes with a uniform mode margin. Moreover, every *finite* subset of $`\mathcal{U}`$ admits a $`1`$-dimensional convex surrogate, because a separating linear projection onto $`\mathbb{R}`$ makes any finite subset easy—though that one-dimensional convex solution may change with the subset, so no finite subexperiment can witness the global $`K-1`$ obstruction.

Geometrically, we delete a positive center $`p^0`$ whose coordinates sit at distinct deficits $`b_i = i`$ below a common level $`C`$, and assign each label $`i`$ its own open excess band $`U_i\subset (0,1)`$ accumulating at $`0`$ (pairwise disjoint across $`i`$). Along any zero-sum ray $`p^0 + tx`$, the first coordinates to cross $`C`$ maximize $`x_j/b_j`$, and just past crossing, the maximizer $`i`$ with largest deficit $`b_i`$ has the largest actual excess $`b_i e`$ ($`e\in U_i`$) and becomes the strict mode. Compactness of the direction sphere extracts finitely many open boxes inside these patches covering every ray, forcing convex dimension $`K-1`$ via Theorem [1](PAPER.pdf#page=5); yet because each patch tags its winner’s excess into a label-specific band $`U_i`$, a single real coordinate laid out in disjoint label charts suffices both to elicit and to identify the mode.

<div id="thm:gap" class="theorem">

**Theorem 2** (Maximal gap on a finite union of open boxes). *For every $`K\ge 2`$, there exists a finite union $`\mathcal{U}\subset\Delta_K^\circ`$ of relatively open, full-dimensional sup-norm balls in the positive $`K`$-simplex, with a uniform margin $`\delta > 0`$ such that $`p_{w(p)} - p_j \ge \delta`$ for all $`j\ne w(p)`$ even on the ball closures, satisfying:*

1.  ***(Scalar identifiable report on the full family).** Mode $`w(p)`$ on $`\mathcal{U}`$ factors through a uniquely elicited, uniquely identified scalar statistic $`s:\mathcal{U}\to\mathbb{R}`$: there exist a continuous, nonnegative, piecewise-polynomial loss $`L_y:\mathbb{R}\to\mathbb{R}_+`$, a Borel identification function $`V_y:\mathbb{R}\to\mathbb{R}`$, and a Borel link $`\psi:\mathbb{R}\to[K]`$ such that for every $`p\in\mathcal{U}`$, $`\mathop{\mathrm{arg\,min}}_{r\in\mathbb{R}}\mathbb{E}_p[L_Y(r)] = \{s(p)\}`$, $`\{r\in\mathbb{R}: \mathbb{E}_p[V_Y(r)]=0\} = \{s(p)\}`$, $`\psi(s(p)) = w(p)`$, and $`(L,\psi)`$ is calibrated for mode on $`\mathcal{U}`$. No constant statistic suffices.*

2.  ***(Subset-dependent $`1`$D convex solutions on finite subsets).** Every finite subset of $`\mathcal{U}`$ admits an attained and calibrated convex surrogate in dimension $`1`$ (via a separating linear projection, which may vary with the finite subset).*

3.  ***(Global convex lower bound $`K-1`$).** Both the attained convex elicitation dimension and convex calibration dimension of mode on $`\mathcal{U}`$ are exactly $`K-1`$, even over arbitrary convex report domains $`S\subseteq E`$.*

</div>

<div class="proof">

*Proof.* Work on the constant-mass hyperplane $`\sum_j p_j = M := \sum_i p^0_i`$, where $`b_i = i`$ ($`i=1,\dots,K`$), $`C = 3\sum_i b_i`$, and deleted center $`p^0_i = C - b_i > 0`$; rescaling by $`1/M`$ preserves all conclusions. Using a pairing bijection $`\pi: [K]\times\mathbb{N}\to \mathbb{N}`$, define pairwise disjoint open sets $`U_i = \bigcup_{n\in\mathbb{N}}\bigl(\frac{1}{\pi(i,n)+2}, \frac{1}{\pi(i,n)+1}\bigr)\subset (0,1)`$, each accumulating at $`0`$. Let $`e_j(p) = (p_j - C)/b_j`$ and define the open set $`\mathrm{Patch}_i`$ by: (a) $`p_j > 0`$ for all $`j`$; (b) $`e_i(p)\in U_i`$; (c) $`p_j < p_i`$ for all $`j\ne i`$; and (d) for every $`j`$, either $`p_j < C`$ or $`e_j(p)\in U_i`$.

*Ray hitting and finite cover.* For any nonzero $`x\in\mathbb{R}^K`$ with $`\sum_j x_j = 0`$, let $`a = \max_j (x_j/b_j) > 0`$, let $`i`$ have the largest deficit $`b_i`$ among maximizers, and put $`t_0 = 1/a`$. Pick $`e\in U_i`$ small enough that $`(1+e)t_0 x_j < b_j`$ for all non-maximizers, and set $`p = p^0 + (1+e)t_0 x`$. Maximizing coordinates equal $`C + b_j e < C + b_j`$ (so $`e_j(p) = e\in U_i`$ and $`i`$ is the unique strict maximum); non-maximizing coordinates lie below $`C`$. Since $`\sum_j(C + b_j - p_j) = 2\sum_k b_k`$, every $`p_j \ge C + b_j - 2\sum_k b_k > 0`$. Thus $`p\in\mathrm{Patch}_i`$ and $`x_i > 0`$. Surround each ray witness by a sup-norm open ball $`B`$ with $`\overline{B}\subset\mathrm{Patch}_i`$. Each $`B`$ sees an open set of unit zero-sum directions; compactness of the unit sphere extracts finitely many balls $`B_1,\dots,B_N`$ meeting every ray. Compactness of $`\overline{B}_\ell\subset\mathrm{Patch}_{w_\ell}`$ gives a uniform margin $`\delta > 0`$. Opposite rays $`\pm x`$ hit winners with opposite signs of $`x_k`$, so their modes are disjoint (in particular, since $`K\ge 2`$, $`w`$ is nonconstant on $`\mathcal{U}`$ and no constant statistic suffices); Theorem [1](PAPER.pdf#page=5)(3) yields $`\dim E \ge K-1`$, matched by least squares on $`(p_j - p_1)_{j\ne 1}`$. Any finite subset admits a separating linear functional (a projection into $`\mathbb{R}`$ taking distinct values on the finitely many laws), hence a $`1`$-dimensional squared loss with locally constant link.

*Scalar witness.* Set charts $`a_i = 3(i-1)`$, tent gates $`g_i(r) = \max(0, \min(1, r-a_i+1, a_i+2-r))\in[0,1]`$, and forecasts $`v_i(r) = C + b_i(r - a_i)`$. The supports $`(a_i-1, a_i+2)`$ are disjoint, with $`g_i = 1`$ on $`[a_i, a_i+1]`$. Set $`\psi(r) = j`$ if $`g_j(r)>0`$ (else $`1`$), $`s(p) = a_i + e_i(p)`$ on $`\mathrm{Patch}_i`$, and
``` math
L_y(r) = M + \sum_{k=1}^K g_k(r)\Bigl(\frac{v_k(r)^2}{M} - 2 v_k(r)\mathbf{1}_{y=k}\Bigr).
```
At most one gate $`g_j(r)`$ ($`j=\psi(r)`$) is positive, and $`g_j(r)>0`$ implies $`r-a_j > -1`$, hence $`v_j(r) > C - b_j > 0`$; thus $`L_y(r) \ge M + g_j(r)\bigl((v_j(r)-M)^2/M - M\bigr) \ge (1-g_j(r))M \ge 0`$. For $`p\in\mathrm{Patch}_i`$ and $`j = \psi(r)`$, direct expansion gives $`R_p(r) = M^2 + g_j(r)\bigl((v_j(r)-p_j)^2 - p_j^2\bigr)`$, whence
``` math
R_p(r) - R_p(s(p)) = g_j(r)\bigl(v_j(r) - p_j\bigr)^2 + \bigl(1 - g_j(r)\bigr)p_j^2 + \bigl(p_i^2 - p_j^2\bigr).
```
Every term is nonnegative: wrong labels incur excess at least $`p_i^2 - p_j^2 > 0`$ (proving calibration), and if $`j=i`$ with $`r\ne s(p)`$ either $`g_i(r)<1`$ or $`v_i(r)\ne p_i`$, proving uniqueness of $`s(p)`$. Finally, set $`V_y(r) = v_j(r)/M - \mathbf{1}_{y=j}`$ when $`j=\psi(r)`$ and $`r - a_j\in U_j`$, and $`V_y(r) = 1`$ otherwise. When $`r-a_j\notin U_j`$, $`\sum_y p_y V_y(r) = M > 0`$; when $`r-a_j\in U_j`$, $`\sum_y p_y V_y(r) = v_j(r) - p_j = 0`$ iff $`e_j(p) = r - a_j \in U_j`$, which forces $`p_j > C`$, hence $`e_j(p)\in U_i`$ by condition (d), hence $`j = i`$ by disjointness of $`U_i`$ and $`U_j`$, and $`r = s(p)`$. ◻

</div>

# Exact Geometric Characterizations

We now turn to the second geometric job: characterizing *exactly* when an arbitrary experiment $`(P,\Gamma)`$ admits a convex surrogate in dimension $`d`$, without assuming polyhedral embeddings.

#### Worked intuition before the sparse-panel details.

Suppose three binary laws $`p_1 = (0.8, 0.2)`$, $`p_2 = (0.5, 0.5)`$, $`p_3 = (0.2, 0.8)`$ have admissible actions $`\Gamma_1 = \{1\}`$, $`\Gamma_2 = \{1,2\}`$, $`\Gamma_3 = \{2\}`$, and we test $`d=1`$. Placing one mark $`(u_i, h_i)\in\mathbb{R}\times\mathbb{R}^2`$ per law—say sites $`u_1 = -1`$, $`u_2 = 0`$, $`u_3 = 1`$ with heights $`h_i = (L_0(u_i), L_1(u_i))`$—determines the largest convex function $`f_y`$ on $`\mathop{\mathrm{conv}}\{u_i\} = [-1,1]`$ bounded above by the marks $`h_{iy}`$, obtained as the lower convex hull of $`\{(u_i, h_{iy})\}`$ separately for each outcome $`y`$. Calibration holds iff no point $`x\in[-1,1]`$ falls simultaneously below the target sublevels of a *forbidden* subset of laws (here $`\{1,3\}`$, since $`\Gamma_1\cap\Gamma_3 = \varnothing`$). On full $`\mathbb{R}^d`$, whenever a finite forbidden family of convex strict sublevels has empty intersection, Helly’s theorem witnesses empty intersection already on a subfamily $`T`$ of at most $`d+1`$ laws ($`|T|\le 2`$ in $`\mathbb{R}^1`$), and convex duality converts each such empty intersection into a single cut affine panel $`D_T`$ balanced at a positive mixture $`q_T = \sum_{i\in T} w_i p_i`$. Taking the pointwise maximum of the floor panels and at most $`\sum_{k=1}^{d+1}\binom{m}{k}`$ cut panels yields an explicit polyhedral surrogate.

## One Mark per Law on Arbitrary Convex Report Domains

A *marking* in $`E`$ assigns to each $`i\in I`$ a site $`u_i\in E`$ and height vector $`h_i\in\mathbb{R}^Y`$. Set $`H = \mathop{\mathrm{conv}}\{u_i : i\in I\}`$, and for each $`y\in Y`$ define the lower vertical hull
``` math
f_y(x) = \inf\bigl\{t\in\mathbb{R}: (x, t)\in \mathop{\mathrm{conv}}\{(u_i, h_{iy}) : i\in I\}\bigr\}, \qquad x\in H.
```
The infimum may use a different convex combination for each outcome $`y`$, sharing only the barycenter $`x`$. Call the marking *regular* if each vertical fiber over $`x\in H`$ is bounded below. Write $`B_i(x) = \sum_y p_{iy} f_y(x)`$ and $`c_i = p_i\cdot h_i`$. Say the marking *covers levels* $`(t_i)_{i\in I}`$ if for every $`x\in H`$, there exists a common admissible action $`a\in A`$ belonging to $`\Gamma_i`$ for all $`i\in I`$ with $`B_i(x)\le t_i`$.

<div id="thm:marks" class="theorem">

**Theorem 3** (Marking characterization). *Let $`I`$ be nonempty, $`p_i\in\mathbb{R}_+^Y`$, and $`\Gamma_i\subseteq A`$ arbitrary.*

1.  *$`(P,\Gamma)`$ admits attained convex indirect elicitation on some nonempty convex $`S\subseteq E`$ if and only if there exists a regular marking $`(u_i, h_i)`$ in $`E`$ covering levels $`c_i = p_i\cdot h_i`$ with $`\inf_{x\in H} B_i(x) \ge c_i`$ for all $`i\in I`$.*

2.  *$`(P,\Gamma)`$ admits a convex calibrated surrogate on some nonempty convex $`S\subseteq E`$ if and only if there exists a regular marking $`(u_i, h_i)`$ in $`E`$ covering some levels $`t_i > c_i`$ with $`\inf_{x\in H} B_i(x) > -\infty`$ for all $`i\in I`$.*

</div>

<div class="proof">

*Proof.* ($`\Rightarrow`$) Given $`(S, L, \psi)`$, let $`u_i\in S`$ be a minimizer of $`R_i`$ (part 1) or a calibration anchor with gap $`\varepsilon_i>0`$ (part 2), and put $`h_{iy} = L_y(u_i)`$. Then $`H = \mathop{\mathrm{conv}}\{u_i\}\subseteq S`$. By convexity of $`L_y`$, every $`(x,t)\in\mathop{\mathrm{conv}}\{(u_i, h_{iy})\}`$ satisfies $`L_y(x)\le t`$, so $`L_y(x)\le f_y(x)`$ on $`H`$ (giving regularity) and $`R_i(x)\le B_i(x)`$. Also $`f_y(u_i)\le h_{iy}`$, so $`B_i(u_i)\le c_i = R_i(u_i)`$. In part 1, $`c_i = \inf_S R_i \le R_i(x) \le B_i(x)`$, and $`B_i(x)\le c_i`$ implies $`R_i(x)\le c_i`$, hence $`\psi(x)\in\Gamma_i`$. In part 2, taking $`t_i = c_i + \varepsilon_i/2`$ gives $`\inf_H B_i \ge \inf_S R_i > -\infty`$, and $`B_i(x)\le t_i`$ implies $`R_i(x) < c_i + \varepsilon_i`$, forcing $`\psi(x)\in\Gamma_i`$.

($`\Leftarrow`$) For a regular marking, every fiber over $`x\in H`$ is nonempty and bounded below, so $`f_y: H\to\mathbb{R}`$ is finite. Mixing $`\varepsilon`$-near-infimum witnesses for two points $`x, x'\in H`$ and letting $`\varepsilon\downarrow 0`$ shows $`f_y`$ is convex on $`H`$ (avoiding any boundary-jump artifact from taking a closed convex hull). Pick $`\psi(x)`$ to be a common admissible action for $`\{i : B_i(x)\le t_i\}`$. In part 1 ($`t_i=c_i`$), $`B_i(u_i)\le c_i\le \inf_H B_i`$, so $`u_i`$ minimizes $`B_i`$ and every minimizer satisfies $`B_i(x)\le c_i`$, giving $`\psi(x)\in\Gamma_i`$. In part 2, $`B_i`$ is bounded below on $`H`$, $`B_i(u_i)\le c_i`$, and any $`x\in H`$ with $`\psi(x)\notin\Gamma_i`$ satisfies $`B_i(x) > t_i \ge B_i(u_i) + (t_i - c_i)`$. ◻

</div>

## Exact Affine Duality and Sparse Panel Characterizations on $`\mathbb{R}^d`$

Recall that an *affine panel* $`D = (g, c)`$ consists of slopes $`g_y\in E^*`$ and intercepts $`c_y\in\mathbb{R}`$ ($`y\in Y`$), defining $`D_y(u) = c_y + g_y(u)`$, *price* $`G_D(p) = \sum_y p_y g_y \in E^*`$, and *value* $`V_D(p) = \sum_y p_y c_y \in\mathbb{R}`$. Thus $`\sum_y p_y D_y(u) = V_D(p) + G_D(p)(u)`$. Say $`D`$ *minorizes* $`L`$ if $`D_y(u)\le L_y(u)`$ for all $`y, u`$, and *respects* $`(u_i, h_i)`$ if $`D_y(u_i)\le h_{iy}`$ for all $`i,y`$.

<div id="lem:dual" class="lemma">

**Lemma 1** (Exact affine dual). *Let $`L`$ be a full-space convex loss on $`E=\mathbb{R}^d`$ and $`p\in\mathbb{R}_+^Y`$. If $`R_p(u)\ge b`$ for all $`u\in E`$, then there exists an affine panel $`D`$ minorizing $`L`$ with $`G_D(p)=0`$ and $`V_D(p)\ge b`$.*

</div>

<div class="proof">

*Proof.* Set $`F(x) = \sum_y p_y L_y(x_y)`$ on $`E^Y`$ and let $`\Omega = \{(x,t)\in E^Y\times\mathbb{R}: \exists u\in E,\; F(x + (u,\dots,u)) < t\}`$. Then $`\Omega`$ is open and convex, and $`(0,b)\notin\Omega`$. Separating $`(0,b)`$ from $`\Omega`$ gives nonzero $`(a,\lambda)\in (E^Y)^*\times\mathbb{R}`$ with $`\sum_y a_y(x_y) + \lambda t \ge \lambda b`$ on $`\Omega`$. Since $`(0,t)\in\Omega`$ for $`t > F(0)`$, $`\lambda \ge 0`$; if $`\lambda=0`$, finiteness of $`F`$ puts every $`x\in E^Y`$ in $`\Omega`$ for large $`t`$, forcing $`a=0`$, contradiction. Thus $`\lambda > 0`$. Normalizing $`\lambda = 1`$ gives $`F(x+(u,\dots,u)) + \sum_y a_y(x_y) \ge b`$ for all $`x\in E^Y, u\in E`$. Replacing $`x`$ by $`x - (u,\dots,u)`$ shows $`\sum_y a_y(u)`$ is bounded above on $`E`$, hence $`\sum_y a_y = 0`$. Setting $`u=0`$ yields $`\sum_y(p_y L_y(x_y) + a_y(x_y)) \ge b`$ for independent $`x_y\in E`$. Thus each $`m_y = \inf_{v\in E}(p_y L_y(v) + a_y(v))`$ is finite and $`\sum_y m_y \ge b`$. For $`p_y > 0`$, set $`g_y = -a_y/p_y`$, $`c_y = m_y/p_y`$. For $`p_y = 0`$, boundedness forces $`a_y = 0`$ and $`m_y = 0`$; pick any supporting affine minorant $`D_y \le L_y`$. Then $`D \le L`$, $`G_D(p) = -\sum_y a_y = 0`$, and $`V_D(p) = \sum_y m_y \ge b`$. ◻

</div>

Call $`S\subseteq I`$ *forbidden* if $`\bigcap_{i\in S}\Gamma_i = \varnothing`$. Say $`\Gamma`$ has the *finite-witness property* if every forbidden $`S\subseteq I`$ contains a finite forbidden subset (automatic whenever $`I`$ or $`A`$ is finite, or $`A`$ is compact with closed $`\Gamma_i`$).

<div id="thm:panels" class="theorem">

**Theorem 4** (Affine-panel and portfolio characterizations on $`\mathbb{R}^d`$). *Let $`I`$ be nonempty, $`p_i\in\mathbb{R}_+^Y`$, and $`E=\mathbb{R}^d`$.*

1.  ***(Sparse cuts under finite witness).** Assume $`\Gamma`$ has the finite-witness property. A full-space calibrated convex surrogate exists in $`\mathbb{R}^d`$ iff there exist: (a) a marking $`(u_i, h_i)_{i\in I}`$ and thresholds $`b_i > p_i\cdot h_i`$; (b) floor panels $`D_i`$ ($`i\in I`$) with $`G_{D_i}(p_i)=0`$; and (c) a family $`\mathcal{C}`$ of nonempty finite cuts $`T\subseteq I`$ with $`|T|\le d+1`$ such that every finite forbidden subset of $`I`$ contains some $`T\in\mathcal{C}`$, together with nonzero $`w\in\mathbb{R}_+^T`$ and panels $`D_T`$ satisfying
    ``` math
    q_T = \sum_{i\in T} w_i p_i, \qquad G_{D_T}(q_T) = 0, \qquad V_{D_T}(q_T) \ge \sum_{i\in T} w_i b_i;
    ```
    such that every panel in $`\{D_i\}\cup\{D_T\}`$ respects every mark $`(u_j, h_j)`$ and the panel family is pointwise bounded above at each $`(y, u)`$ (automatic when $`I`$ is finite). In particular, for $`m = |I|`$ laws, calibration in $`\mathbb{R}^d`$ is always realizable by a convex polyhedral surrogate with at most $`m + \sum_{k=1}^{d+1}\binom{m}{k}`$ affine pieces per outcome.*

2.  ***(Arbitrary action spaces via compact-Helly portfolios).** Without the finite-witness assumption, call a marking $`(u_i, h_i)`$, floor panels $`D_i`$ ($`G_{D_i}(p_i)=0`$), and a book $`\mathcal{B}`$ of panels that is pointwise bounded above at each $`(y,u)`$, contains all $`D_i`$, and respects all marks a *portfolio*. Say it separates levels $`(b_i)_{i\in I}`$ if for every forbidden $`S\subseteq I`$ (possibly infinite) and every integer $`n\ge 0`$, there exist at most $`d+1`$ pairs $`(i_k, D^{(k)})\in S\times\mathcal{B}`$ whose closed halfspaces $`\{u\in E : V_{D^{(k)}}(p_{i_k}) + G_{D^{(k)}}(p_{i_k})(u)\le b_{i_k}\}`$ have empty intersection in $`\overline{B}(0,n)`$. Then full-space attained elicitation holds iff a portfolio with $`V_{D_i}(p_i)\ge p_i\cdot h_i`$ separates $`b_i = p_i\cdot h_i`$; full-space calibration holds iff a portfolio separates some $`b_i > p_i\cdot h_i`$.*

</div>

<div class="proof">

*Proof.* *Part 1 ($`\Leftarrow`$).* Set $`L_y(u) = \sup_D D_y(u)`$ over all floor and cut panels. Floors give $`\inf R_i \ge V_{D_i}(p_i)`$, and marks give $`R_i(u_i)\le p_i\cdot h_i < b_i`$. If $`S(u) = \{i : R_i(u) < b_i\}`$ were forbidden, finite witness would produce a finite forbidden subset containing a cut $`T\in\mathcal{C}`$; weighting by $`w`$ would give $`R_{q_T}(u) < \sum_{i\in T} w_i b_i \le V_{D_T}(q_T) \le R_{q_T}(u)`$, contradiction. Choosing $`\psi(u)\in\bigcap_{i\in S(u)}\Gamma_i`$ calibrates $`L`$. For $`|I|=m`$, there are at most $`m + \sum_{k=1}^{d+1}\binom{m}{k}`$ panels.

*Part 1 ($`\Rightarrow`$).* Given $`(L,\psi)`$ with anchors $`u_i`$ and margins $`\varepsilon_i>0`$, set $`h_{iy} = L_y(u_i)`$ and $`b_i = R_i(u_i) + \varepsilon_i`$. Lemma [1](PAPER.pdf#page=8) extracts floor panels $`D_i \le L`$. For any finite forbidden $`S\subseteq I`$, the convex strict sublevels $`\{u : R_i(u)<b_i\}`$ ($`i\in S`$) have empty intersection; Helly’s theorem extracts a subset $`T\subseteq S`$ with $`|T|\le d+1`$ and empty sublevel intersection. Separating $`(b_i)_{i\in T}`$ from the open convex upper image $`\{z\in\mathbb{R}^T : \exists u,\; \forall i\in T,\; R_i(u) < z_i\}`$ gives nonzero $`w\in\mathbb{R}_+^T`$ with $`R_{q_T} \ge \sum_{i\in T} w_i b_i`$ globally, and Lemma [1](PAPER.pdf#page=8) supplies $`D_T \le L`$. Every panel minorizes $`L`$, hence respects all marks and is bounded above by $`L`$.

*Part 2.* ($`\Leftarrow`$) Set $`L_y(u) = \sup_{D\in\mathcal{B}} D_y(u)`$ (finite since $`D_i\in\mathcal{B}`$ makes $`\mathcal{B}`$ nonempty and pointwise bounded above); floor panels give $`R_i(u)\ge V_{D_i}(p_i)`$ and marks give $`R_i(u_i)\le p_i\cdot h_i`$. Every $`u\in E`$ lies in some $`\overline{B}(0,n)`$, so $`\{i : R_i(u)\le b_i\}`$ cannot be forbidden; selecting a common action $`\psi(u)`$ gives attained elicitation when $`V_{D_i}(p_i)\ge p_i\cdot h_i = b_i`$ and calibration when $`b_i > p_i\cdot h_i`$. ($`\Rightarrow`$) Take $`\mathcal{B}= \{D : D\le L\}`$ with minimizers $`u_i`$ (or calibration anchors with $`b_i = R_i(u_i) + \varepsilon_i/2`$). At every $`u\in E`$, independent supporting hyperplanes of each $`L_y`$ at $`u`$ assemble into one panel $`D\in\mathcal{B}`$ touching $`L_y(u)`$ for all $`y`$, so intersecting $`\{u : V_D(p_i)+G_D(p_i)(u)\le b_i\}`$ over $`D\in\mathcal{B}`$ yields $`\{u : R_i(u)\le b_i\}`$. Intersecting with the compact ball $`\overline{B}(0,n)`$ over any forbidden $`S`$ gives an empty intersection of compact convex sets; compact Helly extracts at most $`d+1`$ witnessing pairs. ◻

</div>

<div class="remark">

*Remark 1*. For a finite experiment of $`m`$ laws with rational entries, Theorem [4](PAPER.pdf#page=9)(1) reduces calibration in $`\mathbb{R}^d`$ to a finite disjunction of linear/bilinear real-algebraic systems. Unlike polyhedral embeddings, the piece bound scales with the number of *laws* tested rather than outcomes, and the envelope may alter conditional Bayes risks while preserving conditional correctness and strict gaps.

</div>

# Exact Dimensions for Linear Decisions

Consider a finite nonempty action set $`A`$ with linear rewards $`R_a(p) = \sum_y p_y r_{a,y}`$, admissible sets $`\Gamma(p) = \mathop{\mathrm{arg\,max}}_{a\in A} R_a(p)`$, reference action $`a_0\in A`$, and difference map $`(Dp)_a = R_a(p) - R_{a_0}(p)`$.

<div id="prop:linear" class="proposition">

**Proposition 1** (Linear-reward rank, channel pullback, and outcome merging).

1.  *Suppose $`Dp^0 = 0`$ at some $`p^0\in\mathbb{R}_{>0}^Y`$. On any positive-constant-mass experiment containing at least one strictly positive point on every ray $`p^0 + tx`$ ($`t>0`$) with $`\sum_y x_y = 0`$ and $`Dx\ne 0`$—in particular on $`\Delta_Y`$, or (when $`\mathop{\mathrm{rank}}D \ge 1`$) on $`\Delta_Y^\circ`$ with the entire all-actions-tied locus deleted—both convex dimensions equal $`\mathop{\mathrm{rank}}D`$.*

2.  *Any stochastic channel preserving $`\Gamma`$ pulls back a convex surrogate without increasing dimension. In particular, if two distinct outcomes $`y_0, y_1\in Y`$ each tie all actions ($`De_{y_0} = De_{y_1} = 0`$), restricting to the face $`\{p_{y_0} = 0\}`$ preserves the exact convex dimension.*

</div>

<div class="proof">

*Proof.* (On the full simplex, part 1 also follows from Ramaswamy and Agarwal, 2016, Theorems 12 and 16.) For the upper bound, least squares on a basis of $`\mathop{\mathrm{im}}D`$ reconstructs all action differences continuously, so strict comparisons persist in a neighborhood. For the lower bound, pick a linear right inverse $`U:\mathop{\mathrm{im}}D\to\mathbb{R}^Y`$ and set $`T(v) = U(v) - \frac{\sum_y U(v)_y}{\sum_y p^0_y}p^0`$, so $`\sum_y T(v)_y = 0`$ and $`DT(v) = v`$. For $`v\ne 0`$, $`D(p^0+tT(v)) = tv`$ and $`D(p^0-sT(v)) = -sv`$ have disjoint maximizers, so restricting to the strictly positive subexperiment and applying Theorem [1](PAPER.pdf#page=5)(3) gives $`\dim E \ge \mathop{\mathrm{rank}}D`$. For part 2, redirecting mass from $`y_0`$ to $`y_1`$ maps $`\Delta_Y`$ onto $`\{p_{y_0}=0\}`$ while preserving all reward differences, yielding the lower bound by pullback; restriction gives the upper bound. ◻

</div>

## Learning to Rank

Let $`X`$ be a set of $`n`$ items, $`A`$ the permutations of $`X`$, and $`Y = 2^X`$ the binary relevance subsets. On the full simplex $`\Delta_{2^X}`$, the exact dimensions $`n-1`$ (binary NDCG), $`n+\binom{n}{2}-2`$ (MAP), and $`2^n-n-1`$ (MRR) below were established by *Ranking is Not Scoring* (Anonymous Authors, ICLR 2027, Theorem 6 and Table 1); Theorem [5](PAPER.pdf#page=10) proves them via Proposition [1](PAPER.pdf#page=10), extends them to general strictly decreasing discounts and nonzero size normalizers, shows that all three survive deletion of the entire all-actions-tied locus as well as restriction to $`\{p_\varnothing = 0\}`$, and supplies machine-checked Lean 4 (`--trust=0`) proofs.

<div id="thm:ranking" class="theorem">

**Theorem 5** (Exact ranking dimensions). *On the full simplex $`\Delta_{2^X}`$, on the nonempty-relevance face $`\{p_\varnothing = 0\}`$, and (for $`n\ge 2`$) on the interior with the all-actions-tied locus deleted (at $`n=1`$ only one permutation exists, so all actions tie everywhere and the dimension is $`0`$):*

1.  ***(Binary DCG and NDCG).** For any strictly decreasing discounts $`d_1 > \dots > d_n`$ and nonzero size normalizers $`u_k\ne 0`$ for $`k\ge 1`$ (including $`u_k = 1/\mathop{\mathrm{IDCG}}(k)`$, with empty-relevance gain $`0`$), the exact convex dimension for $`n\ge 1`$ is $`n-1`$.*

2.  ***(Mean average precision).** For $`n\ge 2`$, the exact convex dimension of MAP (crediting a relevant item at rank $`k`$ by its running precision divided by $`|y|`$, and $`0`$ when $`y=\varnothing`$) is $`n + \binom{n}{2} - 2`$.*

3.  ***(First-hit rewards and MRR).** For any strictly decreasing discount $`d_1 > \dots > d_n`$ crediting only the first relevant item (in particular MRR, $`d_k=1/k`$), the exact convex dimension for $`n\ge 1`$ is $`2^n - (n+1)`$.*

</div>

<div class="proof">

*Proof.* Write $`S_k = \{x_1,\dots,x_k\}`$ ($`S_0=\varnothing`$, $`S_n=X`$) for the $`k`$-th prefix of a permutation $`\sigma=(x_1,\dots,x_n)`$. A prefix score $`\sum_{k=1}^{n-1} H(S_k)`$ ties all permutations iff $`H`$ is constant on each layer $`|S|=k`$ ($`1\le k\le n-1`$): swapping adjacent items alters one prefix, and single-item swaps connect every layer. Discrete summation by parts gives
``` math
\sum_{k=0}^{n-1} d_{k+1}\bigl(V(y, S_{k+1}) - V(y, S_k)\bigr) = \sum_{k=1}^{n-1} (d_k - d_{k+1}) V(y, S_k) + d_n V(y, X) - d_1 V(y, \varnothing).
```
The boundary terms are independent of $`\sigma`$, and $`d_k - d_{k+1} > 0`$ preserves layer constancy on $`1\le k\le n-1`$.

For active sizes $`J\subseteq\{1,\dots,n\}`$ and nonzero normalizers $`u_k\ne 0`$ (taking $`u_0=1`$, which never enters the increments since $`|y\cap S|=0`$ when $`y=\varnothing`$), the atomwise potential $`V_J(y, S) = u_{|y|}\sum_{j\in J}\binom{|y\cap S|}{j}`$ has expectation $`\sum_{T\subseteq S,\, |T|\in J} M_T(p)`$ where $`M_T(p) = \mathbb{E}_p[u_{|Y|}\mathbf{1}_{T\subseteq Y}]`$. The map $`p\mapsto (M_T(p))_{|T|\in J}`$ is surjective, and triangular subset summation preserves layer constancy in both directions (layers $`0`$ and $`n`$ are singletons and automatically constant), leaving $`\sum_{j\in J}(\binom{n}{j}-1)`$ independent dimensions with a uniform-law tie. Taking $`J=\{1\}`$ gives DCG/NDCG at $`n-1`$; taking $`J=\{1,2\}`$, $`d_k=1/k`$, $`u_k=1/k`$ ($`k\ge 1`$) gives AP—since adding an $`(h+1)`$-st hit increments $`h+\binom{h}{2}`$ by $`h+1`$—at $`(n-1) + (\binom{n}{2}-1) = n + \binom{n}{2} - 2`$. For first-hit rewards, $`V(y, S) = -\mathbf{1}_{S\cap y=\varnothing}`$ has expectation $`-\sum_{T\subseteq S^c} p_T`$; constancy on layers $`1\le |S|\le n-1`$ together with the singleton layers $`0`$ and $`n`$ forces constancy of the subset-zeta transform on all $`n+1`$ layers, hence $`p_T`$ depends only on $`|T|`$ by Möbius inversion, leaving $`2^n-(n+1)`$ dimensions. Finally, both $`\varnothing`$ and $`X`$ tie all permutations, so Proposition [1](PAPER.pdf#page=10)(2) preserves all three exact dimensions on $`\{p_\varnothing = 0\}`$. ◻

</div>

## Structured Prediction with Overlapping Factors

<div id="thm:agreement" class="theorem">

**Theorem 6** (Overlapping hypergraph agreement). *For any hypergraph $`\mathcal{H}\subseteq 2^X`$ with strictly positive weights $`w_T > 0`$ ($`T\in\mathcal{H}`$), the reward $`\sum_{T\in\mathcal{H}} w_T \mathbf{1}_{a\cap T = y\cap T}`$ on $`\Delta_{2^X}`$ (or any subexperiment meeting Proposition [1](PAPER.pdf#page=10)(1)) has exact convex dimension $`\bigl|(\bigcup_{T\in\mathcal{H}} 2^T)\setminus\{\varnothing\}\bigr|`$.*

</div>

<div class="proof">

*Proof.* Expanding each indicator in Walsh characters $`\chi_S(a) = (-1)^{|S\cap a|}`$ yields $`\sum_{S\in\mathcal{F}} \widetilde{w}_S \chi_S(a)\chi_S(y) + \widetilde{w}_\varnothing`$ where $`\mathcal{F}= (\bigcup_{T\in\mathcal{H}} 2^T)\setminus\{\varnothing\}`$ and $`\widetilde{w}_S = \sum_{T\in\mathcal{H}:\, S\subseteq T} w_T 2^{-|T|} > 0`$. Orthogonality of $`\{\chi_S\}`$ yields surjectivity of $`p\mapsto(\mathbb{E}_p[\chi_S(Y)])_{S\in\mathcal{F}}`$, a uniform-law tie, and $`\mathop{\mathrm{rank}}D = |\mathcal{F}|`$. Apply Proposition [1](PAPER.pdf#page=10)(1). ◻

</div>

In particular, Hamming accuracy costs $`n`$, a single full hyperedge costs $`2^n-1`$, and a simple graph $`G`$ without isolated vertices costs $`n+|E(G)|`$.

## Decisions from Fixed-Design Pairwise Feedback

Fix a simple oriented comparison graph $`G = (X, B)`$ with $`n = |X|`$ candidates, $`c`$ connected components (counting isolated vertices), and $`|E(G)| = |B| \ge 1`$ edges $`b = (u_b, v_b)`$. Assign strictly positive query masses $`m_b > 0`$ and bias radii $`0 < \rho_b \le m_b`$. For $`x\in\prod_b(-\rho_b, \rho_b)`$, outcomes $`(b, +)`$ and $`(b, -)`$ receive masses $`m_b + x_b`$ and $`m_b - x_b`$, so $`x_b = \frac{1}{2}(p_{b,+} - p_{b,-})`$.

<div id="thm:feedback" class="theorem">

**Theorem 7** (Fixed-design pairwise feedback: Borda vs. Kemeny). *Under any fixed design masses $`m_b > 0`$ and arbitrarily small positive radii $`0 < \rho_b \le m_b`$:*

1.  *For any finite nonempty family of linear rewards $`W_a(x)`$, on $`\prod_b(-\rho_b, \rho_b)`$—or on any constant-mass subexperiment containing all non-tied $`x\in\prod_b(-\rho_b, \rho_b)`$, in particular with the entire all-actions-tied locus deleted whenever $`\mathop{\mathrm{rank}}(W_a - W_{a_0})\ge 1`$—the exact convex dimension is $`\mathop{\mathrm{rank}}(W_a - W_{a_0})`$.*

2.  *Maximizing net signed incident flow $`W_i(x) = \sum_{u_b=i} x_b - \sum_{v_b=i} x_b`$ (Borda winner on the complete graph under uniform masses) has exact convex dimension $`n - c`$ (surviving deletion of the all-actions-tied locus, as $`|E(G)|\ge 1`$ ensures $`n-c\ge 1`$).*

3.  *Kemeny ranking, maximizing $`\sum_{b\in B}\mathop{\mathrm{sgn}}_\sigma(u_b, v_b) x_b`$ (where $`\mathop{\mathrm{sgn}}_\sigma(u,v)=1`$ if $`\sigma`$ ranks $`u`$ before $`v`$, and $`-1`$ otherwise), has exact convex dimension $`|E(G)|`$ (surviving deletion of the all-actions-tied locus).*

*In particular, on the complete graph ($`n\ge 2`$) with uniform design masses, Borda winner costs $`n-1`$ while Kemeny ranking costs $`\binom{n}{2}`$ from the exact same feedback.*

</div>

<div class="proof">

*Proof.* For (1), least squares on a basis of $`\mathop{\mathrm{im}}(W_a - W_{a_0})`$ gives the upper bound. For the lower bound, the fair law $`p^0_{b,\pm} = m_b`$ ($`x=0`$) is strictly positive and ties all actions; picking a linear right inverse $`U:\mathop{\mathrm{im}}(W_a - W_{a_0})\to\mathbb{R}^B`$ and composing with the signed tilt $`x\mapsto(\pm x_b)`$ maps every nonzero $`v\in\mathop{\mathrm{im}}(W_a - W_{a_0})`$ to opposite rays $`p^0 \pm t T(v)`$ that stay strictly inside the bias box for small $`t>0`$, lie outside the all-actions-tied locus (since $`(W_a - W_{a_0})(\pm t U(v)) = \pm t v \ne 0`$), and have disjoint maximizers, so restricting to the strictly positive subexperiment and applying Theorem [1](PAPER.pdf#page=5)(3) yields $`\dim E \ge \mathop{\mathrm{rank}}(W_a - W_{a_0})`$. For (2), $`\sum_i W_i(x) = 0`$ implies $`\mathop{\mathrm{rank}}(W_i - W_{i_0}) = \mathop{\mathrm{rank}}W`$, and the kernel of $`W^\top`$ consists of functions constant on each connected component, giving $`\mathop{\mathrm{rank}}W = n - c`$. For (3), swapping adjacent endpoints $`u_b, v_b`$ in a permutation changes the Kemeny score by $`2x_b`$, so all $`|E(G)|`$ coordinate functionals lie in the span of the differences. ◻

</div>

# Classification with Rejection at Cost $`1/2`$ in Dimension Three

For $`K`$-class classification with rejection at cost $`c = 1/2`$, the conditional target risk is $`C_p(i) = 1 - p_i`$ for $`i\in Y`$ and $`C_p(\bot) = 1/2`$. Place labels on $`\mathbb{R}`$ at codes $`e_i`$ spaced at least $`32`$ apart ($`|e_i - e_j| \ge 32`$ for $`i\ne j`$). A report $`z = (m, h, r)\in\mathbb{R}^3`$ tracks a bracket interval $`[m-h, m+h]`$ via midpoint $`m`$ and half-width $`h`$, plus a signed tie-breaking probe $`r`$. When $`|r|\ge 1/2`$, $`r`$ votes for the endpoint $`m - \sigma(r)h`$ (where $`\sigma(r) = 1`$ if $`r\ge 0`$, $`-1`$ if $`r<0`$); when $`|r| < 1/2`$, a collapsed interval ($`h < 2`$) tests labels near $`m`$ directly.

<div id="thm:reject" class="theorem">

**Theorem 8** (Half-cost rejection in dimension $`3`$, lower bound $`2`$). *Let $`Y`$ be any finite alphabet of size $`K`$ with codes $`e:Y\to\mathbb{R}`$ spaced by $`|e_i-e_j|\ge 32`$ ($`i\ne j`$). For $`z=(m,h,r)\in\mathbb{R}^3`$ and $`i\in Y`$, set $`d = m - e_i`$ and
``` math
H(d,h) = \max(|d|, h), \qquad W(d,h,r) = \max\bigl(2H(d,h) + |r| - 8,\; h + |d - r|\bigr),
```
``` math
L_i(m,h,r) = C(m - e_i, h, r) := 8H(d,h) + 2W(d,h,r) - 5h.
```
With $`h_+ = \max(h,0)`$, define the local decoder $`\psi:\mathbb{R}^3\to Y\cup\{\bot\}`$ by
``` math
\psi(m,h,r) = \begin{cases}
i & \text{if } |r|\ge \tfrac12 \text{ and } |(m-e_i)-\sigma(r)h_+| < 8,\\
i & \text{if } |r| < \tfrac12,\; h_+ < 2,\text{ and } |m-e_i| < 2,\\
\bot & \text{otherwise.}
\end{cases}
```
Then:*

1.  *At most one label $`i`$ passes either test; each $`L_i`$ is nonnegative, convex, and polyhedral on $`\mathbb{R}^3`$; and every $`R_p(z) = \sum_i p_i L_i(z)`$ ($`p\in\Delta_Y`$) attains its minimum on $`\mathbb{R}^3`$ since $`\|z\|_\infty \le L_i(z) + |e_i| + 16`$.*

2.  *For every $`p\in\Delta_Y`$, $`z\in\mathbb{R}^3`$, and competitor $`a\in Y\cup\{\bot\}`$,
    ``` math
    C_p(\psi(z)) - C_p(a) \le R_p(z) - \min_{w\in\mathbb{R}^3} R_p(w).
    ```
    In particular, $`(L,\psi)`$ satisfies attained indirect elicitation and calibration in dimension $`3`$ for every finite $`K`$, separating convex calibration dimension from embedding dimension $`\lceil\log_2 K\rceil`$ whenever $`K > 8`$.*

3.  *For every $`K \ge 3`$, any attained or calibrated convex surrogate on any convex report domain $`S\subseteq E`$ requires $`\dim E \ge 2`$.*

</div>

<div class="proof">

*Proof.* *Part 1.* Spacing $`|e_i-e_j|\ge 32`$ ensures that if $`|(m-e_i)-v|<8`$ then $`|(m-e_j)-v|\ge 24`$, so $`\psi`$ is well-defined. Convexity and polyhedrality follow immediately from the definition. Since $`H\ge\max(0,h)`$ and $`W\ge h`$, $`C(d,h,r)\ge 8H - 3h = 5(H-h)+3H\ge 0`$. From $`W\ge 2H+|r|-8`$, $`C\ge 12H + 2|r| - 16 - 5h`$. Since $`12H-5h = 6H + 6(H-h) + h \ge H+|h|`$ for $`h\ge 0`$ and $`12H-5h = 12H+5|h| \ge H+|h|`$ for $`h<0`$, we always have $`C\ge H+|h|+2|r|-16`$; using $`H\ge |m|-|e_i|`$ gives $`|m|,|h|,|r|\le C(d,h,r)+|e_i|+16`$, yielding attainment by continuity and coercivity. Clipping $`h`$ to $`h_+=\max(h,0)`$ never increases $`C`$: for $`h<0`$, $`H(d,0)=|d|=H(d,h)`$ and $`W(d,0,r)\le W(d,h,r)-h`$, so $`C(d,0,r)\le C(d,h,r)+3h\le C(d,h,r)`$. We thus assume $`h\ge 0`$. Note also $`C(-d,h,-r) = C(d,h,r)`$.

*Part 2 (Six move inequalities).* Direct checking of the two branches of $`H`$ and $`W`$ yields:

- *Probe Lipschitz:* $`C(d,h,s) \le C(d,h,r) + 2|s-r|`$ for all $`d,h,r,s`$ (since $`W`$ is $`1`$-Lipschitz in $`r`$).

- *Turning off the probe:* If $`|d - \sigma(r)h|\ge 8`$, then $`C(d,h,0) \le C(d,h,r) - 2|r|`$. By reflection, take $`r\ge 0`$ and $`|d-h|\ge 8`$. The first branch of $`W`$ drops by $`r`$. For $`h+|d|`$: if $`d\le 0`$, $`|d-r| = |d|+r`$, so $`h+|d| = (h+|d-r|)-r`$; if $`0<d\le h`$, $`h-d\ge 8`$ gives $`h+d = 2h-(h-d)\le 2H-8`$; if $`d>h`$, $`d-h\ge 8`$ gives $`h+d = 2d-(d-h)\le 2H-8`$. Thus $`W(d,h,0)\le W(d,h,r)-r`$.

- *Central expansion ($`0\le h\le 2`$):* If $`|d|\le 2`$, then $`H(d,h+1)\le\min(3, H(d,h)+1)`$ and $`|r|\le |d|+|d-r|\le 2+|d-r|`$, giving $`2H(d,h+1)+|r|-8 \le |d-r|\le W(d,h,r)`$ and $`W(d,h+1,r)\le W(d,h,r)+1`$, so $`C(d,h+1,r)\le C(d,h,r)+5`$. If $`|d|\ge 12`$, then $`H(d,h+1)=|d|=H(d,h)`$ and $`(h+1)+|d-r|\le 3+|d|+|r|\le 2|d|+|r|-8\le W(d,h,r)`$, so $`W(d,h+1,r)\le W(d,h,r)`$ and $`C(d,h+1,r)\le C(d,h,r)-5`$.

- *Shrinking width ($`k\le h`$):* $`H(d,k)\le H(d,h)`$ and $`W(d,k,r)\le W(d,h,r)`$ give $`C(d,k,r)\le C(d,h,r)+5(h-k)`$. If $`|d|\le h`$ and $`k=|d|`$, $`H`$ and both branches of $`W`$ drop by at least $`h-|d|`$, giving $`C(d,|d|,r)\le C(d,h,r)-5(h-|d|)`$.

- *Expanding and shifting ($`t\ge 0`$, $`|x-d|\le t`$):* $`H(x,h+t)\le H(d,h)+t`$ and $`W(x,h+t,r)\le W(d,h,r)+2t`$ give $`C(x,h+t,r)\le C(d,h,r)+7t`$. If also $`|x|\le |d|-t`$ and $`h+t\le |d|-t`$, then $`H(x,h+t)\le H(d,h)-t`$, giving $`C(x,h+t,r)\le C(d,h,r)-9t`$.

- *Endpoint vote ($`h\ge 1`$, $`|r|\le 1/2`$):* At $`d=h`$, $`H(h,h)=h`$, $`2H+1-8\le 2h-1 = h+|h-1|`$, so $`W(h,h,1)\le 2h-1`$, while $`W(h,h,r)\ge 2h-r`$, giving $`C(h,h,1)\le C(h,h,r)-2|1-r|`$; by reflection, $`C(-h,h,-1)\le C(-h,h,r)-2|-1-r|`$.

Let $`b = \min_{\mathbb{R}^3} R_p`$. Since $`R_p(z) - b \ge 0`$, for $`j\ne i`$ we have $`C_p(i)-C_p(j) = p_j - p_i \le 1 - 2p_i`$, while $`C_p(i) - C_p(\bot) = \tfrac12(1 - 2p_i) \le \max(0, 1 - 2p_i)`$ and $`C_p(\bot) - C_p(i) = \tfrac12(2p_i - 1) \le \max(0, 2p_i - 1)`$; hence it suffices to show: (a) if $`\psi(z)=i`$, $`R_p(z) - b \ge 1 - 2p_i`$; and (b) if $`\psi(z)=\bot`$, $`R_p(z) - b \ge 2p_i - 1`$ for every $`i\in Y`$.

*Case (a): $`\psi(z)=i`$, $`p_i < 1/2`$.* If $`|r|\ge 1/2`$, send $`r\to 0`$: (M1) bounds $`\Delta L_i \le 2|r|`$, while spacing gives $`|(m-e_j)-\sigma(r)h|\ge 24\ge 8`$ for $`j\ne i`$, so (M2) gives $`\Delta L_j\le -2|r|`$; summing gives $`R_p(z)-b \ge 2|r|(1-2p_i)\ge 1-2p_i`$. If $`|r|<1/2`$, then $`h<2`$ and $`|m-e_i|<2`$, while $`|m-e_j|\ge 30\ge 12`$ for $`j\ne i`$; sending $`h\to h+1`$ via (M3) gives $`R_p(z)-b \ge 5(1-2p_i)\ge 1-2p_i`$.

*Case (b): $`\psi(z)=\bot`$, $`p_i > 1/2`$.* If $`|r|\ge 1/2`$, then $`|(m-e_j)-\sigma(r)h|\ge 8`$ for every $`j\in Y`$, so sending $`r\to 0`$ via (M2) drops every $`L_j`$ by at least $`2|r|\ge 1`$, giving $`R_p(z)-b\ge 1\ge 2p_i-1`$. If $`|r|<1/2`$, write $`d_i = m-e_i`$; failure of the central test gives $`h\ge 2`$ or $`|d_i|\ge 2`$.

- If $`h\ge |d_i|`$ (so $`h\ge 2`$), shrink $`h\to |d_i|`$: by (M4), this saves at least $`5(h-|d_i|)(2p_i-1)`$. If $`|d_i|<1`$, then $`h-|d_i|\ge 1`$ and we are done; if $`|d_i|\ge 1`$, follow by voting $`r\to s := \mathop{\mathrm{sgn}}(d_i)\in\{\pm 1\}`$ (with $`|s-r|\ge 1/2`$), which by (M6) and (M1) saves at least $`2|s-r|(2p_i-1)\ge 2p_i-1`$.

- If $`h < |d_i|`$ (so $`|d_i|\ge 2`$), set $`t = (|d_i|-h)/2 > 0`$, $`m' = m - \mathop{\mathrm{sgn}}(d_i)t`$, and $`h' = h + t`$. Then $`|m'-e_i| = |d_i|-t = h' = (|d_i|+h)/2 \ge 1`$. By (M5), $`\Delta R_p \le (-9p_i + 7(1-p_i))t = (7-16p_i)t < 0`$. Then voting $`r\to\mathop{\mathrm{sgn}}(m'-e_i)`$ via (M6) and (M1) saves at least $`2\cdot\frac12(2p_i-1) = 2p_i-1`$.

By Cao, Bao, and An (2026, Theorem 23), the embedding dimension at $`c=1/2`$ is $`\lceil\log_2 K\rceil`$, which exceeds $`3`$ for all $`K > 8`$.

*Part 3.* Pull back any surrogate along an inclusion $`\{1,2,3\}\hookrightarrow Y`$ (Proposition [1](PAPER.pdf#page=10)(2)). On $`\Delta_3`$, center at $`p^0 = (1/3, 1/3, 1/3)`$ with $`V = \{x\in\mathbb{R}^3 : \sum_k x_k = 0\}`$. For $`x\in V\setminus\{0\}`$ with maximal $`|x_k|`$, set $`t = 1/(4|x_k|)`$: the points $`p^0\pm tx`$ lie in $`\Delta_3^\circ`$, and coordinate $`k`$ takes values $`7/12 > 1/2`$ and $`1/12 < 1/2`$, forcing disjoint optimal action sets. Restricting to $`\Delta_3^\circ`$, Theorem [1](PAPER.pdf#page=5)(3) yields $`\dim E \ge \dim V = 2`$. ◻

</div>

# Expected Shortfall in Two Coordinates

For $`0<\alpha<1`$ and any Borel probability measure $`\mu`$ on $`\mathbb{R}`$ with $`\mathbb{E}_\mu[|Y|]<\infty`$, define the transformed pinball loss $`\ell_\alpha(q,y) = \frac{1}{\alpha}(q-y)_+ - q`$ and its Bayes risk
``` math
\mathop{\mathrm{CVaR}}_\alpha(\mu) := \inf_{q\in\mathbb{R}} \mathbb{E}_\mu\Bigl[\frac{1}{\alpha}(q-Y)_+ - q\Bigr],
```
matching Rockafellar and Uryasev (2000) and verbatim Finocchiaro, Frongillo, and Waggoner (2021, §4.1).

<div id="lem:lift" class="lemma">

**Lemma 2** (Perspective lift with quadratic transfer). *Let $`F: E\times\mathbb{R}\to\mathbb{R}`$ be finite and convex with $`F(tq, t) = t F(q, 1)`$ for all $`q\in E`$ and $`t>0`$. Suppose $`g = \min_{q\in E} F(q,1)`$ is attained and $`g < B`$. For $`A(x,t) = F(x,t) + \frac{1}{2}(t-B)^2`$ and $`\psi(x,t) = B-t`$:*

1.  *$`F(x,t) \ge tg`$ for all $`(x,t)\in E\times\mathbb{R}`$ (including $`t\le 0`$);*

2.  *$`\mathop{\mathrm{arg\,min}}_{E\times\mathbb{R}} A = \{((B-g)q, B-g) : F(q,1) = g\}`$, so every minimizer decodes to $`g`$;*

3.  *$`\frac{1}{2}(\psi(x,t)-g)^2 \le A(x,t) - \min_{E\times\mathbb{R}} A`$ for every $`(x,t)\in E\times\mathbb{R}`$.*

</div>

<div class="proof">

*Proof.* Pick $`q^*`$ with $`F(q^*,1)=g`$. For $`t>0`$, $`F(x,t) = tF(x/t, 1)\ge tg`$. For $`t\le 0`$, put $`w = ((1-t)q^*, 1-t)`$, so $`F(w) = (1-t)g`$; the midpoint $`\frac12(x,t)+\frac12 w`$ has second coordinate $`1/2 > 0`$, so convexity gives $`\frac12 g \le \frac12 F(x,t) + \frac12(1-t)g`$, i.e. $`F(x,t)\ge tg`$. Setting $`z^* = ((B-g)q^*, B-g)`$ gives $`A(z^*) = Bg - \frac12 g^2`$ and
``` math
A(x,t) - A(z^*) \ge tg + \frac{1}{2}(t-B)^2 - \Bigl(Bg - \frac{1}{2}g^2\Bigr) = \frac{1}{2}\bigl((B-t)-g\bigr)^2,
```
proving (3) and hence (2). ◻

</div>

<div id="thm:cvar" class="theorem">

**Theorem 9** (Two-coordinate convex elicitation of $`\mathop{\mathrm{CVaR}}_\alpha`$). *Fix $`0<\alpha<1`$ and $`B\in\mathbb{R}`$. Define the jointly continuous, everywhere-finite convex loss on $`\mathbb{R}^2`$ and linear link
``` math
L_y(x,t) = \frac{1}{\alpha}(x - ty)_+ - x + \frac{1}{2}(t - B)^2, \qquad \psi(x,t) = B - t.
```
For every Borel probability measure $`\mu`$ on $`\mathbb{R}`$ with $`\mathbb{E}_\mu[|Y|]<\infty`$ and $`\mathop{\mathrm{CVaR}}_\alpha(\mu) < B`$ (allowing atoms and non-unique quantiles): $`R_\mu(x,t) = \mathbb{E}_\mu[L_Y(x,t)]`$ attains its minimum on $`\mathbb{R}^2`$, every minimizer decodes to $`\mathop{\mathrm{CVaR}}_\alpha(\mu)`$, and every $`(x,t)\in\mathbb{R}^2`$ satisfies
``` math
\frac{1}{2}\bigl(\psi(x,t) - \mathop{\mathrm{CVaR}}_\alpha(\mu)\bigr)^2 \le R_\mu(x,t) - \min_{\mathbb{R}^2} R_\mu.
```
In particular, if every $`\mu\in\mathcal{P}`$ is an integrable Borel probability measure supported on $`[a,\infty)`$ for a common $`a\in\mathbb{R}`$ (automatically satisfied on any common bounded interval $`[a,b]`$), then $`\mathop{\mathrm{CVaR}}_\alpha(\mu)\le -a`$, so any $`B > -a`$ yields $`\mathop{\mathrm{elic}}_{\mathrm{cvx}}(\mathop{\mathrm{CVaR}}_\alpha) \le \mathop{\mathrm{cons}}_{\mathrm{cvx}}(\mathop{\mathrm{CVaR}}_\alpha) \le 2`$ on $`\mathcal{P}`$.*

</div>

<div class="proof">

*Proof.* Set $`F(x,t) = \mathbb{E}_\mu[\frac{1}{\alpha}(x-tY)_+ - x]`$. Integrability of $`Y`$ makes $`F`$ finite and convex on $`\mathbb{R}^2`$, and $`F(tq,t) = tF(q,1)`$ for $`t>0`$. The slice $`f(q) = F(q,1)`$ satisfies $`-q \le f(q)`$ and $`(\alpha^{-1}-1)q - \alpha^{-1}\mathbb{E}_\mu[Y] \le f(q)`$. Since $`\alpha^{-1}-1 > 0`$, $`\{q : f(q)\le f(0)\}`$ is compact, so continuous $`f`$ attains its minimum $`\mathop{\mathrm{CVaR}}_\alpha(\mu)`$. Apply Lemma [2](PAPER.pdf#page=13). When $`Y\ge a`$ $`\mu`$-a.s., testing $`q=a`$ yields $`\mathop{\mathrm{CVaR}}_\alpha(\mu)\le f(a) = -a`$. ◻

</div>

Taking expectations over features $`X`$ shows that $`(L,\psi)`$ is consistent for $`\mathop{\mathrm{CVaR}}_\alpha`$ in the sense of Finocchiaro, Frongillo, and Waggoner (2021, Definition 3) with error function $`e(r,\mu) = \frac{1}{2}(r - \mathop{\mathrm{CVaR}}_\alpha(\mu))^2`$ (denoted $`\mu`$ in their Definition 3), giving $`\mathop{\mathrm{elic}}_{\mathrm{cvx}}(\mathop{\mathrm{CVaR}}_\alpha) \le \mathop{\mathrm{cons}}_{\mathrm{cvx}}(\mathop{\mathrm{CVaR}}_\alpha) \le 2`$. Combined with Finocchiaro, Frongillo, and Waggoner (2021, Corollary 4)—which proves $`\mathop{\mathrm{cons}}_{\mathrm{cvx}}(\mathop{\mathrm{CVaR}}_\alpha)\ge\mathop{\mathrm{elic}}_{\mathrm{cvx}}(\mathop{\mathrm{CVaR}}_\alpha)\ge 2`$ on any convex class of continuous densities supported on a common interval containing four laws with $`q_\alpha(p_1)<q_\alpha(p_2)<q_\alpha(p_3)`$ and $`\mathop{\mathrm{CVaR}}_\alpha(p_2)\ne\mathop{\mathrm{CVaR}}_\alpha(p'_2)`$—Theorem [9](PAPER.pdf#page=14) gives $`\mathop{\mathrm{elic}}_{\mathrm{cvx}}(\mathop{\mathrm{CVaR}}_\alpha) = \mathop{\mathrm{cons}}_{\mathrm{cvx}}(\mathop{\mathrm{CVaR}}_\alpha) = 2`$ on every such bounded-interval class (and every integrable lower-bounded interval class), refuting their conjecture $`\mathop{\mathrm{elic}}_{\mathrm{cvx}}(\mathop{\mathrm{CVaR}}_\alpha)\ge 3`$ on all such classes.

<div id="prop:unbounded" class="proposition">

**Proposition 2** (Analytic scope for unbounded $`\mathop{\mathrm{CVaR}}_\alpha`$ — not formalized in Lean).

1.  *For any finite convex $`\phi:\mathbb{R}\to\mathbb{R}`$, the separable loss $`L_y(x,t) = \frac{1}{\alpha}(x-ty)_+ - x + \phi(t)`$ on $`\mathbb{R}^2`$ cannot attain a positive-scale minimizer for distributions with arbitrarily large $`\mathop{\mathrm{CVaR}}_\alpha(\mu)`$.*

2.  *On the open convex half-plane $`S = \mathbb{R}\times(0,\infty)`$, the loss $`L_y(x,t) = \frac{1}{\alpha}(x-ty)_+ - x + \frac{1}{2}t^2 - \log t`$ with $`\psi(x,t) = t^{-1}-t`$ attains its minimum and indirectly elicits $`\mathop{\mathrm{CVaR}}_\alpha`$ on the entire class $`\mathcal{P}_1(\mathbb{R})`$ of all integrable Borel laws on $`\mathbb{R}`$.*

</div>

<div class="proof">

*Proof.* (1) At $`t>0`$, $`\min_x R_\mu(x,t) = tg + \phi(t)`$ ($`g = \mathop{\mathrm{CVaR}}_\alpha(\mu)`$). Finiteness and convexity of $`\phi`$ on $`\mathbb{R}`$ make $`\phi'_+(0) > -\infty`$ finite, with $`\phi(t_2)-\phi(t_1)\ge\phi'_+(0)(t_2-t_1)`$ for all $`0<t_1<t_2`$; whenever $`g > -\phi'_+(0)`$, $`(t_2 g + \phi(t_2)) - (t_1 g + \phi(t_1)) \ge (g + \phi'_+(0))(t_2 - t_1) > 0`$, so $`tg+\phi(t)`$ is strictly increasing on $`(0,\infty)`$. (2) On $`(0,\infty)`$, $`h(t) = tg + \frac12 t^2 - \log t`$ is strictly convex with unique stationary point $`t^* = \frac12(-g + \sqrt{g^2+4}) > 0`$ satisfying $`(t^*)^{-1} - t^* = g`$. ◻

</div>

# Open Problems and Limitations

1.  **Half-cost rejection: $`2`$ vs. $`3`$ for $`K \ge 5`$.** Theorem [8](PAPER.pdf#page=12) bounds the convex calibration dimension at $`c=1/2`$ by $`\{2,3\}`$ for every $`K\ge 3`$. Because two-coordinate calibration at $`c=1/2`$ is already settled for $`K=3`$ and $`K=4`$ (e.g. via binary-encoded predictions at $`\lceil\log_2 K\rceil = 2`$; see also the abstention boundary analysis in companion Seinari Research, 2026c), the remaining open range for deciding whether $`d=2`$ suffices begins at $`K \ge 5`$.

2.  **Unbounded $`\mathop{\mathrm{CVaR}}_\alpha`$ on full $`\mathbb{R}^2`$ (resolved for all integrable laws; continuous densities separate).** Proposition [2](PAPER.pdf#page=14) solves all of $`\mathcal{P}_1(\mathbb{R})`$ on the open half-plane $`\mathbb{R}\times(0,\infty)`$ and rules out separable full-plane penalties $`F(x,t)+\phi(t)`$ on $`\mathbb{R}^2`$. The general full-plane question for all integrable laws $`\mathcal{P}_1(\mathbb{R})`$—including arbitrary non-separable finite convex losses on $`\mathbb{R}^2`$—is resolved in companion Seinari Research (2026c, Theorem 2, Full-Plane Impossibility for $`\mathop{\mathrm{CVaR}}_\alpha`$, subject to joint publication), which shows that full-space convex elicitation on $`\mathcal{P}_1(\mathbb{R})`$ requires three coordinates (already witnessed by finitely supported laws). The restricted question for the *continuous full-support density subclass* on full $`\mathbb{R}^2`$ remains open separately.

3.  **Report dimension vs. computation and sample complexity.** All bounds here measure real report coordinates alone and give no runtime or sample-complexity bound (e.g. Kemeny ranking has report dimension $`|E(G)|`$ despite NP-hard decoding).

# Machine-Checked Verification (Lean 4)

Every mathematical theorem in Sections [3](PAPER.pdf#page=5)–[7](PAPER.pdf#page=13) except the analytic Proposition [2](PAPER.pdf#page=14) (and cited external/companion results) is machine-checked in Lean 4 (`v4.33.0`) under `--trust=0`, using only the standard axioms `Quot.sound`, `Classical.choice`, and `propext`; Proposition [2](PAPER.pdf#page=14), empirical neural evaluations (Seinari Research, 2026b), and asymptotic approximation regimes (Seinari Research, 2026a) lie outside this Lean audit. (For Theorem [5](PAPER.pdf#page=10)(3) on $`\{p_\varnothing=0\}`$, `Erase.lean` explicitly instantiates MRR via `mrr_nonempty`, with general strictly decreasing discounts following identically from `Rewards.face`, `hit_tie`, and `neutral`; similarly for Theorem [7](PAPER.pdf#page=11), `Feedback.exact` proves arbitrary punctured subexperiments while `Paired.{choice,order,complete}` instantiate `Feedback.fixed` on the full bias box, with punctured Borda/Kemeny following identically from `Feedback.exact` and the same rank lemmas.) From the repository root, running `lake build && lake env lean --trust=0 Audit.lean` rebuilds all modules and executes the transitive axiom audit. Table [3](PAPER.pdf#page=16) maps each paper result directly to its Lean 4 modules and declarations.

<div id="tab:lean">

| Paper Result | Lean Module(s) | Exact Lean Symbols |
|:---|:---|:---|
| Theorem [3](PAPER.pdf#page=8) | `Marking.lean` | `Domain.elicitation_iff_marks`, `Domain.calibration_iff_marks` |
| Lemma [1](PAPER.pdf#page=8) | `Dual.lean`, `Panel.lean`, `Mixture.lean` | `affine_floor`, `diagonal_support`, `support`, `barrier_iff` |
| Theorem [4](PAPER.pdf#page=9)(1) | `Calibration.lean` | `calibration_iff_design`, `finite_calibration_iff`, `finite_polyhedral` |
| Theorem [4](PAPER.pdf#page=9)(2) | `Atlas.lean` | `elicitation_iff_portfolio`, `calibration_iff_portfolio` |
| Theorem [1](PAPER.pdf#page=5) | `Domain.lean`, `Flats.lean` | `Domain.support`, `Flat.compare`, `Flat.transfer`, `Flat.compatible`, `Radial.rank` |
| Theorem [2](PAPER.pdf#page=6) | `Patches.lean`, `Scalar.lean`, `Mode.lean` | `Bands.finite_cover`, `Bands.Cover.prob_{margin, one, gap, upper, lower}`, `Bands.{finite, nonconstant}`, `Bands.{continuous, nonnegative, measurable_readout, measurable_ident, best, ident_risk, calibrated}` |
| Proposition [1](PAPER.pdf#page=10) | `Rewards.lean`, `Erase.lean` | `Rewards.sharp`, `Via.channel`, `Rewards.face` |
| Theorem [5](PAPER.pdf#page=10) | `Precision.lean`, `Hit.lean`, `Erase.lean` | `Chain.{dcg_exact, map_exact, first_exact, mrr, dcg_nonempty, map_nonempty, mrr_nonempty}` |
| Theorem [6](PAPER.pdf#page=11) | `Agreement.lean` | `Walsh.exact_agreement`, `Walsh.hamming` |
| Theorem [7](PAPER.pdf#page=11) | `Feedback.lean`, `Borda.lean`, `Kemeny.lean` | `Feedback.{exact, fixed}`, `Paired.{choice, order, complete}` |
| Theorem [8](PAPER.pdf#page=12) | `Probe.lean`, `ProbeRisk.lean`, `Reject.lean`, `Gap.lean`, `Half.lean` | `Probe.{dimension, convex, nonneg, attainment, regret, three, lower}` |
| Lemma [2](PAPER.pdf#page=13), Thm. [9](PAPER.pdf#page=14) | `Perspective.lean`, `Shortfall.lean` | `Scale.{floor, regret, optimal}`, `Shortfall.{two, endpoint}` |
| Proposition [2](PAPER.pdf#page=14) | *(analytic remark)* | Not formalized in Lean; proved in Section [7](PAPER.pdf#page=13) |

Traceability between manuscript theorems and Lean 4 declarations under `ConvexReports/`.

</div>

# References

<div class="list">

Anonymous Authors. Ranking is Not Scoring: From A Permutation Space Perspective. In *ICLR*, 2027 (OpenReview id: `2J9If8LIY9`, submitted August 19, 2026; accepted December 16, 2026).

D. Buffoni, C. Calauzènes, P. Gallinari, and N. Usunier. Learning scoring functions with order-preserving losses and standardized supervision. In *ICML*, 2011.

C. Calauzènes, N. Usunier, and P. Gallinari. On the (non-)existence of convex, calibrated surrogate losses for ranking. In *NeurIPS*, 25, 2012.

Y. Cao, H. Bao, and B. An. Toward minimal-dimensional convex calibrated surrogate losses for classification with rejection. In *NeurIPS*, 39, 2026.

C. Ciliberto, A. Rudi, and L. Rosasco. A consistent regularization approach for structured prediction. In *NeurIPS*, 29, 2016.

C. Ciliberto, L. Rosasco, and A. Rudi. A general framework for consistent structured prediction with implicit loss embeddings. *JMLR*, 21(98):1–67, 2020.

J. Finocchiaro and R. Frongillo. Convex elicitation of continuous real properties. In *NeurIPS*, 31, 2018.

J. Finocchiaro, R. Frongillo, and B. Waggoner. Embedding dimension of polyhedral losses. In *COLT*, PMLR 125:1558–1585, 2020.

J. Finocchiaro, R. Frongillo, and B. Waggoner. Unifying lower bounds on prediction dimension of consistent convex surrogates. In *NeurIPS*, 34, 2021. (Preprint: arXiv:2102.08218.)

J. Finocchiaro, R. M. Frongillo, and B. Waggoner. An embedding framework for the design and analysis of consistent polyhedral surrogates. *JMLR*, 25(63):1–60, 2024.

T. Fissler. *On Higher Order Elicitability and Some Limit Theorems on the Poisson and Wiener Space*. PhD thesis, University of Bern, 2017.

T. Fissler and J. F. Ziegel. Higher order elicitability and Osband’s principle. *Annals of Statistics*, 44(4):1680–1707, 2016.

R. Frongillo and I. A. Kash. Elicitation complexity of statistical properties. *Biometrika*, 108(4):857–879, 2021.

J. Jia. An unbounded gap between identification and identifiable elicitation: Central moments. arXiv:2610.24009, 2026.

D. Khurana, A. Thilagar, D. Kimpara, and R. Frongillo. Consistency conditions for differentiable surrogate losses. In *NeurIPS*, 38, 2025.

A. Nowak-Vila, F. Bach, and A. Rudi. Sharp analysis of learning with discrete losses. In *AISTATS*, PMLR 89:1920–1929, 2019.

E. Nueve, B. Waggoner, D. Kimpara, and J. Finocchiaro. Trading off consistency and dimensionality of convex surrogates for multiclass classification. In *NeurIPS*, 37, 2024.

H. G. Ramaswamy and S. Agarwal. Convex calibration dimension for multiclass loss matrices. *JMLR*, 17(14):1–45, 2016.

H. G. Ramaswamy, S. Agarwal, and A. Tewari. Convex calibrated surrogates for low-rank loss matrices with applications to subset ranking losses. In *NeurIPS*, 26, 2013.

H. G. Ramaswamy, A. Tewari, and S. Agarwal. Consistent algorithms for multiclass classification with an abstain option. *Electronic Journal of Statistics*, 12(1):530–554, 2018.

P. Ravikumar, A. Tewari, and E. Yang. On NDCG consistency of listwise ranking methods. In *AISTATS*, PMLR 15:618–626, 2011.

R. T. Rockafellar and S. Uryasev. Optimization of conditional value-at-risk. *Journal of Risk*, 2(3):21–41, 2000.

Seinari Research. Convex surrogate dimension under additive Bayes regret. Companion technical report and Lean 4 library (`convex-surrogate-approx`), 2026a.

Seinari Research. Convex calibration thresholds in neural prediction heads: Margin bounds, basis-induced class erasure, and empirical transfer. Companion technical report and Lean 4 library (`convex-surrogate-empirical`), 2026b.

Seinari Research. Exact convex surrogate dimensions for tail risk, selective prediction, and pairwise preference learning. Companion technical report and Lean 4 library (`convex-surrogate-targets`), 2026c.

A. Thilagar, R. Frongillo, J. J. Finocchiaro, and E. Goodwill. Consistent polyhedral surrogates for top-$`k`$ classification and variants. In *ICML*, PMLR 162:21329–21359, 2022.

Y. Wang and C. D. Scott. Weston-Watkins hinge loss and ordered partitions. In *NeurIPS*, 33, 2020.

M. Zhang. Exact rank and convex calibration dimension lower bounds for the multi-label $`F_1`$ loss. arXiv:2608.08399, 2026a.

M. Zhang. Exponential convex calibration dimension for the multi-label Jaccard measure. arXiv:2608.13549, 2026b.
