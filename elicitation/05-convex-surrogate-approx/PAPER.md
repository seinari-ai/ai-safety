# Convex Surrogate Dimension under Additive Bayes Regret

Seinari Research · December 2026 · [PDF](PAPER.pdf) · [Source](PAPER.tex)

# Abstract

For mean reciprocal rank (MRR) over arbitrary joint distributions on the full probability simplex, every fixed positive additive Bayes regret tolerance $`\varepsilon> 0`$ admits polynomial convex prediction dimension (independently constructed via truncated RR in the ICLR 2027 paper *Ranking is Not Scoring*, with sharper degree via constant $`C_K \sim 1/(eK)`$, and via elementary $`1/(k+1)`$ prefix truncation here), whereas if the tolerance $`\varepsilon_n \to 0`$ tends to zero—however slowly—the required dimension eventually exceeds every fixed polynomial. How does allowing positive additive Bayes regret $`\varepsilon> 0`$ change the minimum *report* dimension $`D_\varepsilon`$—the number of real coordinates a convex surrogate loss asks a model to predict, over arbitrary convex domains and unrestricted decoders? Allowing $`\varepsilon> 0`$ swells every action’s $`\varepsilon`$-optimal trigger region around a tie, disabling purely local tangent lower bounds.

We establish an exact geometric characterization of $`D_\varepsilon`$ via marked convex hulls and forbidden regret transversals, together with a factor-two inradius criterion locating the first drop below the exact contrast rank $`r`$: writing $`K \subseteq V \cong \mathbb{R}^r`$ for the centered reward polytope and $`B_t`$ for the spread ball of radius $`t`$, $`B_{2\varepsilon} \subseteq \operatorname{int}_V K \implies D_\varepsilon= r \implies B_\varepsilon\subseteq \operatorname{int}_V K`$. Across six target families, this framework yields sharp phase transitions:

1.  **Mean Reciprocal Rank (MRR).** Starting from the exact dimension $`2^n - n - 1`$, fixed $`\varepsilon> 0`$ gives polynomial dimension (where naive prefix truncation gives degree $`\lceil 1/\varepsilon\rceil - 1`$ and the sharper truncated-RR analysis of *Ranking is Not Scoring*, ICLR 2027, reduces the degree via $`C_K \sim 1/(eK)`$), while any vanishing $`\varepsilon_n \to 0`$ forces superpolynomial dimension. At $`\varepsilon= 1/n`$, we bound the growth rate between $`2^{\Omega(\log^2 n)}`$ and $`2^{O(\sqrt{n})}`$ (open gap), proved via length-adaptive $`\gamma_2`$-factorization with a single Johnson–Lindenstrauss projection (upper) and diagonal leverage rescaling plus an eighth-moment $`L^1`$-rigidity theorem on degree-$`k`$ Walsh characters (lower). Exponential growth ends once $`\log(1/\varepsilon) = o(n)`$, and the first loss of a single coordinate occurs at $`\Theta(3^{-n} n^{-5/2})`$.

2.  **Mean Average Precision (MAP).** For every fixed tolerance $`0 < \varepsilon< 1/8`$, dimension drops from quadratic $`n + \binom{n}{2} - 2`$ to linear $`\Theta_\varepsilon(n)`$, with explicit upper bound $`O(n\varepsilon^{-2}\log^2(1/\varepsilon))`$. The first drop from exact rank occurs at $`\Theta((1+\log n)/n^{3/2})`$.

3.  **Classification, top-$`k`$, abstention, and discounted gain.** We obtain the complete multiclass mode staircase (including all endpoints), the exact first top-$`k`$ breakpoint $`(n-1)\varepsilon< 1`$ independent of $`1 \le k < n`$ alongside $`\Theta(\min(n, k/\varepsilon))`$ bounds for $`0 < \varepsilon\le 1/4`$ and $`n \ge 4k`$, exact dimensions on every open step for abstention, and first-drop bounds for raw binary DCG.

Every finite inequality and exact dimension identity is machine-checked in Lean 4.33.0 under `--trust=0` using only standard logical axioms (`Quot.sound`, `Classical.choice`, `propext`); asymptotic rates follow by explicit parameter substitution into those finite theorems.

# Introduction

For mean reciprocal rank, every fixed positive regret tolerance admits polynomial prediction dimension. If the tolerance tends to zero, however slowly, the required dimension eventually exceeds every fixed polynomial.

This sharp dichotomy—proved over the full probability simplex of arbitrary joint distributions on binary relevance subsets $`2^X`$—answers how much information ranking losses require once exact zero regret is relaxed. Over the full binary simplex, exact ($`\varepsilon= 0`$) convex calibration over $`n`$ items requires $`n-1`$ prediction coordinates for binary DCG/NDCG, $`n+\binom{n}{2}-2`$ for Mean Average Precision (MAP), and $`2^n - n - 1`$ for Mean Reciprocal Rank (MRR)—formulas established by \[1\] (Theorem 6 and Table 1, accepted at ICLR 2027) and extended to deleted-tie/off-promise domains with Lean 4 (`--trust=0`) proofs in our companion paper \[25\] (compare $`2^{s-1}`$ to $`2^s-1`$ for multi-label Jaccard \[30\]). Here we study the approximate question: *when a model is allowed additive Bayes regret $`\varepsilon> 0`$, how many real coordinates must a convex surrogate ask the model to predict?* While \[1\] (Theorems 12–13) independently constructs polynomial-dimensional reports for fixed-$`\varepsilon`$ truncated MRR with a sharper regret constant $`C_K \sim 1/(eK)`$ than our elementary prefix truncation, our core contributions are the exact marked-hull characterization of $`D_\varepsilon`$, the factor-two inradius criterion, the superpolynomial lower bound for every vanishing $`\varepsilon_n \to 0`$ (and $`2^{\Omega(\log^2 n)}`$–$`2^{O(\sqrt{n})}`$ bounds at $`\varepsilon= 1/n`$), the exact first-drop scales for MRR and MAP, MAP’s fixed-$`\varepsilon`$ linear collapse, and the classification/top-$`k`$/abstention/DCG phase transitions. Our companion empirical study \[26\] separately tests how these thresholds transfer to trained neural heads.

#### Definitions, scope, and the positive-regret challenge.

Throughout this series, a *report* is the vector $`u \in S \subseteq \mathbb{R}^d`$ that a surrogate loss asks a model to predict, paired with a decoder $`\psi: S \to A`$. We distinguish correctness at *exact conditional optima* (attained indirect elicitation) from guarantees for *nearly optimal reports* ($`\varepsilon`$-calibration, Definition [2.2](PAPER.pdf#page=4), requiring a strict excess-risk gap outside the $`\varepsilon`$-optimal action set). Report dimension counts real coordinates alone and by itself gives no runtime or sample-complexity bound.

A recent result of Zhang \[30\] shows that multi-label Jaccard collapses from exponential ($`\ge 2^{s-1}`$) at $`\varepsilon= 0`$ to $`O(s/\varepsilon^2)`$ via signed MinHash, staying polynomial even at $`\varepsilon= 1/s`$. Does every high-dimensional discrete loss collapse to polynomial dimension at inverse-polynomial regret? And how small must $`\varepsilon`$ be before a loss loses even one coordinate below its exact rank? For MRR, the answers separate cleanly across three regimes (Table [1](PAPER.pdf#page=3)): exact rank persists only up to $`\Theta(3^{-n} n^{-5/2})`$, exponential growth ends once $`\log(1/\varepsilon) = o(n)`$, and the polynomial boundary sits exactly at fixed $`\varepsilon> 0`$ (where the polynomial degree $`\lceil 1/\varepsilon\rceil - 1`$ may depend on $`\varepsilon`$) versus vanishing $`\varepsilon_n \to 0`$.

Analyzing positive regret requires new geometry. At $`\varepsilon= 0`$, lower bounds extract linear subgradient flats at a tie distribution $`p`$ where all actions tie \[23, 10, 25\]. At $`\varepsilon> 0`$, every action’s $`\varepsilon`$-optimal trigger set contains an open neighborhood of the tie, disabling local tangent arguments. Instead, subgradients control the *lengths of chords* along which two distributions share an $`\varepsilon`$-optimal action. Proving lower bounds therefore relies on quantitative geometry: polytope inradius in the spread norm, $`L^1`$ subspace-rigidity against unbounded Hahn–Banach approximants, and Borsuk–Ulam obstructions with continuous scalar constraints.

#### Summary of results.

Let $`Y`$ be a finite nonempty outcome alphabet, $`A`$ a finite nonempty action set, and $`R \in \mathbb{R}^{A \times Y}`$ a reward matrix, with $`R_a(p) = \sum_{y \in Y} p_y R_{ay}`$ for $`p \in \Delta_Y`$. Write $`D_\varepsilon`$ for the minimum report dimension $`d \in \mathbb{N}`$ of an $`\varepsilon`$-calibrated convex surrogate (Definition [2.2](PAPER.pdf#page=4)), and $`r`$ for the exact contrast rank (the dimension of the contrast image $`V \supseteq K`$). Tables [1](PAPER.pdf#page=3) and [2](PAPER.pdf#page=4) split our main results into MRR’s phase transitions and the remaining ranking and classification targets.

<div id="tab:mrr-summary">

| MRR regime ($`n`$ items) | Tolerance scale $`\varepsilon`$ | Convex report dimension $`D_\varepsilon^{\mathrm{MRR}}`$ | Ref. |
|:---|:---|:---|:---|
| Exact benchmark | $`\varepsilon= 0`$ | $`2^n - n - 1`$ (exact contrast rank) |  |
| First loss of one coordinate | $`e_n = \Theta(3^{-n} n^{-5/2})`$ | $`D_\varepsilon= 2^n - n - 1`$ below $`e_n`$; $`< 2^n - n - 1`$ above | Thm. [3.3](PAPER.pdf#page=10) |
| End of exponential growth | $`\varepsilon\le 2^{-cn}`$ vs. $`\log(1/\varepsilon) = o(n)`$ | $`2^{\Omega_c(n)}`$ at $`\varepsilon\le 2^{-cn}`$; subexponential when $`\log(1/\varepsilon) = o(n)`$ | Cor. [3.2](PAPER.pdf#page=8) |
| Inverse-polynomial (open gap) | $`\varepsilon= 1/n`$ | $`2^{\Omega(\log^2 n)} \le D_{1/n}^{\mathrm{MRR}} \le 2^{O(\sqrt{n})}`$ *(gap open)* | Thm. [3.1](PAPER.pdf#page=8), Cor. [3.2](PAPER.pdf#page=8) |
| Polynomial boundary | Fixed $`\varepsilon> 0`$ vs. $`\varepsilon_n \to 0`$ | $`\le (n+1)^{\lceil 1/\varepsilon\rceil - 1}`$ (fixed $`\varepsilon`$); $`\omega(n^c)`$ for any $`\varepsilon_n \to 0`$ | Thm. [3.1](PAPER.pdf#page=8), Cor. [3.2](PAPER.pdf#page=8) |

Phase transitions of Mean Reciprocal Rank (MRR) over arbitrary joint laws on $`2^n`$ binary relevance subsets. At fixed $`\varepsilon> 0`$, the polynomial degree may depend on $`\varepsilon`$; at $`\varepsilon= 1/n`$, both bounds are shown and the exponent gap between $`\log^2 n`$ and $`\sqrt{n}`$ is explicitly open. For $`\varepsilon= n^{-c}`$ ($`c > 0`$), Corollary [3.2](PAPER.pdf#page=8) gives $`2^{\Omega_c(\log^2 n)} \le D_{n^{-c}}^{\mathrm{MRR}} \le 2^{O_c(n^{c/2}\log n)}`$ ($`0<c<1`$), $`2^{O(\sqrt{n})}`$ ($`c=1`$), and $`2^{O_c(\sqrt{n\log n})}`$ ($`c>1`$).

</div>

<div id="tab:other-summary">

| Target ($`n`$ items/classes) | Exact $`D_0`$ | Fixed $`\varepsilon> 0`$ | $`\varepsilon= 1/n`$ | First drop $`e_n`$ | Ref. |
|:---|:---|:---|:---|:---|:---|
| General finite matrix | $`\le r`$ | Exact transversal law | — | $`B_{2\varepsilon}\!\subseteq\!\operatorname{int}_V K \Rightarrow D_\varepsilon\!=\!r \Rightarrow B_\varepsilon\!\subseteq\!\operatorname{int}_V K`$ | [2.3](PAPER.pdf#page=5), [2.4](PAPER.pdf#page=6) |
| MAP (perm., $`2^n`$ sets, $`n \ge 2`$) | $`n{+}\binom{n}{2}{-}2`$ | **Linear $`\Theta_\varepsilon(n)`$** ($`0<\varepsilon<\tfrac{1}{8}`$) | $`n{-}9\!\le\!D_{1/n}\!\le\!D_0`$ | $`\Theta((1{+}\log n)/n^{3/2})`$ | [4.1](PAPER.pdf#page=11), [4.2](PAPER.pdf#page=11) |
| Multiclass mode ($`n \ge 3`$) | $`n-1`$ | $`2\lceil 1/\varepsilon\rceil{-}3`$ (large $`n`$) | $`n-1`$ ($`\varepsilon< \frac{1}{n-1}`$) | Exact: $`\frac{1}{n-1}`$ | [5.1](PAPER.pdf#page=12) |
| Top-$`k`$ ($`1 \le k < n`$) | $`n-1`$ | $`\Theta(\min(n, k/\varepsilon))`$ | $`n-1`$ ($`\varepsilon< \frac{1}{n-1}`$) | Exact: $`\frac{1}{n-1}`$ ($`\forall\, 1 \le k < n`$) | [5.2](PAPER.pdf#page=13) |
| Abstention ($`\tau \ge 0`$) | $`\min(n{-}1, 2m_0)`$ (open $`\tau`$) | $`\min(C(\tau,\varepsilon), 2m)`$ (open $`\theta`$) | — | Shifted by $`\theta = \tau + \varepsilon`$ | [5.3](PAPER.pdf#page=13) |
| Raw binary DCG | $`n-1`$ | — | — | $`[\max(\Delta/2, G),`$ $`\min_j\max(d_1{-}d_j, d_j{-}d_n)]`$ | [5.4](PAPER.pdf#page=14) |

Approximate convex report dimensions for MAP, classification, top-$`k`$, abstention, and raw binary DCG, where $`e_n = \inf\{\varepsilon\ge 0 : D_\varepsilon< D_0\}`$ (Theorem [2.4](PAPER.pdf#page=6) locates the first drop below contrast rank $`r`$). Highlight: MAP drops from quadratic $`n+\binom{n}{2}-2`$ to linear $`\Theta_\varepsilon(n)`$ for every fixed tolerance $`0 < \varepsilon< 1/8`$. For multiclass mode, the fixed-$`\varepsilon`$ entry holds for $`0 < \varepsilon< 1`$ and $`n \ge 2\lceil 1/\varepsilon\rceil - 1`$ (Theorem [5.1](PAPER.pdf#page=12)); for top-$`k`$, for $`0 < \varepsilon\le 1/4`$ and $`n \ge 4k`$. For abstention, $`m_0\tau < 1 < (m_0+1)\tau`$ ($`\tau \in (0,1)`$), $`m\theta < 1 < (m+1)\theta`$ ($`\theta = \tau + \varepsilon`$), and $`C(\tau,\varepsilon) = n-1`$ if $`\varepsilon< \tau`$, else $`D_\varepsilon^{\mathrm{mode}}`$. For raw binary DCG ($`n \ge 2`$) with discounts $`d_1 > \dots > d_n`$, $`\Delta = d_1 - d_n`$ and $`G = \max_{1 \le k < n}(d_k - d_{k+1})`$.

</div>

Four headline consequences emerge from Tables [1](PAPER.pdf#page=3)–[2](PAPER.pdf#page=4):

1.  **Three distinct thresholds for MRR.** Exact rank ($`2^n - n - 1`$) requires exponentially small $`\varepsilon= O(3^{-n} n^{-5/2})`$; exponential growth requires $`\varepsilon= 2^{-\Omega(n)}`$; yet escaping polynomial growth occurs immediately for any vanishing sequence $`\varepsilon_n \to 0`$. At $`\varepsilon= 1/n`$, MRR separates from multi-label Jaccard \[30\]: Jaccard stays polynomial, whereas every convex surrogate for MRR requires at least $`2^{\Omega(\log^2 n)}`$ coordinates.

2.  **Length-adaptive precision beats uniform OR approximation.** Approximating each MRR prefix miss uniformly to error $`\varepsilon`$ yields exponent $`O(\sqrt{n\log(1/\varepsilon)})`$ \[3, 14\], giving $`2^{O(\sqrt{n\log n})}`$ at $`\varepsilon= 1/n`$. Adapting filter precision to prefix length $`j \le L`$, controlling the $`\gamma_2`$-factorization cost uniformly across $`j`$, and applying one Johnson–Lindenstrauss projection removes the $`\sqrt{\log n}`$ factor to give $`2^{O(\sqrt{n})}`$ at $`\varepsilon= 1/n`$.

3.  **Fixed-error MAP drops from quadratic to linear.** Struminsky, Lacoste-Julien, and Osokin \[28\] analyzed inconsistent quadratic surrogates for MAP via the later-position kernel $`1/\max(\pi_i, \pi_j)`$. At every fixed $`0 < \varepsilon< 1/8`$, MAP drops from quadratic $`n+\binom{n}{2}-2`$ to linear $`\Theta_\varepsilon(n)`$ (upper bound $`O(n\varepsilon^{-2}\log^2(1/\varepsilon))`$, lower bound $`\Omega((1-8\varepsilon)n)`$) by sketching subsets per dyadic size band. Near zero regret, exact quadratic dimension persists up to $`\Theta((1+\log n)/n^{3/2})`$.

4.  **Sharp finite-alphabet staircases.** Multiclass mode is solved in closed form at every breakpoint including equality (one coordinate suffices for arbitrarily many classes at $`\varepsilon= 1/2`$). For top-$`k`$, the first drop below $`n-1`$ occurs at $`\varepsilon= 1/(n-1)`$ regardless of $`1 \le k < n`$. For abstention at reward $`\tau \ge 0`$, every open step of $`\theta = \tau + \varepsilon`$ is settled by pinning two disjoint-law obstructions with a single continuous scalar.

#### Reading route and verification scope.

Section 2 sets up $`\varepsilon`$-calibration, exact geometric characterizations, and the factor-two inradius test. Section 3 develops MRR from a concrete prefix example ($`\varepsilon= 0.1`$) to the Walsh $`L^1`$-rigidity turning point, followed by quantitative refinements and the first-drop scale. Sections 4–5 treat MAP and classification/top-$`k`$/abstention/DCG. All finite inequalities and exact dimension identities in Sections 2–5 are formally verified in Lean 4.33.0 (`--trust=0`, standard axioms only); asymptotic statements in Tables [1](PAPER.pdf#page=3)–[2](PAPER.pdf#page=4) and Corollary [3.2](PAPER.pdf#page=8) are explicit parameter substitutions into those finite bounds and sit outside the Lean audit (Section [7](PAPER.pdf#page=15)).

# Formal Model and General Geometric Theory

## $`\varepsilon`$-Calibration and Report Dimension

Let $`Y`$ and $`A`$ be finite nonempty sets, and $`\Delta_Y = \{p \in \mathbb{R}_{\ge 0}^Y : \sum_{y \in Y} p_y = 1\}`$. A decision problem is given by a reward matrix $`R \in \mathbb{R}^{A \times Y}`$; for $`p \in \mathbb{R}^Y`$, write $`R_a(p) = \sum_{y \in Y} p_y R_{ay}`$ (for a loss matrix $`L_{\mathrm{target}}`$, set $`R = -L_{\mathrm{target}}`$). Adding an outcome-dependent constant $`c_y`$ to $`R_{ay}`$ for all $`a \in A`$ leaves all gaps unchanged.

<div id="def:near" class="definition">

**Definition 1** ($`\varepsilon`$-optimal correspondence). For $`\varepsilon\ge 0`$ and $`p \in \mathbb{R}^Y`$, the set of $`\varepsilon`$-optimal actions is
``` math
G_\varepsilon(p) = \{a \in A : \forall b \in A,\; R_b(p) - R_a(p) \le \varepsilon\}.
```

</div>

<div id="def:calibrated" class="definition">

**Definition 2** ($`\varepsilon`$-calibrated convex surrogate and report dimension). A *convex surrogate* in $`\mathbb{R}^d`$ consists of a nonempty convex domain $`S \subseteq \mathbb{R}^d`$, real-valued convex functions $`L_y : S \to \mathbb{R}`$ ($`y \in Y`$), and a decoder $`\psi : S \to A`$. For $`p \in \Delta_Y`$, set $`\ell_p(u) = \sum_{y \in Y} p_y L_y(u)`$. The surrogate is *$`\varepsilon`$-calibrated* for $`R`$ if for every $`p \in \Delta_Y`$, $`\inf_{u \in S} \ell_p(u) > -\infty`$ and there exist $`u \in S`$ and $`\eta > 0`$ (allowed to depend on $`p`$) such that
``` math
\psi(v) \notin G_\varepsilon(p) \implies \ell_p(v) \ge \ell_p(u) + \eta \qquad (\forall v \in S).
```
Equivalently, every minimizing sequence $`(v_t) \subseteq S`$ for $`\ell_p`$ eventually satisfies $`\psi(v_t) \in G_\varepsilon(p)`$. The *$`\varepsilon`$-approximate convex report dimension* $`D_\varepsilon(R)`$ (or $`D_\varepsilon`$) is the least integer $`d \ge 0`$ admitting an $`\varepsilon`$-calibrated convex surrogate in $`\mathbb{R}^d`$.

</div>

<div class="remark">

**Remark 1** (Calibration vs. attained indirect elicitation). *Attained indirect elicitation* requires $`\arg\min_S \ell_p \ne \varnothing`$ and $`\psi(u) \in G_\varepsilon(p)`$ for every minimizer $`u`$. Neither notion implies the other in general: calibration allows infima approached at infinity or boundary points, whereas attained indirect elicitation can fail calibration even for smooth strongly convex surrogates in $`d \ge 2`$ \[16\]. Every upper bound in this paper certifies strict-gap $`\varepsilon`$-calibration (Definition [2.2](PAPER.pdf#page=4)); every lower bound holds against *either* criterion.

</div>

Fix a reference action $`o \in A`$ and define the contrast map $`T : \mathbb{R}^Y \to \mathbb{R}^A`$ by $`(Tp)_a = R_a(p) - R_o(p)`$. Let $`V = \operatorname{im}(T)`$, $`r = \dim V`$ (the *contrast rank*, independent of $`o`$), and $`K = T(\Delta_Y) \subseteq V`$. Least squares on $`r`$ contrast coordinates is $`0`$-calibrated, so $`D_\varepsilon\le D_0 \le r`$ and $`\varepsilon\le \delta \implies D_\delta \le D_\varepsilon`$.

## Target Decision Problems

For ranking over $`n`$ items (a finite set $`X`$ of size $`n`$), the action set $`A`$ consists of all permutations (bijections $`\pi : X \to \{1, \dots, n\}`$, where $`\pi(i)`$ is the 1-based position of $`i`$), and the outcome set is $`Y = 2^X`$ (all relevance subsets $`y \subseteq X`$, including $`\varnothing`$). All joint laws $`p \in \Delta_{2^X}`$ are allowed. Write $`S_j(\pi) = \{i \in X : \pi(i) \le j\}`$ for the length-$`j`$ prefix.

- **MRR:** $`\mathrm{MRR}(\pi, y) = 1/\min\{\pi(i) : i \in y\}`$ for $`y \ne \varnothing`$, and $`\mathrm{MRR}(\pi, \varnothing) = 0`$. Summation by parts gives, up to the outcome-only constant $`1 - \frac{\mathbf{1}\{y = \varnothing\}}{n+1}`$ (which cancels in all reward differences),
  ``` math
  \label{eq:mrr-sbp}
  \mathrm{MRR}(\pi, y) \equiv -\sum_{j=1}^n \frac{\mathbf{1}\{S_j(\pi) \cap y = \varnothing\}}{j(j+1)}.
  ```

- **MAP:** $`\mathrm{AP}(\pi, y) = \frac{1}{|y|} \sum_{j : \pi^{-1}(j) \in y} \frac{|S_j(\pi) \cap y|}{j}`$ for $`y \ne \varnothing`$, and $`\mathrm{AP}(\pi, \varnothing) = 0`$. Writing $`h_j = |S_j(\pi) \cap y|`$, summation by parts gives, up to an outcome-only constant,
  ``` math
  \label{eq:map-sbp}
  \mathrm{AP}(\pi, y) \equiv \sum_{j=1}^{n-1} \frac{h_j(h_j + 1)}{2 j (j+1) |y|} \quad (y \ne \varnothing),
  ```
  and equivalently $`2\,\mathrm{AP}(\pi, p) = \sum_{i,j \in X} \frac{U_{ij}(p)}{\max(\pi(i), \pi(j))}`$, where $`M_{ij}(p) = \sum_{y \supseteq \{i,j\}} \frac{p_y}{|y|}`$ and $`U = M + \operatorname{diag}(M)`$ \[28\].

- **Binary DCG:** Given strictly decreasing discounts $`d_1 > \dots > d_n`$ and size weight $`u : \mathbb{N}\to \mathbb{R}`$, $`\mathrm{DCG}(\pi, y) = u(|y|) \sum_{i \in y} d_{\pi(i)}`$. *Raw binary DCG* sets $`u \equiv 1`$.

- **Mode, top-$`k`$, and abstention:** Here $`Y = \{1, \dots, n\}`$. Mode has $`A = Y`$ and $`R_a(p) = p_a`$. Top-$`k`$ ($`0 \le k \le n`$) has $`A = \binom{Y}{k}`$ and $`R_S(p) = \sum_{i \in S} p_i`$. Abstention with rejection reward $`\tau \in \mathbb{R}`$ (cost $`c = 1 - \tau`$) has $`A = Y \cup \{\bot\}`$ with $`R_a(p) = p_a`$ ($`a \in Y`$) and $`R_\bot(p) = \tau`$.

## Exact Geometric Law and Factor-Two Inradius Criterion

<div id="thm:transversal" class="theorem">

**Theorem 3** (Exact regret-transversal characterization). *Let $`I`$ be a nonempty index set, $`P_i \in \mathbb{R}_{\ge 0}^Y`$, and $`B_i : A \to \mathbb{R}`$ ($`i \in I`$). There exists an $`\varepsilon`$-calibrated convex surrogate in $`\mathbb{R}^d`$ for $`(P_i, B_i)_{i \in I}`$ (with allowed sets $`G_\varepsilon(i) = \{a : \forall b,\; B_i(b) - B_i(a) \le \varepsilon\}`$) if and only if there exist sites $`u_i \in \mathbb{R}^d`$, heights $`h_{iy} \in \mathbb{R}`$, and levels $`t_i > \sum_{y \in Y} P_{iy} h_{iy}`$ such that on $`H = \operatorname{conv}\{u_i : i \in I\}`$, the lower-envelope functions
``` math
f_y(x) = \inf\big\{s : (x, s) \in \operatorname{conv}\{(u_i, h_{iy}) : i \in I\}\big\}, \qquad b_i(x) = \sum_{y \in Y} P_{iy} f_y(x)
```
satisfy that each $`f_y`$ is finite on $`H`$ (each vertical fiber is bounded below) and each $`b_i`$ is bounded below on $`H`$, and for every forbidden transversal $`(i(a), c(a))_{a \in A}`$ with $`B_{i(a)}(c(a)) - B_{i(a)}(a) > \varepsilon`$ for all $`a \in A`$,
``` math
\bigcap_{a \in A} \{x \in H : b_{i(a)}(x) \le t_{i(a)}\} = \varnothing.
```
For the full simplex ($`I = \Delta_Y`$, $`P_p = p`$, $`B_p(a) = R_a(p)`$), the minimum such $`d`$ equals $`D_\varepsilon(R)`$. Moreover, $`D_\varepsilon(R) = 0`$ if and only if some action $`a \in A`$ satisfies $`R_b(e_y) - R_a(e_y) \le \varepsilon`$ for all $`b \in A`$ and $`y \in Y`$.*

</div>

<div class="proof">

*Proof sketch.* Given a calibrated surrogate $`(S, L, \psi)`$, pick $`u_i \in S`$ and $`\eta_i > 0`$ witnessing strict separation for $`i`$, and set $`h_{iy} = L_y(u_i)`$, $`t_i = \ell_i(u_i) + \eta_i/2`$. Convexity of $`L_y`$ implies $`f_y \ge L_y`$ on $`H`$, hence $`b_i \ge \ell_i`$; a point $`x`$ in $`\bigcap_a \{b_{i(a)} \le t_{i(a)}\}`$ would violate separation at $`a = \psi(x)`$. Conversely, given $`(u_i, h_{iy}, t_i)`$, take $`S = H`$ and $`L_y = f_y`$. At each $`x \in H`$, the empty-intersection condition yields some $`a \in A`$ that is $`\varepsilon`$-optimal for every $`i`$ with $`b_i(x) \le t_i`$; setting $`\psi(x) = a`$ gives an $`\varepsilon`$-calibrated surrogate with gap $`t_i - \sum_y P_{iy} h_{iy} > 0`$. Each outcome uses its own vertical fiber $`f_y`$, without taking the closure of $`H`$. ◻

</div>

To locate the first drop from contrast rank $`r = \dim V`$, endow $`V`$ with the *spread norm* $`\omega(v) = \max_{a \in A} v_a - \min_{a \in A} v_a`$ and write $`B_t = \{v \in V : \omega(v) \le t\}`$.

<div id="thm:inradius" class="theorem">

**Theorem 4** (Factor-two inradius criterion). *For every finite decision problem $`R`$ with contrast rank $`r = \dim V`$ and every $`\varepsilon\ge 0`$,
``` math
B_{2\varepsilon} \subseteq \operatorname{int}_V K \implies D_\varepsilon= r \implies B_\varepsilon\subseteq \operatorname{int}_V K.
```*

</div>

<div class="proof">

*Proof.* *Lower bound ($`B_{2\varepsilon} \subseteq \operatorname{int}_V K \implies D_\varepsilon= r`$).* For each unit vector $`x`$ on the sphere $`\mathbb{S}_V \subseteq V`$ ($`\dim \mathbb{S}_V = r - 1`$), scaling slightly beyond spread $`2\varepsilon`$ yields a law $`p \in \Delta_Y`$ with $`Tp = \lambda x`$ ($`\lambda > 0`$) and $`\omega(Tp) > 2\varepsilon`$. For this $`p`$, any pair of actions with $`x_b - x_a \ge \omega(x)/2`$ has $`(Tp)_b - (Tp)_a > \varepsilon`$, excluding $`a`$ from $`G_\varepsilon(p)`$. Since $`A`$ is finite and the inequalities are strict and convex in $`p`$, patching local witnesses with a continuous partition of unity gives a continuous map $`p : \mathbb{S}_V \to \Delta_Y`$. For any $`x \in \mathbb{S}_V`$ and $`a \in A`$, either $`\max_b x_b - x_a \ge \omega(x)/2`$ or $`x_a - \min_b x_b \ge \omega(x)/2`$, so $`G_\varepsilon(p(x)) \cap G_\varepsilon(p(-x)) = \varnothing`$. By the antipodal sphere obstruction (Proposition [2.6](PAPER.pdf#page=6)(2)), $`D_\varepsilon\ge r`$; since $`D_\varepsilon\le r`$, equality follows.

*Upper bound ($`B_\varepsilon\not\subseteq \operatorname{int}_V K \implies D_\varepsilon\le r - 1`$).* Hyperplane separation in $`V`$ gives $`v \in B_\varepsilon`$ and $`0 \ne f \in V^*`$ with $`f(Tp) \le f(v)`$ for all $`p \in \Delta_Y`$. Shift outcome columns to $`w_y = Te_y - v \in V`$, so $`f(w_y) \le 0`$. Fix $`z \in V`$ with $`f(z) = 1`$. Project action mixtures $`\mu \in \Delta_A`$ to their expectations on $`\ker f`$, obtaining a compact convex domain $`S \subseteq (\ker f)^* \cong \mathbb{R}^{r-1}`$. Define the concave roof height $`h(u) = \max\{\langle \mu, -z \rangle : \mu \in \Delta_A,\; \pi_{\ker f}(\mu) = u\}`$. Writing $`w_y = \bar{w}_y + f(w_y) z`$ with $`\bar{w}_y \in \ker f`$ and $`f(w_y) \le 0`$, the loss $`L_y(u) = -\langle u, \bar{w}_y \rangle + f(w_y) h(u)`$ is convex in $`u`$ and satisfies $`\ell_p(u) = -\max_{\mu \in \mathrm{fiber}(u)} \sum_a \mu_a (Tp - v)_a`$. Decode $`u`$ to a largest-weight action $`\psi(u)`$ of a mixture $`\mu^* \in \mathrm{fiber}(u)`$ attaining $`h(u)`$ (weight $`\ge 1/|A|`$). Shifted winners have original regret at most $`\omega(v) \le \varepsilon`$; any non-winner incurs excess surrogate risk at least $`1/|A|`$ times the smallest positive shifted reward gap, certifying strict-gap $`\varepsilon`$-calibration in $`r - 1`$ coordinates. ◻

</div>

<div id="cor:certs" class="corollary">

**Corollary 5** (One-sided cut ratio and bilinear sketch certificates).

1.  **(Cut-ratio certificate.)* If a signed vector $`v \in \mathbb{R}^Y`$ and a linear functional $`g : \mathbb{R}^Y \to \mathbb{R}`$ vanishing on $`\ker T`$ satisfy $`g(e_y) \le 1`$ for all $`y \in Y`$, $`g(v) > 0`$, and $`\omega(Tv) \le \varepsilon g(v)`$, then $`D_\varepsilon\le r - 1`$. Note that $`g(e_y)`$ may take arbitrarily large negative values.*

2.  **(Proxy and bilinear sketch.)* If $`W \in \mathbb{R}^{A \times Y}`$ and $`c \in \mathbb{R}^Y`$ satisfy $`c_y \le R_{ay} - W_{ay} \le c_y + \varepsilon`$ for all $`a, y`$, then $`D_\varepsilon(R) \le \operatorname{rank}_{\mathrm{contrast}}(W)`$. In particular, if $`R_{ay} = \langle f_a, g_y \rangle + \delta_{ay}`$ with $`f_a, g_y \in \mathbb{R}^d`$ and $`|\delta_{ay}| \le \varepsilon/2`$, then $`D_\varepsilon(R) \le d`$.*

</div>

<div id="prop:engines" class="proposition">

**Proposition 6** (Chord-length kernel bound and antipodal obstructions).

1.  **(Kernel chord bound.)* If a convex surrogate in $`\mathbb{R}^d`$ achieves $`\varepsilon`$-calibration (or attained indirect elicitation) for $`R`$ and $`p \in \Delta_Y`$ is a strictly positive tie ($`Tp = 0`$), then there exists a linear map $`H : \mathbb{R}^Y \to (\mathbb{R}^d)^*`$ with $`Hp = 0`$ such that every pair of laws in $`p + \ker H`$ shares an $`\varepsilon`$-optimal action. Consequently, every $`x \in \ker H`$ with $`\sum_y x_y = 0`$ and $`-s p \le x \le t p`$ ($`s, t > 0`$) satisfies $`\omega(Tx) \le (s + t)\varepsilon`$. On any embedded face $`e : X \hookrightarrow Y`$ with positive weights $`b \in \mathbb{R}_{>0}^X`$ supporting a tie ($`T(e_* b) = 0`$), there exists a linear map $`H_e : \mathbb{R}^X \to (\mathbb{R}^d)^*`$ such that every $`x \in \ker H_e`$ with $`|x_i| \le u b_i`$ ($`u > 0`$) satisfies $`\omega(T(e_* x)) \le 2 u \|b\|_1 \varepsilon`$, without spending a coordinate to enforce $`\sum_i x_i = 0`$.*

2.  **(Antipodal sphere obstruction.)* Let $`k \ge 1`$ and let $`p : \mathbb{S}^{k-1} \to \Delta_Y`$ be continuous. If $`G_\varepsilon(p(x)) \cap G_\varepsilon(p(-x)) = \varnothing`$ for all $`x \in \mathbb{S}^{k-1}`$, then $`D_\varepsilon\ge k`$.*

3.  **(Constrained disjoint-support obstruction.)* Let $`b : \Delta_Y \to \mathbb{R}`$ be continuous. If every pair of disjoint-support laws $`p, q \in \Delta_Y`$ with $`b(p) = b(q)`$ satisfies $`G_\varepsilon(p) \cap G_\varepsilon(q) = \varnothing`$, then $`D_\varepsilon\ge |Y| - 2`$.*

</div>

<div class="proof">

*Proof sketch of (2)–(3).* For (2), patching local near-optimal report pairs for $`p(x)`$ and $`p(-x)`$ by a continuous partition of unity on $`\mathbb{S}^{k-1}`$ (without selecting continuous minimizers) yields a continuous map into $`\mathbb{R}^d`$ whose antipodal difference vanishes by Borsuk–Ulam whenever $`d < k`$, forcing a common $`\varepsilon`$-optimal action. For (3), apply the same patching on the $`(|Y|-2)`$-sphere of zero-sum vectors in $`\mathbb{R}^Y`$, with $`p(z), p(-z) \in \Delta_Y`$ the normalized positive and negative parts of $`z`$ (disjoint supports), and pair report differences with the scalar $`b(p(z)) - b(p(-z))`$. Whenever $`d + 1 < |Y| - 1`$, Borsuk–Ulam forces both report coincidence and $`b(p(z)) = b(p(-z))`$, yielding a common $`\varepsilon`$-optimal action. ◻

</div>

# Mean Reciprocal Rank: Two Growth Transitions and First Drop

For $`n = |X|`$ items, exact MRR has contrast rank $`r_n = 2^n - n - 1`$ (vectors constant on each size layer $`|y| = j`$, $`0 \le j \le n`$, form the $`(n+1)`$-dimensional tie kernel). Write $`N(n, k) = \sum_{j=0}^k \binom{n}{j}`$ and $`F(k) = k^2(k+1)`$.

#### A concrete check at tolerance $`\varepsilon= 0.1`$: prefix truncation versus sharper depth bounds.

Suppose we tolerate additive Bayes regret $`\varepsilon= 0.1`$. Because any first relevant item arriving after position $`9`$ contributes at most $`1/10 = 0.1`$ to MRR, discarding all terms beyond the first nine positions suffices for a one-sided approximation of the MRR objective within $`0.1`$. Crucially, however, *nine positions do not mean nine report coordinates*: the decoder does not know in advance which items sit at the top of the optimal ranking, so tracking miss probabilities $`\Pr[S \cap Y = \varnothing]`$ across every prefix $`S \subseteq X`$ of size at most $`9`$ yields $`N(n, 9) = \sum_{j=0}^9 \binom{n}{j} = O(n^9)`$ coordinates (with degree $`\lceil 1/\varepsilon\rceil - 1 = 9`$ under this elementary $`1/(k+1)`$ bound). Importantly, nine positions are *sufficient* here, not necessary: the truncated-RR analysis of \[1\] (Theorems 12–13) tightens the full-RR regret transfer from $`1/(K+1)`$ to a sharp constant $`C_K \sim 1/(eK)`$, giving worst-case added regret $`\approx 0.08514 < 0.1`$ already at depth $`K = 4`$ and hence an $`O(n^4)`$ report at $`\varepsilon= 0.1`$. Both constructions are polynomial at fixed $`\varepsilon> 0`$ with degree growing as $`\varepsilon`$ shrinks.

#### Why the lower bound is the turning point.

The fact that prefix truncation ceases to be polynomial when $`\varepsilon_n \to 0`$ proves nothing on its own about other convex surrogates or cleverer sketches. The real turning point is showing that *no* low-dimensional calibrated convex loss can escape superpolynomial growth when $`\varepsilon_n \to 0`$. At the uniform tie law, any $`d`$-dimensional $`\varepsilon`$-calibrated convex surrogate restricts all reward contrasts along a kernel $`K_0`$ of codimension at most $`d + k + 1`$. Because adjacent swaps relate prefix-miss moments of size $`\le k`$ to degree-$`k`$ Walsh characters $`\chi_T(y) = (-1)^{|T \cap y|}`$ ($`|T|=k`$), Hahn–Banach duality converts a small-dimension calibrated surrogate into a single $`d`$-dimensional subspace $`U \subseteq \mathbb{R}^{\binom{n}{k}}`$ that approximates the large family of $`\binom{n}{k}`$ sign functions $`\chi_T`$ on relevance subsets to mean absolute error $`1/16`$ per coordinate. Because these Hahn–Banach approximants carry no $`L^2`$ or $`L^\infty`$ bound, we replace $`L^2`$ orthogonality by diagonal leverage rescaling and an eighth-moment $`L^1`$-rigidity theorem, forcing $`d`$ to grow superpolynomially whenever $`k \to \infty`$.

#### Guide to the four parts of Theorem [3.1](PAPER.pdf#page=8).

For specialists, Theorem [3.1](PAPER.pdf#page=8) states the four exact finite inequalities underlying Corollary [3.2](PAPER.pdf#page=8): Part (1) (prefix truncation) yields the polynomial upper bound at fixed $`\varepsilon> 0`$; Part (2) (uniform multi-scale Chebyshev filter) gives a baseline subexponential upper bound; Part (3) (length-adaptive $`\gamma_2`$-factorization plus one Johnson–Lindenstrauss projection) sharpens $`\varepsilon= 1/n`$ to $`2^{O(\sqrt{n})}`$; and Part (4) (Walsh $`L^1`$-rigidity) establishes both the superpolynomial lower bound for every vanishing $`\varepsilon_n \to 0`$ and the exponential lower bound at $`\varepsilon\le 2^{-cn}`$.

## Growth Regimes

<div id="thm:mrr-growth" class="theorem">

**Theorem 7** (Finite MRR dimension bounds). *Let $`n = |X| \ge 1`$ and $`\varepsilon\ge 0`$.*

1.  **(Prefix truncation.)* For any integer $`k \ge 0`$, if $`1/(k+1) \le \varepsilon`$, then $`D_\varepsilon^{\mathrm{MRR}} \le N(n, k) \le (n+1)^k`$.*

2.  **(Uniform multi-scale filter.)* For any integers $`m \ge 1`$ and $`r \ge 0`$, if $`n \le 4^r m`$ and $`4^{-m} \le \varepsilon`$, then with $`q = (2 + 16\cdot 2^r)m`$, $`D_\varepsilon^{\mathrm{MRR}} \le N(n, q) \le 2^{(r+2)q}`$.*

3.  **(Length-adaptive $`\gamma_2`$ prefix sketch.)* If $`0 < \varepsilon\le 1`$ and integers $`1 \le L \le n`$, $`m \ge 1`$, $`b, w \ge 0`$ satisfy
    ``` math
    n \le 2^b L, \qquad Lm \le w^2, \qquad 512 \cdot 4^{-m} \le \varepsilon L, \qquad \frac{1}{L+1} - \frac{1}{n+1} \le \frac{\varepsilon}{8},
    ```
    then
    ``` math
    D_\varepsilon^{\mathrm{MRR}} \le \left\lceil \frac{32768(n^2+2)}{\varepsilon^2}\, 2^{144(b+8)w} \right\rceil.
    ```*

4.  **(Walsh $`L^1`$-rigidity lower bound.)* For any integer $`k \ge 0`$, if $`32 \cdot 3^k F(k) \varepsilon\le 1`$ and $`M = \binom{n}{k}`$, then
    ``` math
    M^4 \le 8 M \big(128 \cdot 7^k (D_\varepsilon^{\mathrm{MRR}} + k + 1)\big)^4.
    ```
    In particular, for any integer $`s \ge 0`$, whenever $`(2^s + 1)k \le n`$ and $`\varepsilon\le 2^{-5(k+1)}`$,
    ``` math
    2^{3sk} \le 2^{31 + 12k} (D_\varepsilon^{\mathrm{MRR}} + k + 1)^4.
    ```*

</div>

<div id="cor:mrr-asymp" class="corollary">

**Corollary 8** (Asymptotic MRR regimes).

- **Fixed $`\varepsilon> 0`$:* $`D_\varepsilon^{\mathrm{MRR}} \le (n+1)^{\lceil 1/\varepsilon\rceil - 1}`$ (polynomial).*

- **Any vanishing $`\varepsilon_n \to 0`$:* for every fixed $`k \ge 1`$, eventually $`D_{\varepsilon_n}^{\mathrm{MRR}} = \Omega_k(n^{3k/4})`$ (superpolynomial).*

- **Inverse-polynomial $`\varepsilon= n^{-c}`$ ($`c > 0`$ fixed):* substituting $`k = \lfloor (c/5)\log_2 n \rfloor - 1`$ and $`s = \lfloor \log_2(n/k - 1) \rfloor`$ into (4), and $`L = \min(n, \lceil 8/\varepsilon\rceil)`$, $`b = \lceil \log_2(n/L) \rceil`$, $`m = \max(1, \lceil \log_4(512/(\varepsilon L)) \rceil)`$, $`w = \lceil \sqrt{Lm} \rceil`$ into (3), yields
  ``` math
  2^{\Omega_c(\log^2 n)} \le D_{n^{-c}}^{\mathrm{MRR}} \le \begin{cases}
  2^{O_c(n^{c/2}\log n)} & 0 < c < 1, \\
  2^{O(\sqrt{n})} & c = 1, \\
  2^{O_c(\sqrt{n\log n})} & c > 1.
  \end{cases}
  ```*

- **Full precision range:* for all $`0 < \varepsilon\le 1`$,
  ``` math
  \log_2(1 + D_\varepsilon^{\mathrm{MRR}}) \le \begin{cases}
  O\big(\sqrt{n(1 + \log(1/(n\varepsilon)))}\big) & 0 < \varepsilon\le 1/n, \\
  O\big((1 + \log(n\varepsilon))/\sqrt{\varepsilon}\big) & 1/n \le \varepsilon\le 1.
  \end{cases}
  ```
  Hence $`\log(1/\varepsilon) = o(n)`$ gives subexponential dimension, while $`\varepsilon\le 2^{-cn}`$ (taking $`s=5`$ and $`k = \lfloor \min(c/10,\, 1/33)\,n \rfloor`$) forces exponential dimension $`D_\varepsilon^{\mathrm{MRR}} \ge 2^{\Omega_c(n)}`$.*

</div>

*Parameter check.* At $`\varepsilon= n^{-c}`$ ($`c > 0`$), $`5(k+1) \le c\log_2 n`$ holds for $`k = \lfloor(c/5)\log_2 n\rfloor - 1`$, yielding $`3sk/4 = \frac{3c}{20}\log_2^2 n - O_c(\log n\log\log n)`$. For the upper bound when $`0 < \varepsilon\le 1/n`$, take $`L = n`$ and $`b = 0`$: if $`m \le n`$, the prefactor logarithm $`O(\log n + m)`$ is absorbed into $`O(\sqrt{nm})`$; if $`m > n`$, the trivial exact bound $`D_\varepsilon\le 2^n \le 2^{\sqrt{nm}}`$ applies. When $`1/n \le \varepsilon\le 1`$, $`1 \le \varepsilon L \le 9`$ gives $`m \le 5`$, $`b = O(1 + \log(n\varepsilon))`$, and $`w = O(1/\sqrt{\varepsilon})`$.

<div class="proof">

*Proof of Theorem [3.1](PAPER.pdf#page=8).* **Parts (1)–(2).** By [1](PAPER.pdf#page=5), discarding prefixes $`j > k`$ incurs one-sided error $`< 1/(k+1) \le \varepsilon`$, and each miss indicator of size $`\le k`$ lies in the span of the $`N(n, k)`$ containment monomials of order $`\le k`$, proving (1) via Corollary [2.5](PAPER.pdf#page=6)(2). For (2), set $`t = |S_j \cap y|`$, $`P_m(t) = \prod_{i=1}^m (1 - t/i)`$ (so $`P_m(0) = 1`$, $`P_m(1)=\dots=P_m(m)=0`$, $`|P_m(t)| = \binom{t-1}{m}`$ for $`t > m`$), and
``` math
W(t) = \prod_{\ell=0}^{r-1} \left(\frac{T_{2^{r-\ell}}\big(1 + \tfrac{2(4^\ell m - t)}{n}\big)}{T_{2^{r-\ell}}\big(1 + \tfrac{2\cdot 4^\ell m}{n}\big)}\right)^4.
```
For $`m < t \le n`$, the dyadic scale covering $`t`$ yields $`t|W(t)| \le m/6`$, hence $`|P_m(t)W(t)^m| \le 2^{-m}`$. Negating the square $`-(P_m(t)W(t)^m)^2`$ approximates $`-\mathbf{1}\{t=0\}`$ one-sidedly within $`[0, 4^{-m}]`$ at degree at most $`q = (2 + 16\cdot 2^r)m`$; the telescoping prefix weights sum to $`< 1`$.

**Part (3): Length-adaptive $`\gamma_2`$-factorization.** Say a matrix $`M`$ has *cost $`B`$* if $`M_{ay} = \langle u_a, v_y \rangle`$ with $`\|u_a\|_2^2, \|v_y\|_2^2 \le B`$. Direct sums add costs, tensor products multiply costs, and row restriction preserves cost.

1.  *Local filter.* Discard prefixes $`j > L`$ (error $`\le \varepsilon/8`$). For $`1 \le j \le L`$, pick $`p \ge 0`$ with $`8^p j \le L < 8^{p+1} j`$, set $`q = \min(j, m+3p)`$, and take minimal $`r`$ with $`j \le 4^r q`$. Replace $`(n, m)`$ by $`(j, q)`$ in the Chebyshev filter. If $`q = j`$ the miss is exact; otherwise the filter error is at most $`4^{-q} = 4^{-m} 64^{-p}`$. Since $`1/[j(j+1)] \le 64 \cdot 8^{2p}/L^2 = 64 \cdot 64^p/L^2`$, the $`64^{\pm p}`$ factors cancel, leaving weighted error at most $`64\cdot 4^{-m}/L^2 \le \varepsilon/(8L)`$. Summing over $`j \le L`$ adds at most $`\varepsilon/8`$, so together with the tail error $`\le \varepsilon/8`$ the total approximation error is at most $`\varepsilon/4`$.

2.  *Common cost budget.* Put $`C = 2^b 8^{p+1}`$, so $`n \le Cj`$. Since $`|S_j \cap y|`$ has cost $`n`$, $`P_q`$ has cost at most $`\binom{n+q}{q} \le (24C)^{2^r q}`$. Each Chebyshev argument has cost $`\le 8C`$, and $`T_{2d} = 2T_d^2 - 1`$ keeps degree-$`d`$ cost $`\le (24C)^d/3`$ while the normalizer is $`\ge 1`$. Raising to power $`4`$ across scales, taking the $`q`$th power, multiplying by $`P_q`$, and squaring bounds local cost by $`(24C)^{18 \cdot 2^r q}`$. Minimality gives $`4^r q \le 4j`$ and $`q \le 3m 2^p`$, so $`(2^p 2^r q)^2 \le 12 Lm \le 12 w^2`$, while $`\log_2(24C) \le (b+8)2^p`$. Every prefix $`j \le L`$ therefore shares budget $`B = 2^{72(b+8)w}`$, preserved by the weighted sum.

3.  *Single projection.* The row and column vector families together have size $`n! + 2^n \le 2^{n^2+1}`$. A single sign-matrix Johnson–Lindenstrauss projection on their rescaled union spends another $`\varepsilon/4`$ uniform error at dimension $`\lceil 32768(n^2+2)B^2/\varepsilon^2 \rceil`$. Corollary [2.5](PAPER.pdf#page=6)(2) completes (3).

**Part (4): Walsh $`L^1`$ rigidity.** At the uniform tie $`p_{\mathrm{unif}}(y) = 2^{-n}`$, augment $`H`$ from Proposition [2.6](PAPER.pdf#page=6)(1) with $`k+1`$ reference miss moments (sizes $`0, \dots, k`$), forming a kernel $`K_0`$ of codimension $`\le d = D_\varepsilon+ k + 1`$. On $`K_0`$, $`\omega(Tx) \le 2\cdot 2^n \varepsilon\|x\|_\infty`$. Adjacent item swaps connect any size-$`j`$ prefix to its reference in at most $`j`$ steps, bounding every miss moment of size $`\le k`$ by $`F(k)\omega(Tx)`$. Since $`\chi_{\{i\}}(y) = 2\cdot \mathbf{1}\{i \notin y\} - 1`$, expanding each degree-$`k`$ Walsh character $`\chi_T`$ ($`|T|=k`$) yields $`|\langle \chi_T, x \rangle| \le 3^k F(k)\omega(Tx) \le (2^n/16)\|x\|_\infty`$ whenever $`32\cdot 3^k F(k)\varepsilon\le 1`$. Extending each $`\chi_T|_{K_0}`$ by Hahn–Banach without increasing $`\ell_1`$-norm and subtracting gives approximants $`w_T \in K_0^\perp`$ ($`\dim K_0^\perp \le d`$) with $`\mathbb{E}_{y \sim \mathrm{unif}}|\chi_T(y) - w_T(y)| \le 1/16`$. Expanding each $`w_T`$ in a basis of $`K_0^\perp`$ shows that for every $`y \in 2^X`$, the $`M`$-vector $`w(y) = (w_T(y))_{|T|=k} \in \mathbb{R}^M`$ lies in a single $`d`$-dimensional subspace $`U \subseteq \mathbb{R}^M`$ (where $`M = \binom{n}{k}`$).

Because Hahn–Banach approximants have no $`L^2`$ or $`L^\infty`$ bound, we cannot apply $`L^2`$ orthogonality. Instead, for any sign vector $`Z(y) \in \{-1, 1\}^M`$ satisfying $`\mathbb{E}\langle c, Z \rangle^{2r} \le (L\|c\|_2^2)^r`$ ($`r \ge 1`$) approximated in mean absolute error $`\le 1/16`$ per coordinate by $`w(y) \in U`$ ($`\dim U \le d`$):

1.  Set $`t = 32d/M`$, initialize $`D = I_M`$, and repeatedly halve any $`D_i`$ whose weighted leverage
    ``` math
    \sup_{u \in U \setminus \{0\}} \frac{D_i^2(Du)_i^2}{\|Du\|_2^2}
    ```
    exceeds $`t`$. Let $`P`$ be the orthogonal projector onto $`DU`$. Because $`D_i \le 1`$, each halving lowers $`P_{ii} = \sup_{u \in U \setminus \{0\}} (Du)_i^2/\|Du\|_2^2`$ by at most a factor of $`4`$, so every modified coordinate retains $`P_{ii} \ge t/4`$, giving $`t(1 - D_i) \le 4 P_{ii}`$. Summing over $`i`$ yields $`t(M - \sum_i D_i) \le 4\operatorname{tr}(P) \le 4d`$, so $`\sum_i D_i \ge 7M/8`$. Setting $`C = DP`$, row $`i`$ of $`C`$ has squared $`\ell_2`$-norm $`D_i^2 P_{ii} \le t`$, and $`(D - C)^\top u = Du - P(Du) = 0`$ for every $`u \in U`$ (so $`\langle (D-C)Z, u \rangle = 0`$).

2.  Where $`\|CZ\|_\infty \le 1/2`$, pairing $`(D-C)Z`$ with $`Z - w`$ (using $`\langle (D-C)Z, w \rangle = 0`$ and $`|((D-C)Z)_i| \le 2`$) gives $`\sum_i D_i \le M/2 + 2\|Z - w\|_1`$; elsewhere charge $`M 4^r \sum_i (CZ)_i^{2r}`$. Taking expectations yields $`\frac{7}{8}M \le \frac{M}{2} + \frac{M}{8} + M^2 (4Lt)^r`$, hence $`M^r \le 4M(128 Ld)^r \le 8M(128 Ld)^r`$.

3.  Cube induction on $`n`$ proves the eighth-moment bound $`r = 4, L = 7^k`$ for $`Z(y) = (\chi_T(y))_{|T|=k}`$ ($`M = \binom{n}{k}`$), proving (4).

 ◻

</div>

## Exact First-Drop Scale for MRR

<div id="thm:mrr-drop" class="theorem">

**Theorem 9** (MRR first-drop threshold). *Let $`r_n = 2^n - n - 1`$ and $`e_n^{\mathrm{MRR}} = \inf\{\varepsilon\ge 0 : D_\varepsilon^{\mathrm{MRR}} < r_n\}`$.*

1.  *If $`n \ge 1`$, $`\varepsilon\ge 0`$, and $`12 n^2(n+1) 3^n \varepsilon< \sqrt{n+1}`$, then $`D_\varepsilon^{\mathrm{MRR}} = r_n`$.*

2.  *If $`n \ge 3`$, $`\varepsilon\ge 0`$, and $`4500 \sqrt{n+1} \le \varepsilon n^3 3^n`$, then $`D_\varepsilon^{\mathrm{MRR}} < r_n`$.*

*Consequently, $`e_n^{\mathrm{MRR}} = \Theta(3^{-n} n^{-5/2})`$.*

</div>

<div class="proof">

*Proof sketch.* *(1) Persistence.* Set $`p_j = \binom{j}{\lfloor j/2 \rfloor}`$ and $`Z = \sum_{j=0}^n \binom{n}{j} p_j`$, and apply Proposition [2.6](PAPER.pdf#page=6)(1) at the strictly positive tie law $`p(y) = p_{|y|}/Z`$ to obtain a linear map $`H : \mathbb{R}^{2^X} \to (\mathbb{R}^{D_\varepsilon})^*`$. Augment $`H`$ with $`n+1`$ reference miss moments (one per level $`0, \dots, n`$). For any $`v`$ in the combined kernel, let $`Z_v(t) = \sum_{y \subseteq t} v_y`$, $`f(s) = -Z_v(s^c)/[|s|(|s|+1)]`$ ($`s \ne \varnothing`$), and $`f(\varnothing) = 0`$; then $`f`$ vanishes along the reference chain and complete chain sums have spread at most $`D \le 2Z\varepsilon\max_y |v_y|/p_{|y|}`$. Let $`W(s) \le D`$ be the spread of partial chain sums ending at $`s`$. Appending $`i, j`$ in opposite orders gives $`|f(s \cup \{i\}) - f(s \cup \{j\})| \le W(s \cup \{i,j\}) - W(s)`$. Pulling elements of any target chain forward telescopes these potential differences, yielding $`\sum_{s \text{ on chain}} |f(s)| \le 2nD`$ on every chain. Averaging chains inside $`y`$ weights each $`t \subseteq y`$ by $`1/\binom{|y|}{|t|} \ge 1/p_{|y|}`$; Möbius inversion yields $`|v_y| \le 2F(n)D p_{|y|}`$. Thus $`4F(n)Z\varepsilon< 1`$ forces $`v = 0`$, so $`D_\varepsilon+ (n+1) \ge 2^n`$; the estimate $`\sqrt{n+1}\, Z \le 3\cdot 3^n`$ finishes (1).

*(2) Deletion.* Fix $`m = \lfloor n/3 \rfloor \ge 1`$ and $`A \subseteq U \subseteq X`$ with $`|A| = m, |U| = 3m`$. Define $`v`$ via $`Z_v(t) = -(n-j)(n-j+1)|t \cap A|(\mathbf{1}_{j=m} - \mathbf{1}_{j=m+1})`$ ($`j = |t|`$). Along every permutation, the two layers cancel except for one item’s membership in $`A`$, so every score lies in $`[-1, 0]`$. Under Möbius inversion, the alternating signs add: for $`m \le j \le 3m`$, $`|v_y| \ge 2m^2 \binom{j}{m}|y \cap A|`$, giving sets $`s_j, t_j \subseteq U`$ of size $`j`$ with $`v_{s_j} - v_{t_j} \ge m^2 \binom{j}{m}(3m-j)`$. Defining $`g_z(x) = \sum_{y \subseteq U}(x_y - x_{z_{|y|}})`$ ($`z \in \{s, t\}`$), $`g_z`$ vanishes on ties, has all coordinate entries $`\le 1`$, and either $`g_t(v)`$ or $`g_s(-v)`$ is at least $`\frac{m^2}{2}\sum_{j=0}^{3m}\binom{3m}{j}\binom{j}{m}(3m-j) = \frac{m^3}{2}\binom{3m}{m}2^{2m} = \Theta(n^3 3^n/\sqrt{n})`$. Corollary [2.5](PAPER.pdf#page=6)(1) finishes (2). ◻

</div>

# Mean Average Precision: Linear Collapse and Harmonic First Drop

Exact MAP on $`n \ge 2`$ items has contrast rank $`r_n^{\mathrm{MAP}} = n + \binom{n}{2} - 2`$.

## Fixed-Error Linear Dimension

<div id="thm:map-linear" class="theorem">

**Theorem 10** (MAP collapses to linear dimension). *Let $`n = |X| \ge 1`$.*

1.  *For every $`\varepsilon> 0`$ and integer $`L \ge 1`$ with $`4 \le \varepsilon 2^L`$, $`D_\varepsilon^{\mathrm{MAP}} \le 22528(3L\cdot 2^L)^2 n`$. Choosing the least such $`L`$ yields $`D_\varepsilon^{\mathrm{MAP}} = O(n\varepsilon^{-2}\log^2(1/\varepsilon))`$ for $`0 < \varepsilon\le 1/2`$.*

2.  *For every $`\varepsilon\ge 0`$ and integer $`k \ge 0`$ with $`k+1 \le n`$ and $`4n\varepsilon< k+1`$, $`D_\varepsilon^{\mathrm{MAP}} \ge n - (2k+1)`$. In particular, for every $`0 < \varepsilon< 1/8`$, $`n(1 - 8\varepsilon) - 1 \le D_\varepsilon^{\mathrm{MAP}} \le C(\varepsilon) n`$.*

</div>

<div class="proof">

*Proof sketch.* *(1) Banded set-sketching.* Set $`\phi(s) = (\mathbf{1}_s, \mathbf{1}_s \otimes \mathbf{1}_s)/|s|`$ ($`s \ne \varnothing`$), $`\phi(\varnothing) = 0`$; then $`\|\phi(s)\|_2^2 \le 2`$ and by [2](PAPER.pdf#page=5) the $`j`$th MAP summand is $`\langle \phi(S_j(\pi)), \phi(y) \rangle / [2(j+1)] \le \min(1/(2r), r/[j(j+1)])`$ for $`r = |y| > 0`$. Set $`Q = 2^L`$ and assign $`r`$ to band $`i`$ where $`\lfloor M/Q \rfloor < r \le M = \lfloor n/Q^i \rfloor`$, retaining prefixes $`u < j \le v`$ with $`u = \lfloor M/Q^2 \rfloor`$ and $`v = MQ`$. Truncation costs $`\le 1/(2Q) + 1/Q`$, and approximating $`\langle \phi(S_j), \phi(y) \rangle`$ within $`1/(3LQ)`$ on $`(u, v]`$ costs $`\le 1/(2Q)`$. For $`t = \max(0, i-1)`$, the number of *subsets* of size $`\le v`$ is at most $`2^{b_t}`$ with $`b_t = (t+2)\lfloor n/2^t \rfloor + 2`$. Sign-matrix JL projection sketches band $`i`$’s subset Gram matrix in dimension $`1024(2b_t+2)(3LQ)^2`$. Stacking band sums on the permutation side and activating only $`y`$’s band on the outcome side gives uniform error $`\le 2/Q \le \varepsilon/2`$, with $`\sum_{i=0}^{n-1}(2b_{\max(0,i-1)}+2) \le 22n`$.

*(2) Moment-curve lower bound.* Assign distinct codes $`c_1, \dots, c_n \in \mathbb{R}`$ and let $`W \subseteq \mathbb{R}^n`$ annihilate degree-$`\le 2k`$ polynomial evaluations ($`\dim W \ge n - 2k - 1`$). Every nonzero $`x \in W`$ has at least $`k+1`$ strictly positive and $`k+1`$ strictly negative entries. On $`\mathbb{S}_W`$, clip positive entries at their $`(k+1)`$st largest value, divide by that cap, and form independent product laws on $`2^X`$. Every supported set contains a $`(k+1)`$-core and is disjoint from every supported set at $`-x`$. Promoting each core to the first $`k+1`$ seats shows that any common $`\varepsilon`$-optimal permutation forces $`(k+1)/(4n) \le \varepsilon`$, contradicting $`4n\varepsilon< k+1`$. Proposition [2.6](PAPER.pdf#page=6)(2) gives $`D_\varepsilon^{\mathrm{MAP}} \ge \dim W`$. ◻

</div>

## Exact First-Drop Scale for MAP

<div id="thm:map-drop" class="theorem">

**Theorem 11** (MAP first-drop threshold). *Let $`r_n^{\mathrm{MAP}} = n + \binom{n}{2} - 2`$ and $`e_n^{\mathrm{MAP}} = \inf\{\varepsilon\ge 0 : D_\varepsilon^{\mathrm{MAP}} < r_n^{\mathrm{MAP}}\}`$, where $`\log`$ denotes the natural logarithm.*

1.  **(Elementary persistence, $`n \ge 2`$.)* If $`64(n^2 + \binom{n}{2})\varepsilon< 1`$, then $`D_\varepsilon^{\mathrm{MAP}} = r_n^{\mathrm{MAP}}`$.*

2.  **(Sharp-order persistence, $`n \ge 3`$.)* If $`3 \cdot 10^{12} n\sqrt{n}\, \varepsilon< 1 + \log n`$, then $`D_\varepsilon^{\mathrm{MAP}} = r_n^{\mathrm{MAP}}`$.*

3.  **(Deletion, $`m \ge 1`$, $`2m+1 \le n`$.)* If $`2(1 + \log n) \le \varepsilon n \sqrt{2m}`$, then $`D_\varepsilon^{\mathrm{MAP}} < r_n^{\mathrm{MAP}}`$.*

*Taking $`m = \lfloor (n-1)/2 \rfloor`$ for $`n \ge 3`$ yields $`e_n^{\mathrm{MAP}} = \Theta((1 + \log n)/n^{3/2})`$.*

</div>

<div class="remark">

**Remark 2** (Constants). The constant $`3 \cdot 10^{12}`$ in (2) (and $`1.44 \cdot 10^9`$ in the spectral estimate below) reflects keeping uniform explicit constants across the harmonic block-exchange and sinusoidal rounding inequalities for clean formalization; part (1) is tighter for moderate $`n`$, while (2) and (3) match up to constants in $`n`$.

</div>

<div class="proof">

*Proof sketch.* *(3) Star-matrix cut certificate.* Recall $`M_{ij}(v) = \sum_{y \supseteq \{i,j\}} v_y/|y|`$. Choose a center $`a \in X`$ and $`z \in \{-1, 0, 1\}^X`$ supported away from $`a`$ with $`m`$ entries $`+1`$ and $`m`$ entries $`-1`$, and invert to obtain $`v`$ with $`M(v) = -e_a z^\top - z e_a^\top`$. Every MAP score on $`v`$ has magnitude $`\le 1 + \log n`$ (spread $`\le 2(1+\log n)`$). For $`w = \sqrt{2m}\,e_a + z`$ and distinct $`i, j \ne a`$, $`g(x) = \operatorname{tr}M(x) - \frac{n}{4m}(w^\top M(x) w + 2m M_{ij}(x))`$ vanishes on ties, satisfies $`g(e_y) \le \operatorname{tr}M(e_y) \le 1`$, and achieves $`g(v) = n\sqrt{2m}`$. Apply Corollary [2.5](PAPER.pdf#page=6)(1).

*(2) Harmonic operator bound and cube-to-ball duality.* If $`D_\varepsilon^{\mathrm{MAP}} < r_n^{\mathrm{MAP}}`$, Theorem [2.4](PAPER.pdf#page=6) and polarity give $`v`$ of MAP spread $`\le 2\varepsilon`$ and $`g = F \circ M`$ vanishing on ties with $`g(e_y) \le 1`$ and $`g(v) = 1`$, where $`F(I) = F(\mathbf{1}\mathbf{1}^\top) = 0`$ and $`F(\mathbf{1}_s\mathbf{1}_s^\top) \le |s|`$. Let $`H_k = 1 + \log k`$, $`U = M(v) + \operatorname{diag}M(v)`$ (spread $`D = 4\varepsilon`$ for $`\sum_{i,j} U_{ij}/\max(\pi_i,\pi_j)`$, diagonal differences $`\le 2D`$), and let $`V = V^\top`$ zero the diagonal and center off-diagonal entries of $`U`$.

1.  *Operator norm from ordering spread.* Place disjoint blocks $`A, B, C`$ of sizes $`k, l, k`$ ($`1 \le k \le l`$) first, swap $`A`$ and $`C`$, and average over orderings of $`B`$ and a coupled shuffle of $`(A, C)`$. Writing $`R(A, B) = \sum_{i \in A, j \in B} V_{ij}`$ and letting $`\mu`$ be the mean reciprocal over seats $`k+1, \dots, k+l`$ minus that over seats $`k+l+1, \dots, 2k+l`$, comparing internal terms against the empty-middle experiment ($`B = \varnothing`$, pointwise ratio in $`[0, 2]`$) yields $`|R(A,B) - R(C,B)|\mu \le 5 D H_k`$, while pairing middle seats in reverse order proves $`H_l \le 37 H_k l \mu`$. Using $`H_k^2 \le 64 k^{1/4}`$ and $`l^{1/4} H_n \le 4 n^{1/4} H_l`$ gives contrast bound $`P k^{1/4} l^{3/4}`$ ($`P = 50000 D n^{1/4}/H_n`$). Centering disjoint $`l \times l`$ blocks ($`3l \le n`$) via a spare block, thinning to $`\lfloor n/3 \rfloor`$, and taking a random bipartition yields $`|R(A, B)| \le 400 P (k^{1/4}l^{3/4} + l^{1/4}k^{3/4})`$ for *all* rectangles $`A, B`$. Summation by parts with squared increments $`\sum (\Delta k^{1/4})^2 \le 2`$ and $`\sum (\Delta k^{3/4})^2 \le 4\sqrt{n}`$ avoids a logarithmic loss and gives $`\|V\|_\mathrm{op}\le 1.44 \cdot 10^9 D\sqrt{n}/H_n`$.

2.  *One-sided cube duality.* Let $`G`$ discard the diagonal before applying $`F`$. Testing $`x \in \{-2, 2\}^n`$ via its two level sets gives $`G(xx^\top) \le 8n`$, extending by coordinatewise affinity to $`[-2, 2]^n`$. For any $`V = V^\top`$ with $`\|V\|_\mathrm{op}\le 1`$, perturbing uniform signs $`s \in \{-1, 1\}^n`$ to $`x = s + \sin(Vs/64) \in [-2, 2]^n`$ gives $`\|\mathbb{E}[xx^\top] - (I + V/32)\|_\mathrm{op}\le 1/64`$, whence maximizing over the compact unit operator ball yields $`|G(V)| \le 64 \cdot 8n \|V\|_\mathrm{op}= 512 n \|V\|_\mathrm{op}`$.

Bounding the shifted diagonal by $`nD`$ gives $`1 = g(v) \le 512 n \|V\|_\mathrm{op}+ nD`$, contradicting $`3 \cdot 10^{12} n\sqrt{n}\,\varepsilon< H_n`$. ◻

</div>

# Multiclass Mode, Top-$`k`$, Abstention, and Discounted Gain

<div id="thm:mode" class="theorem">

**Theorem 12** (Exact multiclass mode staircase). *For $`n`$-class mode: $`D_\varepsilon^{\mathrm{mode}} = 0`$ if $`n = 1`$; for $`n = 2`$, $`D_\varepsilon^{\mathrm{mode}} = 1`$ if $`\varepsilon< 1`$ and $`0`$ if $`\varepsilon\ge 1`$; for $`n \ge 3`$, $`D_0^{\mathrm{mode}} = n - 1`$, $`D_\varepsilon^{\mathrm{mode}} = 0`$ for $`\varepsilon\ge 1`$, and for $`0 < \varepsilon< 1`$ with $`m = \lceil 1/\varepsilon\rceil - 1 \ge 1`$ ($`m\varepsilon< 1 \le (m+1)\varepsilon`$),
``` math
D_\varepsilon^{\mathrm{mode}} = \begin{cases}
n - 1 & \text{if } (n-1)\varepsilon< 1, \\
\min(n - 2,\, 2m - 1) & \text{if } (n-1)\varepsilon\ge 1.
\end{cases}
```*

</div>

<div class="proof">

*Proof sketch.* For $`(n-1)\varepsilon< 1`$, disjoint supports have peaks $`> \varepsilon`$, forcing $`D_\varepsilon= n-1`$. For $`(n-1)\varepsilon\ge 1`$, restricting to $`\min(n, 2m+1)`$ labels and applying Proposition [2.6](PAPER.pdf#page=6)(3) with $`b(p) = \max_i p_i`$ forces both disjoint supports to exceed $`\varepsilon`$, giving $`D_\varepsilon\ge \min(n-2, 2m-1)`$. For the upper bound at $`(n-1)\varepsilon\ge 1`$, distinguish $`z \in Y`$, work on the $`(n-2)`$-dimensional zero-sum subspace $`u \in \mathbb{R}^{Y \setminus \{z\}}`$, set $`t = -\min_{i \ne z} u_i`$, $`h = 1 - (n-1)t`$, $`w_z = h`$, $`w_i = u_i + t`$, and charge $`2\max(0,-h) - h`$ on $`z`$ and $`2\max(0,-h) - u_i - \frac{1}{n-1}`$ on $`i \ne z`$; decoding $`\arg\max w`$ has excess risk at least $`1/n`$ times the shifted gap. For $`2m-1`$ coordinates, space codes $`e_i`$ by $`32`$, place $`m`$ probes $`(x_j, h_j)`$ with $`\sum_{j=1}^m h_j = 2m`$, set $`q_j = j/(m+1)`$, and use
``` math
L_i(x, h) = \sum_{j=1}^m \Big(\max(|x_j - e_i|, h_j) + (1 - 2q_j)(x_j - e_i) + \tfrac{1}{2}(h_j - 1)^2\Big),
```
decoding $`\arg\max_i s_i(x, h)`$ where $`s_i(x, h) = \max_j (-\max(h_j, |x_j - e_i|))`$. At an optimum $`(x, h)`$, infinitesimal height transfer between probes forces $`p_b \ge p_i - 1/(m+1)`$ whenever $`s_b(x, h) \ge s_i(x, h)`$. ◻

</div>

In particular, at $`\varepsilon= 1/2`$ ($`m = 1`$), a single real coordinate suffices for arbitrarily many classes $`n`$, whereas at every $`\varepsilon< 1/2`$ at least $`3`$ coordinates are needed once $`n \ge 5`$.

<div id="thm:topk" class="theorem">

**Theorem 13** (Top-$`k`$ first breakpoint and two-sided bounds). *Let $`n = |Y| \ge 1`$ and $`0 \le k \le n`$.*

1.  *If $`k = 0`$ or $`k = n`$, $`D_\varepsilon^{\mathrm{top}\text{-}k} = 0`$ for all $`\varepsilon\ge 0`$.*

2.  *For every $`1 \le k < n`$ and $`\varepsilon\ge 0`$, $`D_\varepsilon^{\mathrm{top}\text{-}k} = n - 1 \iff (n-1)\varepsilon< 1`$.*

3.  *For $`1 \le k \le n`$: for any integer $`0 \le m \le n`$ with $`m\varepsilon< k`$, $`D_\varepsilon^{\mathrm{top}\text{-}k} \ge m - 2k + 1`$; for any integer $`m \ge 1`$ with $`\min(k, n-k) \le (m+1)\varepsilon`$, $`D_\varepsilon^{\mathrm{top}\text{-}k} \le 2m - 1`$. Hence $`D_\varepsilon^{\mathrm{top}\text{-}k} = \Theta(\min(n, k/\varepsilon))`$ for $`0 < \varepsilon\le 1/4`$ and $`n \ge 4k`$.*

</div>

<div class="proof">

*Proof sketch.* For (2) upper at $`(n-1)\varepsilon\ge 1`$, boost every slate containing a fixed label $`z`$ by $`\frac{1}{n-1}`$ on each $`i \ne z`$; boosted entries on $`Y \setminus \{z\}`$ sum to $`k`$, so projecting mixtures onto an $`(n-2)`$-dimensional hyperplane and maximizing inclusion of $`z`$ (as in Theorem [2.4](PAPER.pdf#page=6)) gives $`D_\varepsilon\le n-2`$. For (2) lower when $`(n-1)\varepsilon< 1`$, assign prices $`c_i = 0, \dots, n-1`$, set $`b = n^2(p^+ - p^-)`$ on the zero-sum sphere, let $`t`$ be the maximum of $`0`$ and the $`(k+1)`$st smallest of $`c_i + 1 - |b_i|`$, and normalize $`f_i^\pm = \min(1, \max(0, t - c_i \pm b_i))`$ to obtain antipodal laws with normalizers $`\le n-1`$. A common $`\varepsilon`$-optimal slate would have every included index positive on both sides, placing $`k+1`$ values of $`c_i + 1 - |b_i|`$ (all $`k-1`$ non-maximal slate entries plus the two excluded extremes) strictly below their own $`(k+1)`$st order statistic, a contradiction. Part (3) normalizes the clipped moment-curve vector from Theorem [4.1](PAPER.pdf#page=11)(2) by its sum (lower) and takes the top $`k`$ readings of the relative-height probes from Theorem [5.1](PAPER.pdf#page=12) (upper). ◻

</div>

<div id="thm:abstention" class="theorem">

**Theorem 14** (Abstention under additive regret). *For $`n`$-class abstention with rejection reward $`\tau \in \mathbb{R}`$ and tolerance $`\varepsilon\ge 0`$, set $`\theta = \tau + \varepsilon`$ and $`C(\tau, \varepsilon) = n - 1`$ if $`\varepsilon< \tau`$, else $`D_\varepsilon^{\mathrm{mode}}`$.*

1.  *If $`\tau \le 0`$, $`D_\varepsilon^{\mathrm{rej}(\tau)} = D_\varepsilon^{\mathrm{mode}}`$; if $`\theta \ge 1`$, $`D_\varepsilon^{\mathrm{rej}(\tau)} = 0`$.*

2.  *If $`\tau \ge 0`$ and $`m\theta < 1 < (m+1)\theta`$ ($`m \in \mathbb{N}`$), then $`D_\varepsilon^{\mathrm{rej}(\tau)} = \min(C(\tau, \varepsilon),\, 2m)`$.*

3.  *If $`\tau \ge 0`$, $`\varepsilon> 0`$, and $`(m+1)\theta = 1`$ ($`m \in \mathbb{N}`$), then $`\min(C(\tau, \varepsilon),\, 2m) \le D_\varepsilon^{\mathrm{rej}(\tau)} \le \min(C(\tau, \varepsilon),\, 2m + 2)`$, which is exact whenever $`C(\tau, \varepsilon) \le 2m`$.*

</div>

<div class="proof">

*Proof sketch.* The upper bound on open steps combines the exact abstention surrogate at shifted reward $`\theta`$ with the mode surrogate when $`\tau \le \varepsilon`$; at a reciprocal endpoint $`(m+1)\theta = 1`$ with $`\varepsilon> 0`$, decreasing $`\varepsilon`$ slightly enters the adjacent open step and yields the $`2m+2`$ upper bound by antitonicity. For the lower bound, $`m = 0`$ is trivial ($`\min(C, 2m) = 0`$), so assume $`m \ge 1`$. When $`\varepsilon< \tau`$, any zero-mass class loses to $`\bot`$ by $`\tau > \varepsilon`$, so every $`\varepsilon`$-optimal class has positive mass; restricting to $`\min(n, 2m+1)`$ labels, between two disjoint supports at least one has size $`\le m`$ (forcing peak $`> \theta`$ and forbidding $`\bot`$), so Proposition [2.6](PAPER.pdf#page=6)(2) gives $`D_\varepsilon\ge \min(n-1, 2m)`$. When $`0 \le \tau \le \varepsilon`$, $`n \ge 2m+2`$, and $`(m+1)\varepsilon< 1`$, restrict to a face of size $`2m+2`$ with marked label $`z`$ and apply Proposition [2.6](PAPER.pdf#page=6)(3) with
``` math
b(p) = \big[1 - (m+1)\max_i p_i\big]_+ + \tfrac{1}{2}\big(1 - (m+1)\varepsilon\big) p_z.
```
Disjoint supports sharing $`b(p) = b(q)`$ can neither have a peak $`\le \varepsilon`$ nor both reject (which forces complementary $`(m+1)`$-sets disagreeing on $`p_z > 0`$), leaving $`D_\varepsilon\ge (2m+2) - 2 = 2m`$. When $`0 \le \tau \le \varepsilon`$, $`n \le 2m+1`$, and $`(n-1)\varepsilon< 1`$, Proposition [2.6](PAPER.pdf#page=6)(2) on the zero-sum sphere gives $`D_\varepsilon\ge n - 1`$: both disjoint supports have size $`\le n - 1`$ (forbidding any shared class) and at least one has size $`\le m`$ (forcing peak $`> \theta`$ and forbidding shared rejection). In the remaining $`0 \le \tau \le \varepsilon`$ cases ($`(m+1)\varepsilon\ge 1`$ with $`n \ge 2m+2`$, or $`(n-1)\varepsilon\ge 1`$ with $`n \le 2m+1`$; here $`m \ge 1`$ and $`m\theta < 1`$ force $`n \ge 3`$), mapping rejection to a fixed label gives $`D_\varepsilon^{\mathrm{rej}(\tau)} \ge D_\theta^{\mathrm{mode}} \ge \min(n-2, 2m-1) \ge D_\varepsilon^{\mathrm{mode}}`$ via Theorem [5.1](PAPER.pdf#page=12). ◻

</div>

<div id="thm:dcg" class="theorem">

**Theorem 15** (Binary DCG first-drop bounds). *Let $`n \ge 2`$ and let $`d_1 > \dots > d_n`$ be strictly decreasing discounts (extended strictly decreasingly on $`\mathbb{N}`$), with $`\Delta = d_1 - d_n`$ and $`G = \max_{1 \le k < n}(d_k - d_{k+1})`$. Parts (1)–(3) apply to raw binary DCG ($`u \equiv 1`$):*

1.  *If $`\varepsilon< \max(\Delta/2,\, G)`$, then $`D_\varepsilon^{\mathrm{DCG}} = n - 1`$.*

2.  *If $`\varepsilon\ge \min_{1 \le j \le n} \max(d_1 - d_j,\, d_j - d_n)`$, then $`D_\varepsilon^{\mathrm{DCG}} \le n - 2`$.*

3.  *Whenever some seat $`j`$ satisfies $`2d_j = d_1 + d_n`$, $`D_\varepsilon^{\mathrm{DCG}} = n - 1 \iff 2\varepsilon< \Delta`$. Likewise, parts (1)–(2) match with exact first breakpoint $`G`$ whenever $`n \in \{2, 3\}`$ or $`\max(d_1 - d_2,\, d_{n-1} - d_n) \ge \Delta/2`$.*

4.  **(Size-weighted DCG.)* For any everywhere-nonzero size weight $`u`$, $`n\varepsilon< (d_1 - d_2)|u(1)| \implies D_\varepsilon= n - 1`$.*

</div>

<div class="proof">

*Proof sketch.* For (1), using the odd zero-sum-sphere vector $`b = n^2(p^+ - p^-)`$ from Theorem [5.2](PAPER.pdf#page=13)(2), $`\varepsilon< \Delta/2`$ uses complementary product laws with inclusion probabilities $`(1 \pm \operatorname{clip}_{[-1,1]}(b_i))/2`$, while $`\varepsilon< d_k - d_{k+1}`$ uses the unnormalized sweep vectors $`f^\pm`$ from Theorem [5.2](PAPER.pdf#page=13)(2) as product-law inclusion probabilities. For (2), fix one item at seat $`j`$ and report $`n-2`$ marginal contrasts for the remaining items. Part (4) applies Proposition [2.6](PAPER.pdf#page=6)(1) on the singleton face. ◻

</div>

# Related Work

#### Surrogate calibration and convex calibration dimension.

Consistency of convex surrogates was formalized by Bartlett, Jordan, and McAuliffe \[2\], Tewari and Bartlett \[29\], and Steinwart \[27\]. Ramaswamy and Agarwal \[23\] introduced convex calibration dimension for finite loss matrices, giving the affine-dimension upper bound, support/tie lower bounds, and NDCG/MAP analyses. Finocchiaro, Frongillo, and Waggoner \[12\] linked polyhedral surrogates to discrete embeddings; Finocchiaro et al. \[9\] studied embedding dimension and conjectured equality with convex calibration dimension; and Finocchiaro et al. \[10\] unified prediction-dimension lower bounds via subgradient flats. Khurana et al. \[16\] separated indirect elicitation from calibration in $`d \ge 2`$ even for strongly convex differentiable losses, motivating our explicit separation between attainment and strict-gap calibration.

#### Approximate and inconsistent surrogates.

Osokin, Bach, and Lacoste-Julien \[21\] quantified calibration functions for structured prediction, and Struminsky, Lacoste-Julien, and Osokin \[28\] introduced level-$`\eta`$ consistency for inconsistent surrogates, analyzing MAP via the $`1/\max(\pi_i,\pi_j)`$ kernel. Our framework minimizes dimension over all convex losses and decoders under a pointwise-in-law strict gap, without inferring uniform convergence rates. Nueve et al. \[20\] trade off mode dimension and consistency on restricted low-noise subsets or parallel instances; our mode staircase retains the full simplex under uniform additive regret. Finocchiaro, Ganson, and Khurana \[13\] study smoothed elicitation complexity for approximate $`\Gamma`$-calibration (distributional conditional agreement, whose semantic foundations are surveyed by Derr, Finocchiaro, and Williamson \[6\]), a different calibration notion from worst-case additive Bayes regret. Closest to our ranking results is Zhang \[30\], who proved exact multi-label Jaccard requires exponential dimension ($`2^{s-1}`$ to $`2^s-1`$) while signed MinHash achieves $`O((s+\log(1/\rho))/\alpha^2)`$ at additive floor $`\alpha`$; our MRR lower bound proves that inverse-polynomial regret separates MRR from Jaccard across all convex surrogates.

#### Ranking, top-$`k`$, and abstention.

Inconsistency of sorting-based surrogates for ranking was shown by Duchi, Mackey, and Jordan \[8\] and Calauzènes, Usunier, and Gallinari \[4\]; Ramaswamy, Agarwal, and Tewari \[22\] gave low-rank least-squares surrogates for subset ranking. Most directly related to our ranking setting is the accepted ICLR 2027 paper *Ranking is Not Scoring: From A Permutation Space Perspective* \[1\] (submitted August 19, 2026), which establishes the exact binary convex calibration dimensions over $`\{0,1\}^n`$ for normalized AUC and binary NDCG ($`n-1`$), AP ($`n(n+1)/2-2`$), and RR/homogeneous cascades ($`2^n-n-1`$) (Theorem 6 and Table 1), and constructs polynomial-dimensional convex reports for depth-$`K`$ truncated RR with full-RR regret bounded by truncated regret plus a sharp constant $`C_K \sim 1/(eK)`$ (Theorems 12–13). At tolerance $`\varepsilon= 0.1`$, their depth-$`4`$ construction achieves added regret $`\approx 0.08514`$ and dimension $`O(n^4)`$, improving over our elementary $`1/(k+1)`$ prefix-truncation bound $`O(n^9)`$ in Theorem [3.1](PAPER.pdf#page=8)(1). By contrast, \[1\] does not give a general geometric characterization of $`D_\varepsilon`$, a factor-two inradius criterion, any lower bound on $`D_\varepsilon^{\mathrm{MRR}}`$ (in particular leaving open whether fixed-depth truncation is close to optimal or whether vanishing $`\varepsilon_n \to 0`$ forces superpolynomial growth), subexponential $`\varepsilon= 1/n`$ upper bounds, or fixed-$`\varepsilon`$ linear collapse for MAP; those results, together with our Lean 4 (`--trust=0`) verification of every finite inequality, are our contributions here. Finocchiaro et al. \[11\] analyzed consistent polyhedral surrogates for top-$`k`$ variants. For classification with rejection, Ramaswamy, Tewari, and Agarwal \[24\] gave a $`\lceil \log_2 n \rceil`$-dimensional surrogate at half cost ($`c = 1/2`$), and Cao, Bao, and An \[5\] proved exact dimension $`2`$ for $`c \in (0, 1/2)`$ ($`n \ge 3`$), gave a $`4`$-dimensional surrogate at $`c = 1/2`$, and refuted the embedding-dimension conjecture of \[9\] for $`n > 16`$.

#### Approximation theory, $`\gamma_2`$-factorization, and $`L^1`$ rigidity.

Small-error approximate degree and weight of Boolean OR are classical \[3, 14\], and JL projection of $`\gamma_2`$-bounded factorizations goes back to Lee and Shraibman \[17\]. Our MRR upper bound adds length-dependent precision allocation with a common cost budget and post-summation projection, removing a $`\sqrt{\log n}`$ factor in the exponent at $`\varepsilon= 1/n`$. Diakonikolas, Kane, and Ren \[7\] study agnostic PAC and SQ learning of disjunctions (a different model). Malykhin \[18, 19\] proves $`L_p`$-width lower bounds ($`1 \le p < 2`$) for orthonormal systems; \[19, Thm. 1.1\] would yield $`\Omega(\sqrt{M})`$ after our Hahn–Banach reduction, whereas our self-contained diagonal-rescaling and eighth-moment proof gives $`\Omega(M^{3/4}/7^k)`$ at explicit mean error $`1/16`$. Our MAP operator-norm bound adapts block-permutation cut-norm arguments \[15\] to undirected pair weights with reciprocal later-seat coefficients.

# Machine Verification and Formalization Scope

Every finite inequality and exact dimension identity in Sections 2–5 is formally verified in Lean 4.33.0 (toolchain `leanprover/lean4:v4.33.0`) under `--trust=0`. From the project root, together with the sibling `ConvexReports` and `TargetReports` libraries and shared Mathlib 4.33.0 lock (or a standalone export from `./export NEW_DIR`), full verification runs in one command:

    lake build && lake env lean --trust=0 Audit.lean

The file `Audit.lean` checks the full transitive import closure of all three libraries with zero `sorry`, zero `admit`, zero `native_decide`, and only the three standard axioms (`Quot.sound`, `Classical.choice`, and `propext`). The `Approx` library comprises 105 modules; Table [3](PAPER.pdf#page=16) maps each numbered theorem to its exact Lean declarations. Asymptotic expressions in Tables [1](PAPER.pdf#page=3)–[2](PAPER.pdf#page=4) and Corollary [3.2](PAPER.pdf#page=8) are explicit parameter substitutions into these verified finite bounds and are not themselves mechanized in Lean.

<div id="tab:lean">

| Result | Lean File(s) | Lean Declaration(s) |
|:---|:---|:---|
| Thm. [2.3](PAPER.pdf#page=5) | `Approx/Law.lean`, `Approx/Features.lean` | `law`, `threshold`, `antitone`, `zero_iff` |
| Thm. [2.4](PAPER.pdf#page=6) | `Approx/Inball.lean`, `Approx/Projection.lean` | `Inball.full`, `Inball.smaller`, `Inball.sandwich` |
| Cor. [2.5](PAPER.pdf#page=6) | `Approx/Cut.lean`, `Approx/Features.lean`, `Approx/Sketch.lean` | `cut_ratio`, `proxy`, `sketch` |
| Prop. [2.6](PAPER.pdf#page=6) | `Approx/Width.lean`, `Approx/Section.lean`, `TargetReports/Separation.lean`, `Approx/Topology.lean` | `width_at`, `section_width`, `Targets.Sphere.simplex`, `constrained` |
| Thm. [3.1](PAPER.pdf#page=8) | `Approx/MRR.lean`, `Approx/Rates.lean`, `Approx/PrefixSketch.lean`, `Approx/Lower.lean`, `Approx/Rigidity.lean` | `truncated`, `upper_rate`, `prefix_sketch`, `lower`, `lower_rate`, `rigidity` |
| Thm. [3.3](PAPER.pdf#page=10) | `Approx/ChainPeak.lean`, `Approx/ChainCut.lean` | `Path.persists`, `Path.drops` |
| Thm. [4.1](PAPER.pdf#page=11) | `Approx/APUpper.lean`, `Approx/APLow.lean` | `map_sketch`, `map_growth`, `map_linear` |
| Thm. [4.2](PAPER.pdf#page=11) | `Approx/MAP.lean`, `Approx/APRadius.lean`, `Approx/MAPDrop.lean` | `map_persists`, `map_radius`, `map_drops` |
| Thm. [5.1](PAPER.pdf#page=12) | `Approx/Reject.lean`, `Approx/Small.lean` | `mode_full`, `first_drop`, `mode_curve` |
| Thm. [5.2](PAPER.pdf#page=13) | `Approx/Tilt.lean`, `Approx/Slate.lean`, `Approx/SlateUpper.lean` | `Tilt.trivial_size`, `Tilt.first`, `Slate.lower`, `Slate.upper` |
| Thm. [5.3](PAPER.pdf#page=13) | `Approx/Shift.lean`, `Approx/Pin.lean` | `free_reject`, `universal_reject`, `reject_open`, `reject_endpoint`, `Pin.lower` |
| Thm. [5.4](PAPER.pdf#page=14) | `Approx/Discount.lean`, `Approx/Seated.lean`, `Approx/DCG.lean` | `Position.full`, `Position.step_lower`, `Position.smaller`, `Position.first`, `dcg_persists` |

Correspondence between numbered results and verified Lean 4.33.0 declarations.

</div>

# Open Problems

1.  **MRR inverse-polynomial exponent.** Close the gap between $`2^{\Omega(\log^2 n)}`$ and $`2^{O(\sqrt{n})}`$ for $`D_{1/n}^{\mathrm{MRR}}`$.

2.  **Uncapped abstention endpoints.** Determine the exact value of $`D_\varepsilon^{\mathrm{rej}(\tau)}`$ inside the bracket $`[2m,\, \min(C(\tau,\varepsilon),\, 2m+2)]`$ when $`m \ge 1`$ is an integer, $`\tau \ge 0`$, $`\varepsilon> 0`$, $`(m+1)(\tau+\varepsilon) = 1`$, and $`C(\tau,\varepsilon) > 2m`$.

3.  **General raw DCG and ideal-normalized NDCG.** Close the remaining gap in Theorem [5.4](PAPER.pdf#page=14) (when neither a midpoint seat nor an outer jump $`\ge \Delta/2`$ exists) and determine the approximate dimension thresholds of ideal-normalized NDCG.

4.  **Efficient decoding.** Determine the minimum dimension achievable when $`\psi : S \to A`$ is restricted to polynomial-time decoders.

## References

28

**[1]** Anonymous Authors. Ranking is Not Scoring: From A Permutation Space Perspective. In *ICLR*, 2027 (OpenReview id: `2J9If8LIY9`, submitted August 19, 2026; accepted December 16, 2026). **[2]** P. L. Bartlett, M. I. Jordan, and J. D. McAuliffe. Convexity, classification, and risk bounds. *J. Amer. Statist. Assoc.*, 101(473):138–156, 2006. **[3]** M. Bun and J. Thaler. Approximate degree in classical and quantum computing. *Found. Trends Theor. Comput. Sci.*, 15(3–4):229–423, 2022. **[4]** C. Calauzènes, N. Usunier, and P. Gallinari. On the (non-)existence of convex, calibrated surrogate losses for ranking. In *NeurIPS*, 2012. **[5]** Y. Cao, H. Bao, and B. An. Toward minimal-dimensional convex calibrated surrogate losses for classification with rejection. In *NeurIPS*, 2026. **[6]** R. Derr, J. Finocchiaro, and R. C. Williamson. Three types of calibration using properties and their semantic and formal relationships. *J. Mach. Learn. Res.*, 27(110):1–52, 2026. **[7]** I. Diakonikolas, D. M. Kane, and L. Ren. Faster algorithms for agnostically learning disjunctions and their implications. In *COLT*, PMLR 291:1531–1558, 2025. **[8]** J. C. Duchi, L. W. Mackey, and M. I. Jordan. On the consistency of ranking algorithms. In *ICML*, pp. 327–334, 2010; full version: The asymptotics of ranking algorithms, *Ann. Statist.*, 41(5):2292–2323, 2013. **[9]** J. Finocchiaro, R. Frongillo, and B. Waggoner. Embedding dimension of polyhedral losses. In *COLT*, PMLR 125:1558–1585, 2020. **[10]** J. Finocchiaro, R. Frongillo, and B. Waggoner. Unifying lower bounds on prediction dimension of consistent convex surrogates. In *NeurIPS*, 2021 (arXiv:2102.08218). **[11]** J. Finocchiaro, R. Frongillo, E. Goodwill, and A. Thilagar. Consistent polyhedral surrogates for top-$`k`$ classification and variants. In *ICML*, PMLR 162:21329–21359, 2022. **[12]** J. Finocchiaro, R. Frongillo, and B. Waggoner. An embedding framework for the design and analysis of consistent polyhedral surrogates. In *NeurIPS*, 2019; full version in *J. Mach. Learn. Res.*, 25(63):1–60, 2024. **[13]** J. Finocchiaro, V. Ganson, and D. Khurana. Smoothed elicitation complexity for approximate $`\Gamma`$-calibration of discrete classification tasks. In *NeurIPS*, 2026 (arXiv:2605.23017). **[14]** X. Huang and E. Viola. Approximate degree, weight, and indistinguishability. *ACM Trans. Comput. Theory*, 14(1):3:1–3:26, 2022. **[15]** S. Khot and A. Naor. Grothendieck-type inequalities in combinatorial optimization. *Comm. Pure Appl. Math.*, 65(7):992–1035, 2012 (arXiv:1108.2464). **[16]** D. Khurana, A. Thilagar, D. Kimpara, and R. Frongillo. Consistency conditions for differentiable surrogate losses. In *NeurIPS*, 2025. **[17]** T. Lee and A. Shraibman. An approximation algorithm for approximation rank. In *IEEE CCC*, pp. 351–357, 2009; revised *arXiv:0809.2093v2*, 2021. **[18]** Y. Malykhin. Widths and rigidity. *Sb. Math.*, 215(4):543–571, 2024. **[19]** Y. Malykhin. Low-dimensional approximation of uniformly bounded orthonormal systems. *arXiv:2609.37790*, 2026. **[20]** E. Nueve, B. Waggoner, D. Kimpara, and J. Finocchiaro. Trading off consistency and dimensionality of convex surrogates for multiclass classification. In *NeurIPS*, 2024; revised as “Trading off consistency and dimensionality of convex surrogates for the mode,” *arXiv:2402.10818v3*, 2026. **[21]** A. Osokin, F. Bach, and S. Lacoste-Julien. On structured prediction theory with calibrated convex surrogate losses. In *NeurIPS*, 2017. **[22]** H. G. Ramaswamy, S. Agarwal, and A. Tewari. Convex calibrated surrogates for low-rank loss matrices with applications to subset ranking losses. In *NeurIPS*, 2013. **[23]** H. G. Ramaswamy and S. Agarwal. Convex calibration dimension for multiclass loss matrices. *J. Mach. Learn. Res.*, 17(14):1–45, 2016. **[24]** H. G. Ramaswamy, A. Tewari, and S. Agarwal. Consistent algorithms for multiclass classification with an abstain option. *Electron. J. Statist.*, 12(1):530–554, 2018. **[25]** Seinari Research. Exact prediction dimension of convex surrogates. Companion technical report and Lean 4 library (`convex-surrogate-complexity`), 2026a. **[26]** Seinari Research. Convex calibration thresholds in neural prediction heads: Margin bounds, basis-induced class erasure, and empirical transfer. Companion technical report and Lean 4 library (`convex-surrogate-empirical`), 2026b. **[27]** I. Steinwart. How to compare different loss functions and their risks. *Constr. Approx.*, 26(2):225–287, 2007. **[28]** K. Struminsky, S. Lacoste-Julien, and A. Osokin. Quantifying learning guarantees for convex but inconsistent surrogates. In *NeurIPS*, 2018. **[29]** A. Tewari and P. L. Bartlett. On the consistency of multiclass classification methods. *J. Mach. Learn. Res.*, 8(36):1007–1025, 2007. **[30]** M. Zhang. Exponential convex calibration dimension for the multi-label Jaccard measure. *arXiv:2608.13549*, 2026.
