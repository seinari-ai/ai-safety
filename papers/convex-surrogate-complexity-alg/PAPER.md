# Computational Complexity, Exact Resource Bounds, and Certified Synthesis for Convex Surrogate Calibration

Seinari Research · December 2026 · [PDF](PAPER.pdf) · [Source](PAPER.tex) · [Prior Art](LITERATURE.md)

# Abstract

Given a finite decision problem and a family of probability distributions, how hard is it to decide whether a $`d`$-dimensional convex calibrated surrogate exists, how many affine pieces and coefficient bits must a minimal-dimensional polyhedral surrogate spend, and how can exact calibrated surrogates be synthesized and independently verified? We answer all three questions across five natural input representations, proving sharp computational thresholds, tight resource bounds, and exact verification algorithms backed by a Lean 4.33.0 (`--trust=0`) formalization (17 modules, 353 declarations, 222 theorems, standard axioms only) and an exact C++20/GMP certificate engine.

First, for binary center-versus-hull promises (require action $`0`$ at a positive rational law $`p`$ and action $`1`$ on a finite union of closed rational hulls), deciding whether $`d`$ coordinates suffice is $`\exists\mathbb{R}`$-complete for every fixed $`d\ge 2`$ and $`\mathrm{NP}`$-complete for $`d=1`$. The fixed-$`d`$ reduction holds with a uniform center, positive $`\{1,2,3\}`$-weighted laws, hulls of at most $`d+1`$ vertices, and an exact $`\{d,d+1\}`$ dimension gap, whereas capping hull size at $`d`$ collapses every compatible instance to dimension at most $`d`$. On the resulting sign family at its minimum positive dimension $`r`$, the exact minimum number of affine pieces across all $`n`$ outcome sections is $`n+r+1`$ (at most two per outcome), matching a universal lower bound for every nonconstant task, while worst-case rational coefficient bit height is $`2^{\Theta(n)}`$ for every fixed $`r\ge 2`$ regardless of piece budget.

Second, a marker-cancellation transfer lifts this hardness to *ordinary multiclass zero-one loss* (mode): for every fixed $`d\ge 2`$, distinguishing report dimension $`d`$ from $`d+1`$ is $`\exists\mathbb{R}`$-hard (and $`\mathrm{NP}`$-hard at $`d=1`$) on an explicit union of rational simplices with at most $`d+1`$ vertices each, witnessed either by globally nonnegative strictly convex quadratics or by nonnegative polyhedral losses with $`O_d((m+1)^{d+1})`$ forms per section. On the *entire* probability simplex, deciding $`d`$ versus $`d+1`$ is $`\exists\mathbb{R}`$-complete for $`d\ge 2`$ (and $`\mathrm{NP}`$-complete for $`d=1`$) when two actions have explicit relatively open acceptance regions, and $`\mathrm{NP}`$-hard at *every* fixed $`d\ge 1`$ when each action has one closed full-dimensional rational H-polytope acceptance region, proved via a mod-two Brouwer degree triangle identity and convex-fiber acyclicity without assuming minimizer attainment.

Third, in the scalar regime ($`d=1`$), finite lists of laws have dimension in $`\{0,1,\infty\}`$ decidable in polynomial time, whereas deciding $`d\le 1`$ versus $`d=2`$ is $`\mathrm{NP}`$-complete both for a single $`\{0,1/2,1\}`$-valued matrix promised on binary faces and for full-simplex H-polytope acceptance regions. For an unrestricted full-simplex matrix with $`m\ge 2`$ essential rows forming a scalar path, we prove a compression lemma showing that *every* calibrated scalar polyhedral surrogate—including ones that alter the Bayes risk rather than embedding the input matrix—contains positive multiples of the successive essential row differences among its common slopes. This characterizes the exact attainable per-outcome piece-budget vectors: minimizing total pieces is polynomial (worst-case $`(n-1)m+2`$), deciding whether every outcome can use at most $`m-1`$ pieces is $`\mathrm{NP}`$-complete, four outcomes force $`\Theta(mB)`$ coefficient bits for $`B`$-bit rational entries, and a succinct $`k`$-bit task exhibits an exponential $`k`$-versus-$`2^k`$ dimension–piece tradeoff.

Finally, we implement an exact C++20/GMP synthesizer, independent certificate verifier, and loss evaluator covering arbitrary finite tables and structured full-simplex matrices (constants, scalar paths without general LP, diagonal discounts, low-cost rejection, and rank-certified quadratic surrogates), passing $`17{,}678`$ exact checks with zero failures across multiclass classification, abstention, ranking (DCG, MAP), forced-precision chains, and two $`10{,}000`$-law CIFAR-10H empirical vote tables. Deciding convex calibration dimension for an unrestricted full-simplex *loss matrix* at fixed thresholds $`d\ge 2`$ remains explicitly open.

# Introduction

In surrogate risk minimization, a statistical model outputs a report $`u\in\mathbb{R}^d`$ scored by an outcome-wise convex loss $`L_y:\mathbb{R}^d\to\mathbb{R}`$, and a decoder (link) $`f:\mathbb{R}^d\to A`$ maps reports to actions. A surrogate is *calibrated* for a family of distributions $`P`$ and allowed action masks $`\Gamma`$ if every sufficiently nearly optimal report at each $`p\in P`$ decodes to an allowed action in $`\Gamma(p)`$—with no assumption that infima are attained, that losses are differentiable, or that reports are bounded. The minimum report dimension $`c(P,\Gamma)`$ for which such a convex calibrated surrogate exists is the convex calibration dimension (Ramaswamy and Agarwal, 2016).

Recent work has mapped the *exact values* of $`c(P,\Gamma)`$ for concrete families such as multiclass classification, abstention, ranking, structured prediction, and tail risk (Ramaswamy and Agarwal, 2016; Finocchiaro, Frongillo, and Waggoner, 2020, 2024; Cao, Bao, and An, 2026; Seinari Research, 2026). Yet three fundamental algorithmic and resource questions have remained largely open:

1.  **Decision complexity.** Given a finite description of $`(P,\Gamma)`$ and a target dimension $`d`$, what is the computational complexity of deciding $`c(P,\Gamma)\le d`$? How does that complexity depend on whether $`P`$ is a finite list of laws, a union of rational polytopes, or the entire probability simplex $`\Delta_Y`$?

2.  **Optimal polyhedral complexity and bit precision.** Once a calibrated surrogate exists in minimum dimension $`d`$, how many affine pieces (total and per-outcome peak) and how many rational coefficient bits are *unavoidable* across all calibrated polyhedral surrogates—not merely those that embed the original discrete loss values?

3.  **Exact synthesis and certification.** Can we construct, serialize, and independently verify exact rational calibrated surrogates together with explicit pointwise wrong-link excess risk gaps?

## Overview of Results

Table 1 summarizes the main complexity, resource, and verification results proved in this paper.

<div id="tab:summary">

| **Input model** | **Decision $`c\le d`$** | **Resource / precision bound** | **Verification boundary** |
|:---|:---|:---|:---|
| Finite list of laws | $`c\in\{0,1,\infty\}`$; in $`\mathrm{P}`$ ($`\mathrm{AC}^0`$ for canonical padded input) | $`\le m`$ pieces/outcome; $`O(B+\log|Y|+\log m)`$ bits | Written proof; C++20/GMP `packed` solver & verifier |
| Positive center vs. closed rational hulls | $`\mathrm{NP}`$-complete ($`d=1`$); $`\exists\mathbb{R}`$-complete (fixed $`d\ge 2`$); gap $`\{d,d+1\}`$ at $`\le d+1`$ vertices | Sign family at min $`r>0`$: exact $`n+r+1`$ total pieces (peak $`2`$); $`2^{\Theta(n)}`$ bits (fixed $`r\ge 2`$) | Lean 4 (`Center`, `Sign`, `Trim`, `Pieces`, `Hinge`) + written complexity/bit bounds |
| Multiclass 0–1 loss on rational simplices ($`\le d+1`$ vertices) | $`\mathrm{NP}`$-hard ($`d=1`$); $`\exists\mathbb{R}`$-hard (fixed $`d\ge 2`$); gap $`\{d,d+1\}`$ | $`2^{\Theta(n+m)}`$ bits on transferred sign family (polyhedral & strictly convex quadratic); $`O_d((m+1)^{d+1})`$ forms | Lean 4 (`Transfer`) + written mode/facet/LP proofs |
| Full simplex: relatively open binary regions | $`\mathrm{NP}`$-complete ($`d=1`$); $`\exists\mathbb{R}`$-complete (fixed $`d\ge 2`$) | Same as center-vs-hulls via exact reduction | Lean 4 (`Transfer.full`) + written description bounds |
| Full simplex: closed H-polytope per action | $`\mathrm{NP}`$-complete ($`d=1`$, gap $`\{1,2\}`$); $`\mathrm{NP}`$-hard (every fixed $`d\ge 1`$, gap $`\{d,d+1\}`$) | Polynomial rational certificate at $`d=1`$ | Lean 4 (`Simplex`, `Full`, `Transfer.crossing`) + written Brouwer-degree lift |
| Single $`\{0,\frac{1}{2},1\}`$ matrix on closed binary faces | $`\mathrm{NP}`$-complete ($`d=1`$ vs. $`d=2`$) | $`\le m`$ pieces/outcome, poly bits in $`d=1`$; $`2(2n-3)`$ regions in $`d=2`$ | Lean 4 (`Segment`, `Faces`, `Order`, `Detour`, `Dimension`) |
| Unrestricted full-simplex loss matrix | $`d\le 1`$ in $`\mathrm{P}`$ (FFW20); $`d\ge 2`$ **open** | Exact budget $`C_y(q)`$: total in $`\mathrm{P}`$ ($`\le (n-1)m+2`$), peak $`m-1`$ $`\mathrm{NP}`$-complete; $`\Theta(mB)`$ bits at $`n=4`$ | Lean 4 (`Cuts`, `Breaks`, `Peak`, `Precision`) + written compression lemma + C++ `path` |
| Succinct $`k`$-bit task ($`2k+1`$ outcomes, $`2^k`$ laws) | $`c=1`$ vs. $`d=k`$ | $`k`$-D uses $`2`$ pieces/bit; $`1`$-D forces $`\ge 2^k+2k+1`$ total, peak $`\ge 1+\lceil 2^k/(2k+1)\rceil`$, $`\Omega(k)`$ bits | Lean 4 (`Breaks.bits`, `Cuts`) + written construction |

Summary of complexity classifications, exact polyhedral resource and precision bounds, and verification boundaries across input representations.

</div>

## Series Coordination and Proof Boundary

This manuscript is a companion to *Exact Prediction Dimension of Convex Surrogates* (Seinari Research, 2026), which establishes the base definitions of calibrated convex dimension and the off-promise flat theorem (`ConvexReports.Flats`) reused directly by our Lean 4 library `ScalarDesign`. We state the exact boundary of machine verification upfront:

- **Machine-checked in Lean 4.33.0** (compiled with flags `--trust=0` and `-DwarningAsError=true`): 17 modules in `ScalarDesign` (353 declarations, 222 theorems) plus 11 read-only dependency modules from `ConvexReports`, audited via `Seinari.auditProject` to depend only on the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, `admit`, custom axioms, or unsafe shortcuts.

- **Written mathematical proofs:** complexity-class bookkeeping, rational LP basic-solution bit-height bounds, the full-simplex scalar compression lemma, mode facet/annulus geometry and LP vertex counts, and the topological Brouwer-degree / Borsuk odd-degree derivation of the crossing parity relations. Source hardness and realization-space theorems (Opatrný, 1979; Guttmann and Maucher, 2006; Lovász, 1973; Kang and Müller, 2012; Schaefer, Cardinal, and Miltzow, 2024; Finocchiaro, Frongillo, and Waggoner, 2020; Ramaswamy and Agarwal, 2016; Cao, Bao, and An, 2026) are cited primary inputs.

- **Exact C++20/GMP executable specification:** the synthesizer (`synth.hpp`), independent verifier and evaluator (`cert.hpp`), CLI (`synth.cpp`), and benchmark suite (`bench.cpp`) are verified by mathematical proof and $`17{,}678`$ exact rational replay checks; C++ compilation and parsing lie outside the Lean kernel boundary.

We also highlight a key open problem that our results sharpen rather than resolve: deciding whether $`c(L)\le d`$ for an arbitrary unrestricted *full-simplex loss matrix* $`L`$ at fixed thresholds $`d\ge 2`$. Matrix-trigger regions obey coupled cross-row linear constraints not present in our full-simplex open binary or per-action H-polytope reductions.

# Preliminaries and Input Representations

Fix a finite outcome set $`Y`$ with $`|Y|=n`$ and a finite action set $`A`$. Let $`\Delta_Y = \{p\in\R_{\ge 0}^Y : \sum_{y\in Y} p_y = 1\}`$ denote the probability simplex over $`Y`$, with standard basis vectors $`e_y`$.

<div id="def:calibration" class="definition">

**Definition 1** (Calibration and convex calibration dimension). A *decision task* $`(P,\Gamma)`$ specifies a family of prescribed laws $`P\subseteq\Delta_Y`$ (equivalently, an indexed collection of nonempty law sets $`P_i\subseteq\Delta_Y`$ with constant nonempty allowed-action masks $`M_i\subseteq A`$, or a set-valued correspondence $`\Gamma:P\rightrightarrows A`$ with $`\Gamma(p)\ne\varnothing`$). A *convex surrogate* in report dimension $`d\in\mathbb{N}`$ consists of finite, outcome-wise convex functions $`L_y:\mathbb{R}^d\to\mathbb{R}`$ ($`y\in Y`$) and a link (decoder) $`f:\mathbb{R}^d\to A`$. For $`p\in\R_{\ge 0}^Y`$, the conditional risk is $`R_p(u)=\sum_{y\in Y} p_y L_y(u)`$. The pair $`(L,f)`$ is *calibrated* for $`(P,\Gamma)`$ if for every $`p\in P`$, the risk $`R_p`$ is bounded below on $`\mathbb{R}^d`$ and there exists a threshold $`b_p > \inf_{u\in\mathbb{R}^d} R_p(u)`$ such that
``` math
\label{eq:gap}
R_p(u) < b_p \implies f(u) \in \Gamma(p).
```
The *convex calibration dimension* $`c(P,\Gamma)`$ is the least $`d\in\mathbb{N}`$ admitting a calibrated convex surrogate $`(L,f)`$ on $`\mathbb{R}^d`$, or $`\infty`$ if none exists. Dimension $`d=0`$ corresponds to a singleton report space ($`\mathbb{R}^0=\{0\}`$), i.e., a constant action universally allowed on $`P`$.

</div>

When a discrete loss matrix $`\ell\in\mathbb{R}^{A\times Y}`$ is supplied as input, the induced correspondence $`\Gamma_\ell(p) = \arg\min_{a\in A} \sum_{y\in Y} p_y \ell_a(y)`$ assigns to each $`p`$ the set of *all* Bayes-optimal rows. Definition 1 imposes no differentiability, attainment of $`\inf R_p`$, boundedness of reports, or measurability/continuity of the link $`f`$ (nor continuity of $`b_p`$ in $`p`$). Every upper construction in this paper attains its infima and uses explicit Borel links.

<div id="def:polyhedral" class="definition">

**Definition 2** (Polyhedral pieces and rational height). A convex section $`L_y:\mathbb{R}^d\to\mathbb{R}`$ is *polyhedral* if it is the pointwise maximum of finitely many affine functions $`u\mapsto \alpha + \beta\cdot u`$. The *piece count* of $`L_y`$ is the minimum number of distinct affine forms required to represent $`L_y`$ on full-dimensional open regions (in dimension $`d=1`$, equivalently the number of distinct slopes on maximal affine intervals with nonempty interior). Note that pieces are counted in the loss $`L`$, not the link $`f`$. The *rational height* (in bits) of a reduced rational number $`a/b\in\mathbb{Q}`$ ($`b>0`$, $`\gcd(|a|,b)=1`$) is $`\max(\lceil\log_2(|a|+1)\rceil, \lceil\log_2(b+1)\rceil)`$ (up to an additive constant, the binary length of $`\max(|a|,b)`$); the height of a vector, matrix, or polyhedral surrogate is the maximum height over its rational coefficients.

</div>

We study five distinct finite representations of $`(P,\Gamma)`$:

1.  *Finite list of laws:* explicit rational laws $`p_1,\dots,p_m\in\Delta_Y`$ with masks $`M_i\subseteq A`$.

2.  *Positive center versus closed hulls:* a strictly positive rational law $`p\in\Delta_Y`$ (allowed action $`0`$) and a finite list of closed hulls $`P_j = \operatorname{conv}\{v_{ji} : i\in I_j\}`$ of rational probability vectors (allowed action $`1`$).

3.  *List of relatively open or closed polytopes (and binary faces):* records $`(P_i, M_i)`$ with $`P_i = \operatorname{relint}\operatorname{conv} V_i`$ or $`P_i = \operatorname{conv} V_i`$, including a single loss matrix restricted to listed closed edges $`[e_x, e_z]`$ or rational simplices.

4.  *Full-simplex acceptance regions:* for each action $`a\in A`$, either a closed rational H-polytope $`C_a\subseteq\Delta_Y`$ given by weak linear inequalities, or a Boolean description of relatively open regions by strict linear inequalities.

5.  *Unrestricted full-simplex loss matrix:* a rational matrix $`\ell\in\mathbb{Q}^{A\times Y}`$ tested on all $`p\in\Delta_Y`$.

The distinction between a finite list of laws and a finite *description* of a continuum is decisive: testing only the vertices of a polytopal promise collapses $`c`$ to at most $`1`$ whenever masks at coinciding vertices intersect, missing every higher-dimensional and $`\mathrm{NP}`$/$`\exists\mathbb{R}`$ obstruction proved below.

# Binary Decisions, Oriented Hyperplane Realization, and Sharp Resource Costs

We begin with the cleanest continuum promise: a single positive center $`p\in\Delta_Y`$ requiring action $`0`$, and a compact union $`S = \bigcup_{j=1}^m P_j \subseteq \Delta_Y`$ of closed convex hulls $`P_j = \operatorname{conv}\{v_{ji}: i\in I_j\}`$ requiring action $`1`$. All statements below are invariant under common positive rescaling of the laws (so unnormalized equal-mass vectors $`p, q`$ with $`\sum_y p_y = \sum_y q_y = M > 0`$ work identically). If $`p\in S`$, the task is incompatible and $`c=\infty`$.

## Exact Elimination of the Loss and Link

<div id="thm:center-elim" class="theorem">

**Theorem 3** (Linear avoidance characterization; Lean: `Center.iff_avoids`, `Center.bilinear`). *Let $`p\in\R_{>0}^Y`$ have positive entries and total mass $`m>0`$, and let $`S\subseteq\R_{\ge 0}^Y`$ be compact with every $`q\in S`$ having total mass $`m`$. For any $`d\in\mathbb{N}`$:*

1.  *$`c(\{p\}\cup S, \Gamma) \le d`$ if and only if there exists a linear map $`F:\mathbb{R}^Y\to\mathbb{R}^d`$ such that $`Fp \notin FS`$.*

2.  *When $`S = \bigcup_{j=1}^m \operatorname{conv}\{v_{ji} : i\in I_j\}`$, $`c\le d`$ if and only if there exist a linear map $`F:\mathbb{R}^Y\to\mathbb{R}^d`$ and vectors $`g_1,\dots,g_m\in\mathbb{R}^d`$ satisfying the strict bilinear inequalities
    ``` math
    \label{eq:bilinear}
      g_j \cdot F(v_{ji} - p) > 0 \qquad \text{for all } 1\le j\le m,\ i\in I_j.
    ```*

3.  *Requiring the surrogate to be globally nonnegative and polyhedral on $`\mathbb{R}^d`$ gives the exact same feasibility condition.*

</div>

<div class="proof">

*Proof.* *Necessity.* Suppose $`(L,f)`$ calibrates $`(\{p\}\cup S,\Gamma)`$ in $`\mathbb{R}^d`$. Because every section $`L_y`$ is finite and convex on $`\mathbb{R}^d`$ and $`R_p`$ is bounded below, the flat theorem of the companion paper (`ConvexReports.Flats`) yields affine minorants $`b_y + g_y\cdot u \le L_y(u)`$ such that $`\sum_{y\in Y} p_y g_y = 0`$ and $`\sum_{y\in Y} p_y b_y = \inf R_p`$. Along any minimizing sequence $`(u_k)`$ for $`R_p`$, the nonnegative slacks $`L_y(u_k) - (b_y + g_y\cdot u_k)`$ satisfy $`\sum_y p_y (L_y(u_k) - b_y - g_y\cdot u_k) = R_p(u_k) - \inf R_p \to 0`$. Since $`p_y > 0`$ for every $`y\in Y`$, every individual slack vanishes: $`L_y(u_k) - b_y - g_y\cdot u_k \to 0`$. Define $`F:\mathbb{R}^Y\to\mathbb{R}^d`$ by $`F(e_y) = g_y`$; then $`Fp = 0`$. If any $`q\in S`$ satisfies $`Fq = Fp = 0`$, then for every $`u\in\mathbb{R}^d`$, $`R_q(u) \ge \sum_y q_y(b_y + g_y\cdot u) = \sum_y q_y b_y`$, while $`R_q(u_k) - \sum_y q_y b_y = \sum_y q_y (L_y(u_k) - b_y - g_y\cdot u_k) \to 0`$. Thus $`(u_k)`$ simultaneously minimizes $`R_p`$ and $`R_q`$. For large $`k`$, $`R_p(u_k) < b_p`$ forces $`f(u_k)=0`$ while $`R_q(u_k) < b_q`$ forces $`f(u_k)=1`$, a contradiction. Hence $`Fp\notin FS`$. (The same proof works for attained indirect elicitation using a shared minimizer in place of a minimizing sequence.)

*Sufficiency (quadratic).* Given $`F`$ with $`Fp\notin FS`$, if $`S=\varnothing`$ a constant loss works. Otherwise compactness of $`FS`$ yields $`\delta = \inf_{q\in S}\|Fq-Fp\|_2 > 0`$. Set $`L_y(u) = \|u - Fe_y\|_2^2`$ (scaled by $`1/m`$ if unnormalized). Then $`R_q(u) - \inf R_q = m\|u - Fq/m\|_2^2`$ (for unit mass $`m=1`$, $`\|u-Fq\|_2^2`$). Decode $`f(u)=0`$ if $`\|u-Fp/m\|_2 < \delta/(2m)`$ and $`1`$ otherwise; every wrong report incurs excess risk at least $`\delta^2/(4m)`$.

*Bilinear equivalence.* For $`S=\bigcup_j \operatorname{conv}\{v_{ji}\}`$, $`Fp\notin FS`$ iff $`0\notin F(P_j-p) = \operatorname{conv}\{F(v_{ji}-p): i\in I_j\}`$ for every $`j`$. By finite-dimensional strict hyperplane separation of a point from a compact convex set, this holds iff there exists $`g_j\in\mathbb{R}^d`$ satisfying (2). Notice that separation is applied *after* projection by $`F`$, not before it.

*Nonnegative polyhedral sufficiency.* Given $`F`$ with $`Fp\notin FS`$ (normalizing $`m=1`$), let $`a_y = Fe_y - Fp`$, $`B = \max_{y,k}|a_{yk}|`$, and choose $`\eta>0`$ such that $`\min_{q\in S}\|F(q-p)\|_\infty > 2\eta`$. Define
``` math
L_y(u) = dB + \eta\|u\|_1 - a_y\cdot u + (B+1)\sum_{k=1}^d (|u_k|-1)_+.
```
Each $`L_y`$ is polyhedral, convex, and globally nonnegative: coordinatewise clipping $`u_k\mapsto\mathrm{clip}(u_k,-1,1)`$ reduces $`(B+1)(|u_k|-1)_+`$ faster than $`-a_{yk}u_k`$ can increase, and on $`[-1,1]^d`$ we have $`dB - a_y\cdot u \ge 0`$. At $`p`$, $`\sum_y p_y a_y = 0`$, so $`R_p(u)\ge dB + \eta\|u\|_1`$ with minimum $`dB`$ at $`0`$. At any $`q\in S`$, let $`M = \|F(q-p)\|_\infty > 2\eta`$; evaluating at the signed unit basis vector $`\pm e_{k^*}`$ achieving $`M`$ gives $`R_q(\pm e_{k^*}) = dB + \eta - M`$, whereas any $`u`$ with $`\|u\|_1\le 1/2`$ satisfies $`R_q(u) \ge dB - (M-\eta)\|u\|_1 \ge dB - (M-\eta)/2`$. Decoding $`0`$ on $`\{\|u\|_1\le 1/2\}`$ and $`1`$ outside gives a wrong-link gap of at least $`\min(\eta/2, (M-\eta)/2) > 0`$. ◻

</div>

<div class="remark">

*Remark 1* (Constant $`d`$ and constant $`n`$). Since $`F=\mathrm{id}`$ separates every compatible input ($`p\notin S`$), we may cap $`d\le n`$. In (2), the inequalities are strict quadratic and open, so a real solution exists iff a rational solution exists (though possibly of exponential bit height; Section 3.4). For fixed $`d`$ and fixed $`n`$, eliminating each independent vector $`g_j\in\mathbb{R}^d`$ in constant dimension and solving the resulting conjunction in $`F\in\mathbb{R}^{d\times n}`$ by real quantifier elimination decides (2) in polynomial time.

</div>

## Oriented Hyperplane Realizability and Sharp Hull Size

The source problem for our $`\exists\mathbb{R}`$-completeness theorems is *oriented hyperplane realizability in $`\mathbb{R}^d`$* (`CG13` in Schaefer, Cardinal, and Miltzow, 2024; Kang and Müller, 2012): given a sign matrix $`s\in\{-1,1\}^{J\times I}`$ containing both the all-$`-1`$ column and the all-$`+1`$ column, decide whether there exist points $`X_i\in\mathbb{R}^d`$ ($`i\in I`$), normals $`g_j\in\mathbb{R}^d`$, and anchor points $`A_j\in\mathbb{R}^d`$ ($`j\in J`$) such that
``` math
\label{eq:hyp}
s_{ji}\, g_j \cdot (X_i - A_j) > 0 \qquad \text{for all } j\in J,\ i\in I.
```
Any nonzero normal $`g_j`$ realizes every affine offset $`c_j\in\mathbb{R}`$ as $`g_j\cdot A_j`$, and the presence of both constant columns ensures every $`g_j\ne 0`$. This problem is $`\exists\mathbb{R}`$-complete for every fixed $`d\ge 2`$ (Schaefer, Cardinal, and Miltzow, 2024, CG13; Kang and Müller, 2012, Theorem 10 and Lemma 11).

<div id="thm:sign-er" class="theorem">

**Theorem 4** ($`\exists\mathbb{R}`$-completeness and sharp hull size; Lean: `Sign.reduction`, `Trim.small_reduction`). *Let $`s\in\{-1,1\}^{J\times I}`$ be a sign matrix with nonempty $`I,J`$. Set $`Y = I\sqcup J`$, unnormalized center $`p = 2\mathbf{1}\in\mathbb{R}^Y`$, and for each $`j\in J`$ form the closed hull $`P_j = \operatorname{conv}\{v_{ji} : i\in I\}`$ of positive equal-mass vectors
``` math
\label{eq:sign-gadget}
v_{ji} = 2\mathbf{1} + s_{ji}(e_i - e_j) \in \{1,2,3\}^Y.
```
Then:*

1.  *For every $`d\in\mathbb{N}`$, $`c(\{p\}\cup\bigcup_{j\in J} P_j, \Gamma) \le d`$ if and only if $`s`$ is realizable by oriented hyperplanes in $`\mathbb{R}^d`$ via (3).*

2.  *For every fixed $`d\ge 2`$, deciding $`c\le d`$ on center-versus-hull inputs is $`\exists\mathbb{R}`$-complete, even when $`p`$ is uniform, every unnormalized entry lies in $`\{1,2,3\}`$, every hull has at most $`d+1`$ vertices, and $`c\in\{d,d+1\}`$.*

3.  *Conversely, if every hull has at most $`d`$ vertices and $`p\notin \bigcup_j P_j`$, then $`c\le d`$ holds unconditionally.*

4.  *At $`d=1`$, deciding $`c\le 1`$ on center-versus-hull inputs is $`\mathrm{NP}`$-complete, even when every hull is a line segment ($`2`$ vertices) and $`c\in\{1,2\}`$.*

</div>

<div class="proof">

*Proof.* *(1) Exact reduction.* Every vector $`v_{ji}`$ has entries in $`\{1,2,3\}`$ and total mass $`2|Y|`$, matching $`p`$. For any linear $`F:\mathbb{R}^Y\to\mathbb{R}^d`$, setting $`X_i = Fe_i`$ and $`A_j = Fe_j`$ yields
``` math
F(v_{ji} - p) = s_{ji}(Fe_i - Fe_j) = s_{ji}(X_i - A_j).
```
Hence (2) is literally identical to (3), and conversely any choice of vectors $`(X_i)_{i\in I}`$ and $`(A_j)_{j\in J}`$ uniquely defines the columns of $`F`$ on $`Y=I\sqcup J`$. The private outcome $`e_j`$ supplies the affine bias of hyperplane $`j`$ without raising the report dimension. Since the displacements $`v_{ji}-p`$ have distinct private $`i`$-coordinates, each $`P_j`$ is a simplex avoiding $`p`$.

*(2) Membership, Carathéodory trimming, and $`\{d,d+1\}`$ dimension gap.* Membership in $`\exists\mathbb{R}`$ follows immediately from (2), which is a polynomial-size existential sentence of strict quadratic inequalities over $`\mathbb{R}`$ (with $`d`$ capped at $`|Y|`$).

To bound hull size at fixed $`d`$, replace each hull $`P_j`$ by the list of all sub-hulls $`\operatorname{conv}\{v_{ji}: i\in S\}`$ with $`|S|\le d+1`$ (at most $`\binom{|I|}{d+1}`$ sub-hulls, polynomial for fixed $`d`$). For every linear map $`F:\mathbb{R}^Y\to\mathbb{R}^d`$, Carathéodory’s theorem in $`\mathbb{R}^d`$ implies that $`F(\operatorname{conv}\{v_{ji}: i\in I\}) = \bigcup_{|S|\le d+1} F(\operatorname{conv}\{v_{ji}: i\in S\})`$ (`Trim.projected`). Thus $`Fp\notin FS`$ is completely preserved at dimension $`d`$ (and at every smaller dimension, by padding with zero coordinates).

To force $`c\ge d`$ even on yes instances (so that trimming yields $`c\in\{d,d+1\}`$), start with a nonempty sign matrix $`s`$ containing all-minus and all-plus columns $`i_-, i_+`$. Append $`d`$ new rows and $`2^d`$ new columns: on the $`d\times 2^d`$ new block place all $`2^d`$ sign vectors in $`\{-1,1\}^d`$; set all new rows to $`-1`$ on old columns, and all old rows to $`+1`$ on new columns. The old all-minus column and the new all-plus column provide the required constant columns. Any realization in dimension $`r<d`$ maps $`\mathbb{R}^r`$ via the $`d`$ new affine functionals into a proper affine subspace of $`\mathbb{R}^d`$, which cannot intersect all $`2^d`$ open orthants (a nonzero linear equation annihilating the affine image forbids at least one sign pattern). Conversely, given any $`d`$-dimensional realization $`(X_i, g_j, A_j)`$ of $`s`$, take $`x = X_{i_+} + t(X_{i_+} - X_{i_-})`$ for sufficiently large $`t>0`$. Because $`g_j\cdot(X_{i_+}-X_{i_-}) = g_j\cdot(X_{i_+}-A_j) - g_j\cdot(X_{i_-}-A_j) > 0`$ for every old row $`j`$, $`x`$ lies in the open all-plus cell of the old arrangement, and for large $`t`$ the first old normal $`g_{j_1}`$ satisfies $`g_{j_1}\cdot x > \max_{i\in I} g_{j_1}\cdot X_i`$. Choose $`d`$ linearly independent normals $`h_1,\dots,h_d`$ sufficiently close to $`g_{j_1}`$, each passing through anchor $`x`$. Then $`h_k\cdot(X_i - x) < 0`$ for all old $`i`$, while the $`d`$ independent hyperplanes through $`x`$ slice a small open ball around $`x`$ inside the old all-plus cell into all $`2^d`$ open orthants, supplying the $`2^d`$ new points.

*(3) Sharpness of the vertex cap.* Suppose every hull $`P_j`$ has at most $`k`$ vertices and $`p\notin\bigcup_j P_j`$. For each $`j`$, $`W_j = \operatorname{span}\{v_{ji}-p : i\in I_j\}`$ has dimension $`r_j \le k`$. Choose a basis of $`W_j`$; a linear map $`F:\mathbb{R}^Y\to\mathbb{R}^k`$ is injective on $`W_j`$ iff some $`r_j\times r_j`$ minor of $`F`$ restricted to that basis is nonzero, which is a nonzero polynomial in the entries of $`F`$. The product of these polynomials over all finitely many $`j`$ is nonzero, so there exists $`F:\mathbb{R}^Y\to\mathbb{R}^k`$ injective on every $`W_j`$. Since $`0\notin P_j-p \subseteq W_j`$, we have $`0\notin F(P_j-p)`$ for every $`j`$. Applying this with $`k=d`$ proves (3), and with $`k=d+1`$ proves the $`c\le d+1`$ upper bound for the trimmed reduction in (2).

*(4) Scalar case ($`d=1`$).* For membership in $`\mathrm{NP}`$, guess a sign $`\sigma_j\in\{-1,1\}`$ for each hull $`P_j`$ and solve the rational LP $`\sigma_j F(v_{ji}-p)\ge 1`$ ($`j\le m`$, $`i\in I_j`$). For hardness, reduce from Non-Betweenness (Guttmann and Maucher, 2006): given triples $`(x,b,z)`$ of distinct elements of $`A`$, set $`Y=A`$, $`p=2\mathbf{1}`$, and for each triple prescribe the segment $`\operatorname{conv}\{p+e_x-e_b, p+e_z-e_b\}`$. A linear functional $`F:\mathbb{R}^A\to\mathbb{R}`$ avoids $`0`$ on this segment iff $`Fe_x-Fe_b`$ and $`Fe_z-Fe_b`$ have the same strict sign, meaning $`Fe_b`$ does not lie between $`Fe_x`$ and $`Fe_z`$. Perturbing unused ties yields a total order solving Non-Betweenness; conversely, integer ranks solve (2). Every segment avoids $`p`$ and has $`2`$ vertices, so $`c\in\{1,2\}`$ by (3). ◻

</div>

## Exact Minimum Affine Pieces at Minimum Dimension

<div id="thm:pieces-lower" class="theorem">

**Theorem 5** (Universal piece lower bound; Lean: `Pieces.Chart.extra`). *Let $`(P,\Gamma)`$ be a nonconstant decision task ($`c(P,\Gamma)=r>0`$) over $`n=|Y|`$ outcomes. Every calibrated polyhedral surrogate $`(L,f)`$ on $`\mathbb{R}^r`$ uses at least $`n+r+1`$ total affine forms across its $`n`$ sections (i.e., at least $`r+1`$ extra forms beyond one base affine form per outcome).*

</div>

<div class="proof">

*Proof.* In each outcome section $`L_y(u) = \max_{e\in E_y} (\alpha_{ye} + \beta_{ye}\cdot u)`$, choose one base form $`e_0(y)\in E_y`$ and subtract it from the remaining forms in $`E_y`$. Collecting the $`T = \sum_{y\in Y} (|E_y|-1)`$ non-base difference forms gives an affine map $`u\mapsto a + Du\in\mathbb{R}^T`$, where $`D:\mathbb{R}^r\to\mathbb{R}^T`$ is linear. Along any fiber $`\{u : Du = \text{const}\}`$, every difference $`L_y(u) - (\alpha_{y,e_0(y)} + \beta_{y,e_0(y)}\cdot u)`$ is constant, so every $`L_y`$ is affine on the fiber. Consequently, every bounded-below risk $`R_p`$ is constant on each fiber of $`D`$. Choosing a linear right inverse $`S:\operatorname{im}(D)\to\mathbb{R}^r`$ of $`D`$ and replacing $`(L,f)`$ by $`(L\circ S, f\circ S)`$ on $`\operatorname{im}(D)\cong\mathbb{R}^{\operatorname{rank} D}`$ preserves the exact range of every $`R_p`$ and hence calibration. Therefore $`\operatorname{rank} D \ge r`$, so $`T\ge r`$.

Suppose for contradiction that $`T=r`$. Then $`D:\mathbb{R}^r\to\mathbb{R}^r`$ is bijective, so there is a unique $`u_*\in\mathbb{R}^r`$ with $`Du_* = -a`$. At $`u_*`$, every within-outcome difference vanishes; along any ray $`t\mapsto u_* + tw`$ ($`t\ge 0`$), every coordinate of $`a + D(u_*+tw) = tDw`$ keeps constant sign, so every section $`L_y`$ is affine on the ray. Because $`R_p`$ is bounded below on $`\mathbb{R}^r`$ for every $`p\in P`$, $`R_p(u_*+tw)`$ cannot decrease with $`t`$, whence $`R_p(u_*) = \inf R_p`$ for *every* $`p\in P`$. Thus $`f(u_*)\in \Gamma(p)`$ for all $`p\in P`$, contradicting $`r>0`$. Hence $`T\ge r+1`$ and the total count is at least $`n+r+1`$. ◻

</div>

<div id="thm:pieces-exact" class="theorem">

**Theorem 6** (Sharp piece count on the sign family; Lean: `Hinge.Design.calibrates`). *Let $`s\in\{-1,1\}^{J\times I}`$ be a nonempty sign matrix containing both constant columns, and let $`r\ge 1`$ be the minimum convex calibration dimension of the sign-gadget center problem (4) over $`n=|I|+|J|`$ outcomes. Then:*

1.  *There exists a calibrated polyhedral surrogate in dimension $`r`$ with **exactly $`n+r+1`$ total affine forms** and peak **at most $`2`$ forms per outcome** (both minimal).*

2.  *Requiring every section $`L_y`$ to be globally nonnegative on $`\mathbb{R}^r`$ costs at most $`2n+r+1`$ total forms (peak at most $`3`$).*

</div>

<div class="proof">

*Proof.* Since $`s`$ is realizable in dimension $`n-1`$ via the identity on the zero-sum subspace, $`1\le r\le n-1`$. Let $`(X_i, g_j, A_j)`$ realize $`s`$ in $`\mathbb{R}^r`$. The vector $`b = X_{i_+} - X_{i_-}`$ satisfies $`g_j\cdot b > 0`$ for every $`j\in J`$. Completing $`b`$ to a basis of $`\mathbb{R}^r`$ and adding small perturbations of the other basis vectors to $`b`$ produces a basis $`b_1,\dots,b_r`$ of $`\mathbb{R}^r`$ with $`g_j\cdot b_k > 0`$ for all $`j\in J`$ and $`1\le k\le r`$. Let $`Z_y\in\mathbb{R}^r`$ be the coordinate vector of $`Fe_y`$ in this basis. For normalized laws $`q\in S`$, the projected displacement $`z(q) = \sum_{y\in Y} (q_y - p_y) Z_y`$ satisfies $`g_j^{\mathrm{coord}}\cdot z(q) > 0`$ for the owning $`j`$, where every entry of $`g_j^{\mathrm{coord}}`$ is strictly positive. Hence $`\max_{1\le k\le r} z_k(q) > 0`$ on the compact set $`S`$. Pick $`\varepsilon > 0`$ such that $`\max_k z_k(q) > 2\varepsilon`$ on $`S`$ (explicitly, one quarter of the minimum over $`j,i`$ of $`(g_j\cdot F(v_{ji}-p)/(2n)) / \sum_k (g_j\cdot b_k)`$).

Set $`a_y = Z_y - \sum_{z\in Y} p_z Z_z - \varepsilon\mathbf{1}\in\mathbb{R}^r`$, $`t(q) = \sum_y q_y a_y`$, and $`B = \max_{y,k}|a_{yk}|`$. Since $`r+1\le n`$, assign the $`r+1`$ facets of the standard $`r`$-simplex to $`r+1`$ distinct outcomes $`o(0), o(1), \dots, o(r)\in Y`$. Set $`W = 4n(B+1)`$ and define
``` math
\label{eq:hinge-exact}
L_y(u) = -a_y\cdot u + W\left(\mathbf{1}_{y=o(0)}\Bigl(\sum_{k=1}^r u_k - 1\Bigr)_+ + \sum_{k=1}^r \mathbf{1}_{y=o(k)}(-u_k)_+\right).
```
Decode $`f(u) = 1`$ iff $`\sum_{k=1}^r u_k > 1/2`$. Because every $`q\in\{p\}\cup S`$ has all entries at least $`1/(2n)`$, each expected penalty weight $`w_i = q_{o(i)}W`$ satisfies $`w_i \ge 2(B+1) \ge 2B`$. For any $`q`$ with $`h = \max_k t_k(q)`$, every coordinate satisfies $`0 \le h - t_k(q) \le 2B \le w_k`$, hence
``` math
w_k(-u_k)_+ - t_k(q)u_k = w_k(-u_k)_+ + (h - t_k(q))u_k - h u_k \ge -h u_k.
```
Summing over $`k`$ yields $`R_q(u) \ge w_0(s-1)_+ - h s`$ where $`s = \sum_{k=1}^r u_k`$. At $`p`$, $`t_k(p)=-\varepsilon`$, so $`h=-\varepsilon < 0`$ (and the inequality also holds with $`h=0`$): $`R_p(u)\ge \varepsilon s + w_0(s-1)_+`$ if $`s\ge 0`$ and $`R_p(u)\ge 0`$ always, with $`R_p(0)=0`$; any report with $`s>1/2`$ incurs excess at least $`\varepsilon/2`$. At $`q\in S`$, $`h > \varepsilon > 0`$ and $`w_0 > h`$, so $`R_q(u)\ge -h`$ with equality at the unit basis vector $`e_{k^*}`$ maximizing $`t_k(q)`$, while any report with $`s\le 1/2`$ has $`R_q(u) \ge -h/2`$, incurring excess at least $`h/2 > \varepsilon/2`$. Exactly $`r+1`$ outcomes carry one hinge penalty each, giving $`n+r+1`$ total affine forms and peak $`2`$. The same construction applies after trimming $`s`$ at any realizable dimension.

For global nonnegativity, replacing each $`L_y`$ by $`\max(0, L_y + C)`$ for any $`C > B`$ adds at most one form per outcome (at most $`2n+r+1`$ total, peak $`3`$): on the unit simplex $`\Delta_r`$ (which contains $`0`$ and $`e_1,\dots,e_r`$), $`-a_y\cdot u \ge -B > -C`$, so the floor is inactive at all displayed minimizers and can only raise risk elsewhere. ◻

</div>

## Matching Double-Exponential Rational Coefficient Height

<div id="thm:sign-bits" class="theorem">

**Theorem 7** (Sharp $`2^{\Theta(n)}`$ bit height for fixed $`r\ge 2`$). *Fix any integer $`r\ge 2`$. Among realizable sign-gadget center problems (4) of minimum dimension $`r`$ on $`n`$ outcomes (every listed law having $`O(\log n)`$-bit rational coordinates):*

1.  *Every instance admits a calibrated polyhedral surrogate in dimension $`r`$ with $`n+r+1`$ total affine forms (or globally nonnegative with $`\le 2n+r+1`$ forms) whose rational coefficients have bit height $`2^{O_r(n)}`$.*

2.  *For all sufficiently large $`n`$, there exist instances for which **every** calibrated rational polyhedral surrogate in dimension $`r`$—regardless of its total number of pieces or link representation, and whether or not sections are globally nonnegative—has rational slope bit height at least $`2^{\Omega_r(n)}`$.*

</div>

<div class="proof">

*Proof.* *Upper bound.* System (3) has $`r(|I|+2|J|)=O_r(n)`$ real variables, strict polynomial inequalities of degree $`2`$, and coefficients in $`\{-1,0,1\}`$. By Kang and Müller (2012, Theorem 13, reformulating Basu, Pollack, and Roy, Theorem 1.3.5), every feasible instance admits a rational solution $`(X_i, g_j, A_j)`$ of bit height $`2^{O_r(n)}`$. Let $`b = X_{i_+} - X_{i_-}`$ and pick a nonzero coordinate $`k_0`$ of $`b`$. Forming the basis $`b`$ and $`b + \lambda e_k`$ ($`k\ne k_0`$) with any positive rational $`\lambda < \min_{j,k} (g_j\cdot b)/(1+|g_{jk}|)`$, inverting this fixed $`r\times r`$ matrix, setting $`\varepsilon`$ from the rational vertex margins, and assembling (5) (plus optional floor $`C`$) increase bit lengths by at most a factor $`\operatorname{poly}_r(n)`$, maintaining height $`2^{O_r(n)}`$.

*Lower bound.* By Kang and Müller (2012, Corollary 15), for each $`k\in\mathbb{N}`$ there exists an $`r`$-realizable sign matrix $`s`$ with $`|I|+|J| = O_r(k)`$ containing both constant columns such that every $`r`$-realization has *span* (ratio of largest to smallest nonzero distance between uniquely specified hyperplane intersection vertices) at least $`2^{2^k}`$. Pad $`s`$ with the $`d=r`$ dimension-forcing block from Theorem 4(2); every old uniquely specified intersection point remains an intersection point in any joint realization, so the span lower bound survives with $`n = O_r(k)`$. (Any larger outcome count $`n`$ is filled by duplicating sign columns after taking $`k=\lfloor n/C_r\rfloor`$.)

Suppose $`(L,f)`$ is a rational polyhedral calibration in $`\mathbb{R}^r`$ whose slope vectors have rational height at most $`H`$. Because $`R_p`$ is polyhedral and bounded below, linear programming guarantees an attained minimizer $`u_*\in\mathbb{R}^r`$ (not assumed rational). For each $`y\in Y`$, let $`E_y`$ be the finite set of slope vectors of affine forms of $`L_y`$ that are active (tied for maximum) at $`u_*`$. By the maximum rule for polyhedral subgradients and uniformity of $`p`$, $`0 \in \sum_{y\in Y} \operatorname{conv} E_y`$, so the linear system
``` math
\lambda_{ye} \ge 0,\qquad \sum_{e\in E_y} \lambda_{ye} = 1 \quad (y\in Y),\qquad \sum_{y\in Y}\sum_{e\in E_y} \lambda_{ye}\, e = 0
```
is feasible. A basic feasible solution has at most $`n+r`$ positive entries $`\lambda_{ye}`$—independent of $`|E_y|`$. Clearing the denominators of those at most $`n+r`$ active slope vectors (each of height $`\le H`$, so clearing multiplies lengths by at most $`r(n+r)H`$) and solving the selected independent equations via Cramer’s rule gives rational subgradients $`F_y = \sum_{e\in E_y} \lambda_{ye} e \in \mathbb{Q}^r`$ of height at most $`\operatorname{poly}_r(n)(H+1)`$. Since $`L_y(u) \ge L_y(u_*) + F_y\cdot(u-u_*)`$ for all $`y`$ and $`\sum_y p_y F_y = 0`$, every law $`q`$ with $`\sum_y q_y F_y = 0`$ is minimized at $`u_*`$, so calibration forces $`F(q-p)\ne 0`$ on every patch $`P_j`$ (and in the trimmed problem, Carathéodory projection equality yields the same conclusion on the original patches).

For each row $`j`$, strict separation and scaling imply feasibility of $`s_{ji} g_j\cdot(F_i - F_j) \ge 1`$ for all $`i\in I`$. Splitting $`g_j = g_j^+ - g_j^-`$ and taking a basic feasible solution in dimension $`r`$ produces rational normals $`g_j\in\mathbb{Q}^r`$ of height $`\operatorname{poly}_r(n)(H+1)`$, and hence rational hyperplanes $`g_j\cdot x = g_j\cdot F_j`$ of height $`\operatorname{poly}_r(n)(H+1)`$ realizing $`s`$. Every uniquely specified intersection vertex solves $`r`$ linearly independent equations of this height, so its coordinates have height $`\operatorname{poly}_r(n)(H+1)`$. Consequently every nonzero Euclidean distance between two such vertices lies in $`[2^{-\operatorname{poly}_r(n)(H+1)}, 2^{\operatorname{poly}_r(n)(H+1)}]`$. Comparing against the span lower bound $`2^{2^k}`$ forces $`\operatorname{poly}_r(n)(H+1) \ge 2^k`$, and hence $`H \ge 2^{\Omega_r(n)}`$. ◻

</div>

# Multiclass Zero-One Loss on Polyhedral Promises and Full-Simplex Acceptance Regions

The binary center problem in Section 3 prescribes custom binary masks on a continuum. We next show that the exact same $`\exists\mathbb{R}`$-hardness and double-exponential precision obstructions persist for *ordinary multiclass zero-one loss* (mode prediction) on explicit rational simplices, and then establish two full-simplex hardness theorems for acceptance-region specifications.

## General Mode Transfer via Marker Cancellation

<div id="thm:mode-er" class="theorem">

**Theorem 8** ($`\exists\mathbb{R}`$-hardness of multiclass mode on rational simplices; Lean: `Transfer`). *For every fixed $`d\ge 2`$, deciding whether $`c(P,\Gamma_{01})\le d`$ for **ordinary multiclass zero-one loss** on an explicit finite union $`P`$ of rational simplices with at most $`d+1`$ vertices each is $`\exists\mathbb{R}`$-hard (and $`\mathrm{NP}`$-hard at $`d=1`$; lower and upper principles formalized in `Transfer.extract` and `Transfer.weighted`). On the constructed family:*

1.  *Every instance satisfies $`c(P,\Gamma_{01}) \in \{d, d+1\}`$ (complete for $`\exists\mathbb{R}`$ at $`d\ge 2`$ and for $`\mathrm{NP}`$ at $`d=1`$ when the source patch arrays are included).*

2.  *Every yes instance (and every instance in dimension $`d+1`$) admits a globally nonnegative, strictly convex quadratic calibration, as well as a globally nonnegative polyhedral calibration with $`O_d((m+1)^{d+1})`$ affine forms per outcome.*

3.  *The lower bounds apply to arbitrary finite convex sections with finite prescribed infima (including nonattainment).*

4.  *Applying the transfer to the untrimmed sign family preserves $`2^{\Theta(n+m)}`$ worst-case rational coefficient bit height in the new outcome count for both polyhedral and strictly convex quadratic witnesses at every fixed $`d\ge 2`$.*

</div>

<div class="proof">

*Proof.* Start from a center-versus-hull instance $`(p, P_1,\dots,P_m)`$ on $`n`$ outcomes with $`p\in\R_{>0}^n`$, $`m\ge 1`$, and compact patches $`P_j\subseteq\Delta_n`$. Fix $`d\ge 1`$ and form $`n+d+m+3`$ outcomes partitioned into four blocks, dividing all masses by the common constant $`M = 1 + 4(d+1) + 2 + 6 = 4d+13`$:

- the $`n`$ original coordinates $`q\in\Delta_n`$;

- $`d+1`$ *tag* coordinates $`4, 4+t_1,\dots,4+t_d`$;

- one *slack* coordinate $`2 - \sum_{i=1}^d t_i`$;

- $`m+1`$ *marker* coordinates $`z_0, z_1,\dots,z_m`$ of total mass $`6`$.

Denote this affine chart by $`Q(q,t,z)\in\Delta_{n+d+m+3}`$. Fix $`z^* = (3, 3/m,\dots,3/m)`$ and the full-support center $`p^* = Q(p,0,z^*)`$. Define the promise $`P`$ to be the union of $`\{p^*\}`$ and two classes of patches:

1.  *Near cross-polytope facets.* For each $`j=1,\dots,m`$, set $`q=p`$, $`z = z^* + s(e_j - e_0)`$, and $`\|t\|_1 + |s| = 1/(4m)`$, listing all $`2^{d+1}`$ closed facets of this cross-polytope boundary. Because $`Q`$ is affine injective, each facet is a rational simplex with $`d+1`$ vertices. Since every marker coordinate is at most $`3+1/4`$, the slack coordinate is at most $`2+1/4`$, and every original coordinate is at most $`1`$, the Bayes-optimal modes are precisely the maximizers of $`(0, t_1,\dots,t_d)`$ among the $`d+1`$ tag coordinates.

2.  *Far patches.* For each $`j=1,\dots,m`$ and $`q\in P_j`$, take $`t=0`$ and $`z = 6e_j`$. Marker $`j`$ has mass $`6/M`$ while every other coordinate has mass at most $`4/M`$, so marker $`j`$ is the unique mode.

For fixed $`d`$, the chart and $`2^{d+1}m`$ near facets have polynomial size, the vertex counts of the original patches $`P_j`$ are unchanged, and every radial size is explicit and independent of any realization margin.

*Lower bound: exact marker cancellation (`Transfer.extract`).* Suppose $`(L,f)`$ calibrates $`(P,\Gamma_{01})`$ in dimension $`r`$. By the flat theorem (`ConvexReports.Flats`) at the full-support center $`p^*`$, there exists a linear price map $`G:\mathbb{R}^{n+d+m+3}\to\mathbb{R}^r`$ with $`Gp^*=0`$ such that any two prescribed laws in $`P`$ annihilated by $`G`$ share a minimizing sequence and hence a common mode. By linearity (absorbing $`1/M`$ into the blocks), write
``` math
GQ(q,t,z) = A(q-p) + Ct + B(z - z^*).
```
We claim that $`Ct + sB(e_j - e_0) = 0`$ implies $`t=0`$ for every $`j=1,\dots,m`$. Indeed, if $`t\ne 0`$, rescale $`(t,s)`$ and $`(-t,-s)`$ by $`\alpha = (4m(\|t\|_1+|s|))^{-1} > 0`$ onto the $`j`$-th near cross-polytope boundary. Both resulting near laws lie in $`P`$ and are annihilated by $`G`$, so they must share a tag maximizer. Yet the lists $`(0,\alpha t_1,\dots,\alpha t_d)`$ and $`(0,-\alpha t_1,\dots,-\alpha t_d)`$ cannot share a maximizer when $`t\ne 0`$: if $`0`$ maximizes both then every $`t_i=0`$, and if $`i\ge 1`$ maximizes both then $`\alpha t_i \ge 0`$ and $`-\alpha t_i \ge 0`$, forcing $`t_i=0`$ and hence $`t=0`$.

Setting $`s=0`$ shows $`\ker C = \{0\}`$, so $`r\ge d`$. When $`r=d`$, $`C:\mathbb{R}^d\to\mathbb{R}^d`$ is surjective: for each $`j=1,\dots,m`$, choose $`t\in\mathbb{R}^d`$ with $`Ct + B(e_j - e_0) = 0`$. The implication forces $`t=0`$, and therefore $`B(e_j - e_0) = 0`$ for every $`j`$. Since $`6e_j - z^* = \sum_{l=1}^m c_{jl}(e_l - e_0)`$ lies in $`\operatorname{span}\{e_1-e_0,\dots,e_m-e_0\}`$, every far law satisfies $`GQ(q,0,6e_j) = A(q-p)`$. Because marker $`j`$ is the unique mode on far patch $`j`$ whereas $`p^*`$ has only tag modes, $`A(q-p)\ne 0`$ for every $`q\in P_j`$. Thus $`A`$ solves the source binary center problem in dimension $`d`$.

*Upper bound: weighted quadratic with free denominator scale (`Transfer.tilt`, `Transfer.weighted`).* Conversely, suppose $`F:\mathbb{R}^n\to\mathbb{R}^d`$ satisfies $`F(q-p)\ne 0`$ on $`\bigcup_j P_j`$. Choose linear readings $`a_y\in\mathbb{R}^d`$ and positive weights $`w_y > 0`$ such that
``` math
\sum_y M Q_y a_y = F(q-p) + t, \qquad \sum_y M Q_y w_y = M + \sum_{j=0}^m c_j z_j =: W(z),
```
by setting $`a_i = F(e_i-p)`$ on the $`n`$ original outcomes, the $`d`$ standard basis vectors $`e_1,\dots,e_d`$ on the nonconstant tags, $`-\sum_{k=1}^d e_k`$ on the constant tag, and $`0`$ elsewhere; and setting $`w_y = 1 + c_j`$ on marker $`j\in\{0,\dots,m\}`$ ($`c_j\ge 0`$) and $`w_y=1`$ elsewhere. The globally nonnegative, strictly convex quadratic sections
``` math
L_y(u) = w_y \|u - a_y/w_y\|_2^2
```
have unique conditional minimizer $`v(q,t,z) = (F(q-p)+t)/W(z)`$ and excess risk $`(W(z)/M)\|u - v\|_2^2`$. On far patch $`j`$, compactness gives $`0 < l_j \le \|F(q-p)\|_\infty \le h_j`$, so $`\|v\|_\infty \in [l_j, h_j]/(M + 6c_j)`$. Choose $`c_1,\dots,c_m\ge 0`$ sequentially so that these $`m`$ closed intervals are pairwise disjoint and strictly ordered. Then increase $`c_0`$ so that on all near laws (where $`z_0 \ge 3 - 1/4`$ and $`\|t\|_\infty \le 1/(4m)`$), every near optimizer $`v`$ has $`\|v\|_\infty`$ strictly below $`\min_j l_j/(M+6c_j)`$. Decode marker $`j`$ on an open $`\ell_\infty`$-annulus separating interval $`j`$ from all other intervals and from the near ball, and otherwise decode an $`\arg\max`$ of $`(0, u_1,\dots,u_d)`$ over the tags. Because $`W(z) > 0`$ preserves tag comparisons on the near ball, every optimizer lies in the interior of a correct region and quadratic excess gives a strictly positive conditional gap. Crucially, the markers scale the denominator arbitrarily even though the lower bound forced $`B(e_j-e_0)=0`$ at the center.

*Unconditional $`d+1`$ upper witness.* For any input (even an incompatible binary source), replace the numerator by $`(t, \sum_{j=1}^m z_j)\in\mathbb{R}^{d+1}`$. Far numerators have last coordinate $`6`$ while near numerators have last coordinate at most $`3 + 1/4`$; the same sequential weight choices $`c_1,\dots,c_m,c_0`$ separate all far shells and the near ball, and the first $`d`$ coordinates decode tags on the near ball. Thus $`c(P,\Gamma_{01})\in\{d,d+1\}`$.

*Nonnegative polyhedral witness at the same dimension.* Reindex the separated far intervals of $`\|v\|_\infty`$ in increasing order and set radii $`R_j = j+1`$ ($`1\le j\le m`$). Increasing $`c_0`$ if needed, choose $`b_1`$ strictly between $`2\max_{\text{near}}\|v\|_\infty`$ and the first far interval, and choose $`b_{j+1}-b_j`$ strictly between far intervals $`j`$ and $`j+1`$. Consider the site values $`\max\{0, v_1,\dots,v_d, (R_j\|v\|_\infty - b_j)_{j=1}^m\}`$, realized by inner sites $`0, e_1,\dots,e_d`$ (cost $`0`$) and shell sites $`\pm R_j e_k`$ (cost $`b_j`$). Pick $`D > \max_y \|a_y/w_y\|_\infty`$ and set
``` math
g(u) = \min_{\lambda\in\Delta} \left\{ \sum_s \lambda_s b_s + D\Bigl\|u - \sum_s \lambda_s s\Bigr\|_1 \right\}, \qquad L_y(u) = w_y g(u) - a_y\cdot u.
```
By LP duality, $`g(u) = \max_{(h,r)} (h + r\cdot u)`$ over the vertices of the pointed polyhedron $`\{\|r\|_\infty \le D,\ h + r\cdot s \le b_s\ \forall s\}`$ in $`\mathbb{R}^{d+1}`$, which has $`O_d((m+1)^{d+1})`$ vertices. Shifting each coercive section by $`\|a_y\|_\infty \max_j R_j`$ makes every $`L_y`$ globally nonnegative. Normalized risk is $`g(u) - v\cdot u`$, whose minimizers are precisely the convex hull of winning sites (displacement incurs $`(D-\|v\|_\infty)\|\cdot\|_1`$). On far patch $`j`$, winning sites lie in shell $`j`$ with fixed signs per active coordinate, so every minimizing mixture has $`\|u\|_1 = R_j`$; on near laws, winning inner sites have $`\|u\|_1 \le 1`$ with barycentric weights supported on optimal tags. Decoding marker $`j`$ in the band $`|\|u\|_1 - R_j| < 1/3`$ and otherwise maximizing $`(1-\sum_{k=1}^d u_k, u_1,\dots,u_d)`$ gives a strictly positive wrong-link gap. The $`d+1`$ fallback uses the same shell sites in $`\mathbb{R}^{d+1}`$, inner sites on the first $`d`$ axes, and the same inner decoder on the first $`d`$ coordinates (since $`b_1 > 2\max_{\text{near}}\|v\|_\infty`$ keeps all shells strictly inactive on the near ball).

*Precision preservation.* Applying the transfer to the untrimmed sign family gives $`O(n+m)`$ outcomes for fixed $`d`$. For a rational polyhedral witness of height $`H`$ at dimension $`d`$, the basic-subgradient argument of Theorem 7 (weighted by the $`O(\log(n+m))`$-bit positive center coordinates $`p^*_y`$) yields a price matrix $`G`$ of height $`\operatorname{poly}_d(n+m)(H+1)`$ whose block $`A`$ realizes the sign matrix, forcing $`H \ge 2^{\Omega_d(n+m)}`$. The same lower bound holds for rational strictly convex quadratic sections $`L_y(u) = \frac{1}{2} u^\top H_y u + b_y^\top u + c_y`$ of bit height $`H`$: clearing denominators across the $`O(n+m)`$ terms of $`\sum_y p^*_y H_y`$ and $`\sum_y p^*_y b_y`$ multiplies denominator bit lengths by $`O(n+m)`$, keeping the $`d\times d`$ center linear system, its unique minimizer $`u_*`$, and the outcome gradients $`G_y = H_y u_* + b_y`$ at height $`\operatorname{poly}_d(n+m)(H+1)`$. Conversely, the $`2^{O_d(n+m)}`$-bit rational solution $`F`$ yields positive rational lower bounds $`l_j`$ and upper bounds $`h_j`$, allowing $`M+6c_j`$ to be chosen as successive powers of two whose bit lengths grow by $`2^{O_d(n+m)}`$ at each step, giving matching $`2^{O_d(n+m)}`$-bit quadratic and polyhedral witnesses. ◻

</div>

## Full-Simplex Relatively Open Binary Acceptance Regions

<div id="thm:open-full" class="theorem">

**Theorem 9** (Full-simplex $`\exists\mathbb{R}`$-completeness for open binary regions; Lean: `Transfer.full`). *Given a positive center $`p\in\Delta_Y`$ and closed rational hulls $`P_1,\dots,P_m\subseteq\Delta_Y`$ with $`p\notin S = \bigcup_{j=1}^m P_j`$, define a full-simplex binary task on all of $`\Delta_Y`$ by assigning action $`1`$ the relatively open acceptance region $`\Delta_Y\setminus\{p\}`$ and action $`0`$ the relatively open acceptance region $`\Delta_Y\setminus S`$. Then $`c(\Delta_Y, \Gamma_{\mathrm{open}}) \le d`$ iff $`c(\{p\}\cup S, \Gamma)\le d`$. Consequently, deciding $`c\le d`$ on the full simplex for binary relatively open acceptance regions (specified by polynomial-size Boolean combinations of strict linear inequalities) is $`\mathrm{NP}`$-complete for $`d=1`$ and $`\exists\mathbb{R}`$-complete for every fixed $`d\ge 2`$.*

</div>

<div class="proof">

*Proof.* Necessity follows by restricting a full-simplex calibration to $`\{p\}\cup S`$. Sufficiency uses the same squared loss $`L_y(u) = \|u - Fe_y\|_2^2`$ and ball decoder from Theorem 3: every $`q\in\Delta_Y\setminus(\{p\}\cup S)`$ accepts both actions $`0`$ and $`1`$, so no wrong link exists off $`\{p\}\cup S`$, while $`\{p\}`$ and $`S`$ retain their strictly positive gaps. For the hard simplex-trimmed family, each $`P_j`$ is a simplex whose affine hull and barycentric tests have polynomial-size rational inequality descriptions. ◻

</div>

## Full-Simplex Closed Rational H-Polytopes at Every Fixed Dimension

Acceptance regions of a finite loss matrix are closed polytopes, not open sets. We next prove $`\mathrm{NP}`$-hardness at *every* fixed dimension $`d\ge 1`$ when each action $`a\in A`$ is given one full-dimensional closed rational H-polytope $`C_a\subseteq\Delta_Y`$ of acceptable laws. The scalar case ($`d=1`$) is proved directly in Section 5.2 (yielding $`\mathrm{NP}`$-completeness and a $`\{1,2\}`$ dimension gap); here we lift that construction to every $`d = k+1 \ge 2`$ via a topological degree argument that requires no minimizer attainment or link continuity.

<div id="thm:closed-full" class="theorem">

**Theorem 10** (Full-simplex $`\mathrm{NP}`$-hardness for closed H-polytopes at all fixed $`d\ge 1`$; Lean: `Transfer.crossing`). *For every fixed $`d\ge 1`$, deciding whether $`c(\Delta_Y,\Gamma)\le d`$ is $`\mathrm{NP}`$-hard when the input specifies one full-dimensional closed rational H-polytope $`C_a\subseteq\Delta_Y`$ per action $`a\in A`$ (with $`a\in\Gamma(p)\iff p\in C_a`$). Every constructed instance satisfies $`c(\Delta_Y,\Gamma)\in\{d,d+1\}`$.*

</div>

<div class="proof">

*Proof.* The base case $`d=1`$ is Theorem 14 below. Fix $`d=k+1`$ with $`k\ge 1`$. Start with a Non-Betweenness instance of triples on a nonempty set $`V_0`$ of distinct original items. Add a root item $`r`$ together with the constraint $`(x,r,y)`$ for every unordered pair $`\{x,y\}`$ of distinct items in $`V_0`$ (a feasible order of $`V_0`$ extends by placing $`r`$ first). Add the fresh default item $`*`$ as in Theorem 14, yielding $`A = V_0\cup\{r,*\}`$ with $`|A|\ge 3`$, and let $`C_a\subseteq\Delta_A`$ be the resulting scalar H-polytope acceptance regions (with $`H`$ computed *after* adding the root constraints). By Theorem 14: (i) at each pure law $`e_x`$, the unique allowed action is $`x`$; (ii) along every edge $`[e_x,e_z]`$ of a listed triple $`(x,b,z)`$, action $`b`$ is forbidden; and (iii) on all of $`\Delta_A`$, a $`1`$-dimensional calibration exists in yes cases and a $`2`$-dimensional calibration always exists.

*Product lift with tag comparisons.* Form the enlarged outcome set $`Y = A\times\{-1,1\}^k`$. Every law $`P\in\Delta_Y`$ has first marginal $`p\in\Delta_A`$ and tag-mean vector $`t\in B = [-1,1]^k`$; conversely, every $`(p,t)\in\Delta_A\times B`$ has a continuous product realization $`Q(p,t)\in\Delta_Y`$ taking independent sign coordinates with $`\Pr(\text{coord } i = +1) = (1+t_i)/2`$. Define actions $`(a,j)`$ for $`a\in A`$ and $`j\in\{-8,\dots,8\}^k`$, with closed H-polytope acceptance regions
``` math
C_{a,j} = \bigl\{P\in\Delta_Y : p(P)\in C_a,\ \|t(P) - j/8\|_\infty \le 1/8\bigr\}.
```
Each $`C_a`$ contains a relative neighborhood of $`e_a`$ and each grid box has interior in $`B`$, so every $`C_{a,j}`$ is full-dimensional in $`\Delta_Y`$. For fixed $`d=k+1`$, $`|Y|`$ and $`|A|\cdot 17^k`$ grow polynomially. Adding the $`k`$ squared-error terms for the tag means to the $`1`$-D (yes) or $`2`$-D (always) surrogate on $`\Delta_A`$ and decoding each tag coordinate to its nearest grid point in $`\{-8,\dots,8\}/8`$ after clipping proves $`c\le d`$ on yes instances and $`c\le d+1`$ unconditionally.

*Regularized continuous map with convex fibers.* Suppose $`(L,f)`$ calibrates $`(\Delta_Y,\Gamma)`$ in dimension at most $`d`$; pad with ignored coordinates to $`\mathbb{R}^d`$. Because every pure law is in $`\Delta_Y`$, each $`L_y`$ is bounded below; shift each section to be globally nonnegative. For fixed $`\varepsilon > 0`$, let $`h(P) = \arg\min_{u\in\mathbb{R}^d}(R_P(u) + \varepsilon\|u\|_2^2)`$. Strict convexity and coercivity give a unique minimizer; testing $`u=0`$ bounds $`h(P)`$ uniformly over $`\Delta_Y`$, so $`h:\Delta_Y\to\mathbb{R}^d`$ is continuous. Its fibers $`h^{-1}(u)`$ are convex, because optimality of $`u`$ for $`R_P(\cdot)+\varepsilon\|\cdot\|_2^2`$ is equivalent to $`0\in \partial(R_P + \varepsilon\|\cdot\|_2^2)(u)`$, which is closed under convex combinations of $`P`$.

Consider the compact set $`K\subseteq\Delta_Y\times\Delta_Y`$ of pairs $`(P,P')`$ of three types: (a) $`\|t(P)-t(P')\|_\infty \ge 1/2`$; (b) distinct pure first marginals $`p(P)=e_x \ne e_y = p(P')`$; (c) $`p(P)=e_b`$ and $`p(P')\in[e_x,e_z]`$ for a listed triple $`(x,b,z)`$. Every pair in $`K`$ has disjoint acceptable actions. We claim that for all sufficiently small $`\varepsilon > 0`$, $`h(P)\ne h(P')`$ throughout $`K`$. Otherwise, let $`\varepsilon_n\downarrow 0`$ and $`(P_n,P'_n)\in K`$ converge to $`(P,P')\in K`$ with $`u_n = h_{\varepsilon_n}(P_n) = h_{\varepsilon_n}(P'_n)`$. For any fixed comparison report $`v\in\mathbb{R}^d`$,
``` math
\limsup_{n\to\infty} R_{P_n}(u_n) \le \limsup_{n\to\infty} \bigl(R_{P_n}(v) + \varepsilon_n\|v\|_2^2\bigr) = R_P(v).
```
Since $`L_y\ge 0`$ and $`Y`$ is finite, $`P_n \ge (1-o(1))P`$ coordinatewise on $`\operatorname{supp}(P)`$, so $`\limsup_n R_P(u_n) \le \inf R_P`$, and likewise $`\limsup_n R_{P'}(u_n) \le \inf R_{P'}`$. Thus $`(u_n)`$ simultaneously minimizes $`R_P`$ and $`R_{P'}`$, contradicting their fixed positive calibration gaps and disjoint masks. Fix such a small $`\varepsilon > 0`$, define $`f_0(p,t) = h(Q(p,t))`$, and form the compact sheets $`S_b = f_0(e_b, B)`$ ($`b\in A`$). Distinct sheets $`S_b, S_{b'}`$ are disjoint, and whenever $`h(P)\in S_b`$ with $`t(P)=0`$, the matching sheet parameter $`t`$ satisfies $`\|t\|_\infty < 1/2`$.

*Mod-two Brouwer crossing number and triangle identity.* Let $`U = \{P\in\Delta_Y : \|t(P)\|_\infty < 1/2\}`$ (convex). For distinct $`x,y,b\in A`$, define $`D_b(x,y)\in\mathbb{Z}/2\mathbb{Z}`$ to be the mod-two Brouwer degree at $`0`$ of
``` math
\Phi_\gamma : [0,1]\times B \to \mathbb{R}^{k+1}, \qquad (s,t)\mapsto h(\gamma(s)) - f_0(e_b,t),
```
where $`\gamma:[0,1]\to U`$ is any continuous path from $`Q(e_x,0)`$ to $`Q(e_y,0)`$. On $`\partial([0,1]\times B)`$, $`\Phi_\gamma`$ never vanishes: at $`s\in\{0,1\}`$ by distinct pure marginals, and on $`\partial B`$ because $`\|t\|_\infty = 1`$ exceeds $`1/2`$ away from $`t(\gamma(s))\in(-1/2,1/2)^k`$. By convexity of $`U`$ and homotopy invariance of Brouwer degree, $`D_b(x,y)`$ is independent of $`\gamma`$, invariant under path reversal, and vanishes whenever $`\gamma`$ avoids $`S_b`$; in particular, $`D_b(x,y)=0`$ for every listed triple $`(x,b,y)`$ using the straight zero-tag path $`\gamma(s) = Q((1-s)e_x + se_y, 0)`$. Moreover, $`D_b(x,y)=1`$ forces $`h(\gamma([0,1]))\cap S_b \ne \varnothing`$.

We prove that for any three distinct $`b,x,y\in A`$,
``` math
\label{eq:triangle-parity}
D_b(x,y) + D_y(b,x) + D_x(y,b) = 1 \pmod 2.
```
Let $`C\cong S^1`$ be the hexagon whose six vertices are the ordered pairs of distinct pure laws among $`\{e_b, e_x, e_y\}`$, with each edge fixing one coordinate and moving the other linearly along the opposite edge of the triangle $`\operatorname{conv}\{e_b,e_x,e_y\}`$. Swapping the pair is the antipodal involution on $`C`$. On $`C\times B`$, the map $`(p,q,t)\mapsto f_0(p,t)-f_0(q,-t)`$ is odd under $`(p,q,t)\mapsto(q,p,-t)`$ and has no zeros when $`\|t\|_\infty \ge 1/2`$, since $`\|t-(-t)\|_\infty = 2\|t\|_\infty \ge 1 > 1/2`$ holds for *any* marginals. Fix a marginal $`p_0\in\Delta_A`$, let $`\mu(t)=\max(0, 2\|t\|_\infty - 1)`$, set $`\tilde p = (1-\mu(t))p + \mu(t)p_0`$ and $`\tilde q = (1-\mu(t))q + \mu(t)p_0`$, and form $`F(p,q,t) = f_0(\tilde p,t) - f_0(\tilde q,-t)`$. Because $`\mu`$ is continuous, even, vanishes for $`\|t\|_\infty\le 1/2`$, and equals $`1`$ on $`\partial B`$, $`F`$ remains odd, preserves the exact zero set, and descends to the quotient collapsing $`C`$ to a point over each $`t\in\partial B`$. Radially identifying the cube $`B`$ with the unit Euclidean ball $`D^k`$ (mapping $`\|t\|_\infty`$ to $`\|w\|_2`$) and sending $`(z,w)\in S^1\times D^k`$ to $`(\sqrt{1-\|w\|_2^2}\,z, w)`$ identifies this quotient with $`S^{k+1}`$ and turns $`(p,q,t)\mapsto(q,p,-t)`$ into the antipodal map.

Pick a half-hexagon of three consecutive edges joining two opposite vertices; its quotient image is a closed hemisphere $`H_+\cong D^{k+1}`$. On the equator $`\partial H_+\cong S^k`$, $`F`$ is nonvanishing: for $`\|t\|_\infty < 1/2`$ we have $`\mu(t)=0`$ and opposite hexagon vertices have distinct pure marginals, while for $`\|t\|_\infty \ge 1/2`$ tag separation $`\|t-(-t)\|_\infty \ge 1 > 1/2`$ survives the blending. Normalizing $`F|_{\partial H_+}`$ yields an odd map $`S^k\to S^k`$, which has odd Brouwer degree by Borsuk’s theorem (extending radially to an odd map on $`D^{k+1}`$ and homotoping fixes the boundary). Hence $`\deg(F, H_+, 0) = 1 \pmod 2`$. By excision and additivity (the cuts at hexagon vertices are zero-free), this equals the mod-two sum of degrees on the three edge cylinders. Removing the $`\mu`$-blend by homotopy, then linearly shrinking the tag argument on the *moving* marginal to $`0`$ while keeping the fixed marginal’s tag argument unchanged (preserving zero-freeness at endpoints and maintaining tag distance $`\ge 1`$ on $`\partial B`$), turns the three cylinder degrees (modulo $`2`$, ignoring sign/orientation) into the three terms of (6).

*Convex fibers turn parity into a total order (`Transfer.crossing`).* For distinct $`b,x\in V_0`$, write $`b\prec x`$ iff $`D_b(r,x) = 1`$. Since $`D_r(b,x)=0`$ for all distinct $`b,x\in V_0`$, (6) gives $`D_b(r,x) + D_x(r,b) = 1\pmod 2`$, making $`\prec`$ a tournament on $`V_0`$. To rule out directed cycles, fix a zero-tag path $`\gamma_x:[0,1]\to U`$ from $`Q(e_r,0)`$ to $`Q(e_x,0)`$. Whenever $`b\prec x`$, $`\gamma_x`$ must hit $`S_b`$; let $`\tau = \mathrm{time}(x,b)\in[0,1]`$ be the first hitting time (attained by compactness of $`S_b`$), with $`h(\gamma_x(\tau)) = f_0(e_b, t_*)`$ and $`\|t_*\|_\infty < 1/2`$. Append to the prefix $`\gamma_x|_{[0,\tau]}`$ the straight segment in law space from $`\gamma_x(\tau)`$ to $`Q(e_b, t_*)`$ followed by $`s\mapsto Q(e_b, (1-s)t_*)`$ down to $`Q(e_b,0)`$. Both appendages remain inside $`U`$; the first has *constant image* $`h(\gamma_x(\tau))\in S_b`$ by convexity of fibers of $`h`$, and the second stays inside $`S_b`$. Therefore, for every $`a\prec b`$, this concatenated path from $`Q(e_r,0)`$ to $`Q(e_b,0)`$ must meet $`S_a`$; because $`S_a\cap S_b=\varnothing`$, the meeting must occur strictly earlier on the original prefix $`\gamma_x|_{[0,\tau)}`$, yielding $`\mathrm{time}(x,a) < \mathrm{time}(x,b)`$. (The same prefix-appendage construction at $`\tau = \mathrm{time}(x,x)\le 1`$ gives $`\mathrm{time}(x,a) < \mathrm{time}(x,x)`$ for every $`a\prec x`$.) A directed cycle $`a\prec b\prec c\prec a`$ would give $`\mathrm{time}(x,a) < \mathrm{time}(x,c) < \mathrm{time}(x,b) < \mathrm{time}(x,a)`$ (or an infinite strictly decreasing sequence of hitting times on distinct compact sheets separated by a uniform positive distance, contradicting continuity of $`h\circ\gamma_x`$). Hence $`\prec`$ is a strict total order on $`V_0`$ (formally checked in `Transfer.crossing`).

Finally, if $`x\prec b\prec z`$, concatenating the reversed $`r`$-to-$`x`$ path with the $`r`$-to-$`z`$ path (zero-free at $`r`$) gives $`D_b(x,z) = D_b(r,x) + D_b(r,z) = 0 + 1 = 1 \pmod 2`$, and likewise for $`z\prec b\prec x`$. Since every listed triple $`(x,b,z)`$ forces $`D_b(x,z)=0`$, $`\prec`$ satisfies every Non-Betweenness constraint.

*Exactness ($`c\ge d`$).* Dimension $`d-1=k`$ never suffices: otherwise pad the last coordinate with zero and form the same regularized map $`h:\Delta_Y\to\mathbb{R}^k\times\{0\}`$. Every cylinder map has zero last coordinate, so perturbing the target $`0`$ slightly in coordinate $`k+1`$ within the boundary clearance shows every $`D_b(x,y)=0`$, contradicting (6) (applicable since $`|A|\ge 3`$). Hence $`c\in\{d,d+1\}`$. ◻

</div>

# Scalar Calibration: Compression, Hardness, Exact Piece Budgets, and Precision

We now turn to the scalar regime ($`d=1`$), characterizing feasibility across all five input representations and determining the exact attainable piece budgets and rational bit costs on the full simplex.

## Finite Lists and the Interval Certificate Theorem

<div id="prop:finite-list" class="proposition">

**Proposition 11** (Finite lists of laws). *Let $`p_1,\dots,p_m\in\Delta_Y`$ be a finite list of laws with nonempty masks $`M_1,\dots,M_m\subseteq A`$. Then $`c\in\{0,1,\infty\}`$: $`c=0`$ iff $`\bigcap_i M_i\ne\varnothing`$; otherwise $`c=1`$ iff every group of equal laws has nonempty mask intersection; otherwise $`c=\infty`$. On normalized rational lists this is decidable in $`\mathrm{P}`$ (and in uniform $`\mathrm{AC}^0`$ for canonical equal-length padded numerator/denominator fields and explicit incidence bits). When $`c=1`$, there is a calibrated polyhedral scalar surrogate with at most $`m`$ pieces per outcome and rational coefficient height $`O(B + \log|Y| + \log m)`$ for $`B`$-bit integer row weights (or cleared rows).*

</div>

<div class="proof">

*Proof.* If two copies of the same law have disjoint masks, a report beating both thresholds in any dimension must satisfy both masks, impossible. Conversely, coalesce equal laws and pick integer features $`g\in\mathbb{Z}^Y`$ with distinct means $`z_i = p_i\cdot g`$: greedily selecting $`g_j`$ coordinate by coordinate excludes at most $`\binom{m}{2}`$ forbidden values, giving $`0\le g_y\le \binom{m}{2}`$ (or use mixed-radix packing after clearing denominators, Section 6). Sorting distinct means $`z_1<\dots<z_m`$, placing unit sites $`1,\dots,m`$, and taking slopes $`s_i = \frac{1}{2}(z_i+z_{i+1})\mathbf{1} - g`$ between sites $`i`$ and $`i+1`$ with clipped tails $`\min(0,s_1)`$ and $`\max(0,s_{m-1})`$ gives risk slope magnitude at least $`\min_{i\ne j}|z_i-z_j|/2`$ on the wrong side of each boundary and wrong-link gap at least $`\min_{i\ne j}|z_i-z_j|/4`$ under nearest-site decoding. For $`B`$-bit integer weights, distinct normalized means differ by at least $`2^{-O(B+\log|Y|+\log m)}`$, so dyadic cuts strictly between adjacent means keep all affine coefficients at $`O(B+\log|Y|+\log m)`$ bits. ◻

</div>

<div id="thm:interval-cert" class="theorem">

**Theorem 12** (Interval certificate theorem; Lean: `Segment.interval`, `Cuts.sound`). *Let $`P_1,\dots,P_m\subseteq\Delta_Y`$ be arbitrary nonempty convex sets of laws with constant nonempty masks $`M_1,\dots,M_m\subseteq A`$. A scalar convex calibration exists if and only if there exist $`1\le h\le m`$ sites, labels $`a_1,\dots,a_h\in A`$, coordinatewise nondecreasing slope vectors $`s_1\le\dots\le s_{h-1}\in\mathbb{R}^Y`$, and integer intervals $`[l_i,r_i]\subseteq[1,h]`$ ($`1\le i\le m`$) such that for every $`i`$ and every $`p\in P_i`$:
``` math
\label{eq:interval-cert}
a_k\in M_i \quad (l_i\le k\le r_i), \qquad p\cdot s_{l_i-1} < 0 \quad (l_i>1), \qquad p\cdot s_{r_i} > 0 \quad (r_i<h).
```
Moreover, when $`h>1`$, at most $`h\le m`$ affine pieces per outcome suffice.*

</div>

<div class="proof">

*Proof.* *Necessity.* For each $`i`$ and $`p\in P_i`$, let $`G_{ip} = \{u\in\mathbb{R} : R_p(u) < b_{ip}\}`$, a nonempty open interval. Set $`J_i = \bigcup_{p\in P_i} G_{ip}`$. We prove $`J_i`$ is connected (an open interval in $`\mathbb{R}`$, possibly unbounded; `Segment.interval`): suppose $`x < t < z`$ with $`x\in G_{ip}`$, $`z\in G_{iq}`$, and $`t\notin J_i`$. Choose supporting slopes $`s_y\in\partial L_y(t)`$ for each $`y\in Y`$. Then
``` math
R_p(t) > R_p(x) \ge R_p(t) + (p\cdot s)(x-t), \qquad R_q(t) > R_q(z) \ge R_q(t) + (q\cdot s)(z-t),
```
forcing $`p\cdot s > 0 > q\cdot s`$. A convex combination $`p' = (1-\lambda)p + \lambda q \in P_i`$ satisfies $`p'\cdot s = 0`$, making $`t`$ a global minimizer of $`R_{p'}`$ and hence $`t\in G_{ip'}\subseteq J_i`$, a contradiction. (This holds even for discontinuously chosen $`b_{ip}`$ and unattained infima.)

Sort the distinct right endpoints $`t_1 < \dots < t_h \le +\infty`$ of $`J_1,\dots,J_m`$. For each $`k<h`$, $`t_k`$ is finite; choose supporting slopes $`s_k(y)\in\partial L_y(t_k)`$. Convexity support inequalities in both directions yield $`s_1 \le \dots \le s_{h-1}`$ coordinatewise. Set $`r_i`$ to the index with $`\sup J_i = t_{r_i}`$ and $`l_i`$ to the least $`k`$ with $`t_k > \inf J_i`$. For each $`k\in[1,h]`$, every $`J_i`$ with $`l_i\le k\le r_i`$ contains $`(t_k-\delta, t_k)`$ for small $`\delta>0`$ (or $`(M,+\infty)`$ if $`t_k=+\infty`$); taking $`a_k = f(u_k)`$ at a common point $`u_k`$ satisfies $`a_k\in M_i`$. Because $`t_{l_i-1}\le\inf J_i`$ and $`t_{r_i}=\sup J_i`$ lie outside $`J_i`$, the support inequalities give $`p\cdot s_{l_i-1} < 0`$ (when $`l_i>1`$) and $`p\cdot s_{r_i} > 0`$ (when $`r_i<h`$) for every $`p\in P_i`$.

*Sufficiency (`Cuts.sound`).* Place sites at $`1,\dots,h`$, interpolate continuously with slopes $`s_k`$ on $`(k,k+1)`$, and clip left and right tails to $`\min(0, s_1)`$ and $`\max(0, s_{h-1})`$ coordinatewise (adding outcome constants if nonnegativity is desired). By monotonicity of slopes, for $`p\in P_i`$ every minimizing site lies in $`[l_i, r_i]`$ and tails cannot lower risk past $`1`$ or $`h`$. Nearest-site rounding (clamped to $`[1,h]`$, ties broken downward) forces any wrong report to travel at least $`1/2`$ unit past $`l_i`$ or $`r_i`$, giving wrong-link gap at least half the minimum present strict magnitude $`\min(|p\cdot s_{l_i-1}|, |p\cdot s_{r_i}|)/2`$. For $`h>1`$, every outcome $`y`$ agrees with either the left tail (if $`s_1(y)\le 0`$) or the right tail (if $`s_1(y)>0`$, hence $`s_{h-1}(y)>0`$), so at most $`h`$ pieces occur per outcome. ◻

</div>

## NP-Completeness on Binary Faces and Full-Simplex H-Polytopes

<div id="thm:binary-faces" class="theorem">

**Theorem 13** (Binary-face NP-completeness; Lean: `Faces`, `Order`, `Detour`, `Dimension`). *Deciding $`c\le 1`$ is $`\mathrm{NP}`$-complete for a list of relatively open rational polytopes with constant masks, and remains $`\mathrm{NP}`$-complete even for a **single loss matrix with entries in $`\{0, 1/2, 1\}`$** promised on a union of listed closed binary faces (edges $`[e_x, e_z]`$). On the hard instances, $`c\in\{1,2\}`$.*

</div>

<div class="proof">

*Proof.* *Membership in $`\mathrm{NP}`$.* For $`P_i = \operatorname{relint}\operatorname{conv} V_i`$, an affine functional $`p\mapsto p\cdot s`$ is strictly positive on $`P_i`$ iff it is nonnegative on every vertex in $`V_i`$ and strictly positive at the vertex average (which is relatively interior). Guessing the discrete data $`(h, a_k, l_i, r_i)`$ in Theorem 12, scaling the finitely many strict vertex-average inequalities to $`\ge 1`$, and solving the resulting rational LP gives a polynomial-size rational certificate. For a matrix on closed binary edges, restricting each row to an edge produces affine functions on $`[0,1]`$; sorting all pairwise intersections splits each edge into polynomially many constant-mask breakpoints and open intervals.

*Hardness.* Reduce from Non-Betweenness on triples $`(x,b,z)`$ of distinct labels from $`A`$ ($`|A|\ge 3`$). Create one anchor outcome per label $`a\in A`$ and two fresh outcomes $`(j,0),(j,1)`$ per triple $`j=(x,b,z)`$, owned by $`x`$ and $`z`$ respectively. Actions are $`A\cup\{\bot\}`$. On anchor $`a`$, action $`a`$ costs $`0`$ and every other action costs $`1`$. On triple outcome $`(j,0)`$ owned by $`x`$, action $`x`$ costs $`0`$, actions $`z`$ and $`b`$ cost $`1`$, and every other action (including $`\bot`$) costs $`1/2`$; on $`(j,1)`$ swap $`x`$ and $`z`$. Promise all pure outcomes plus two families of closed edges: (1) connect each triple outcome to its owner’s anchor (unique Bayes winner is the owner throughout); (2) connect $`(j,0)`$ and $`(j,1)`$ (off the midpoint the majority owner wins uniquely; at the midpoint every action except $`b`$ wins).

*Scalar iff (`Order.extract`, `Dimension.scalar_iff`).* Given a scalar calibration $`(L,f)`$, pick one good report $`u_y`$ for each pure outcome $`y`$. Distinct owners have distinct marks. If anchor $`b`$’s mark lies between the marks of endpoints of a promised edge that excludes $`b`$ throughout, the crossing-support lemma (`Segment.crossing`) produces a mixture on that edge minimized at $`u_b`$, contradicting calibration. Along same-owner edges, no other anchor can be crossed, so the triple-outcome marks stay on the same side of every other anchor as their owners’ anchors. Thus sorting the anchor marks yields a total order solving Non-Betweenness. Conversely, given a feasible integer ranking $`r_a`$, setting $`L_y(u) = |u - r_{\mathrm{owner}(y)}|`$ with nearest-rank decoding gives wrong-link gap $`(2t-1)/2`$ for majority weight $`t>1/2`$ and gap $`\ge 1/2`$ at every triple midpoint. Nonempty triple lists exclude $`c=0`$ (`Dimension.not_zero`).

*Planar upper bound (`Dimension.planar`).* Number labels $`1,\dots,n`$ ($`n\ge 3`$), place vertices $`v_i = (i, i^2)\in\mathbb{R}^2`$, and define the polyhedral norm $`N(w) = \sum_{s=3}^{2n-1} |w_2 - s w_1|`$ and $`L_y(u) = N(u - v_{\mathrm{owner}(y)})`$. Consecutive slopes make $`N`$ a norm with $`N(w)\ge |w_1|`$ and $`\min_{i\ne j} N(v_i-v_j) \ge 1`$. Decode label $`i`$ if $`N(u-v_i) < 1/4`$, else $`\bot`$. Majority edges ($`t>1/2`$) have gap $`(2t-1)/4`$; same-owner mixtures have gap $`1/4`$; at equal weights on $`x,z`$, the summand $`s=x+z`$ vanishes on $`v_z-v_x`$ and adds $`|(b-x)(b-z)|\ge 1`$ at $`v_b`$, leaving excess $`>3/4`$ on the radius-$`1/4`$ ball around $`v_b`$. Hence $`c\in\{1,2\}`$ unconditionally, using at most $`2(2n-3)`$ affine regions per section. ◻

</div>

<div id="thm:scalar-full" class="theorem">

**Theorem 14** (Scalar full-simplex H-polytopes; Lean: `Simplex`, `Full.scalar_iff`, `Full.planar`). *Deciding $`c(\Delta_Y,\Gamma)\le 1`$ when each action $`a\in A`$ is specified by a closed rational H-polytope $`C_a\subseteq\Delta_Y`$ of weak linear inequalities is $`\mathrm{NP}`$-complete, even with $`|Y|=|A|`$, a private strictly winning neighborhood for every action, logarithmic bit-size coefficients, and $`c\in\{1,2\}`$.*

</div>

<div class="proof">

*Proof.* *Membership in $`\mathrm{NP}`$.* For each defining inequality $`h(p)\le 0`$ of $`C_a`$, create a record on the strict violation region $`P = \{p\in\Delta_Y : h(p) > 0\}`$ with mask $`A\setminus\{a\}`$, omitting empty regions (detected by LP). The combined records enforce $`\Gamma(p)`$ at every covered law, while uncovered laws allow every action (handled automatically by bounded-below sections from Theorem 12). To test $`p\cdot s > 0`$ on $`P = \{p\in\Delta_Y : h(p) > 0\}`$ linearly in the *unknown* slope vector $`s`$ without enumerating vertices, write $`h_y = h(e_y)`$. We claim $`p\cdot s > 0`$ on nonempty $`P`$ iff there exists $`\lambda > 0`$ with $`s_y \ge \lambda h_y`$ for all $`y\in Y`$: sufficiency is immediate; for necessity, positive $`h_y`$ force $`s_y > 0`$, zero $`h_y`$ force $`s_y\ge 0`$ by continuity, and any pair $`h_z < 0 < h_y`$ satisfies $`s_z/h_z \le s_y/h_y`$ by continuity at the $`h=0`$ mixture of $`e_z`$ and $`e_y`$, so any $`\lambda\in[\max_{h_z<0} s_z/h_z, \min_{h_y>0} s_y/h_y]`$ with $`\lambda>0`$ works. Scaling $`\lambda\ge 1`$ yields a polynomial-size rational LP certificate.

*Hardness and $`\{1,2\}`$ gap.* Given $`m`$ Non-Betweenness triples $`(x,b,z)`$ on distinct items, add a default item $`*`$ to form $`A`$ ($`N=|A|`$) and set $`Y=A`$ and $`H = 8(m+1)(N+1)^2`$. Define $`C_a`$ by
``` math
p_x \le H(1-p_x)\quad (x\ne a), \qquad p_x + p_z \le H(1-p_x-p_z)\quad \text{for every triple }(x,a,z).
```
Pure law $`e_a`$ uniquely allows $`a`$ (and in fact throughout a relative neighborhood of $`e_a`$), and every triple $`(x,b,z)`$ forbids $`b`$ on the entire edge $`[e_x,e_z]`$. As in Theorem 13, a scalar calibration extracts a feasible Non-Betweenness order (`Simplex.extract`). Conversely, any metric-like convex distance $`D`$ and sites $`v_a`$ with $`2\le D(v_a,v_b)\le H`$ ($`a\ne b`$) and the detour inequality $`D(v_x,v_z) + 4 \le D(v_x,v_b) + D(v_b,v_z)`$ for every triple calibrates all of $`\Delta_A`$ via $`L_a(u) = D(v_a,u)`$ and radius-$`1`$ decoding to sites (else $`*`$) (`Simplex.sound`): a violated single-outcome constraint gives excess at least $`p_x - H(1-p_x) > 0`$, and a violated triple constraint at $`u`$ with $`D(v_b,u)<1`$ forces $`D(v_x,u)+D(v_z,u) \ge D(v_x,v_z)+2`$ and excess at least $`p_x+p_z - H(1-p_x-p_z) > 0`$. Doubling integer ranks of a feasible order realizes this in $`\mathbb{R}^1`$ (`Full.scalar`), while placing $`v_i = (2i, 2i^2)`$ in $`\mathbb{R}^2`$ with $`D(u,v) = |w_1| + \sum_{(x,b,z)} |w_2 - (x+z)w_1|`$ ($`w=u-v`$) realizes it unconditionally in $`\mathbb{R}^2`$ (`Full.planar`). ◻

</div>

## Exact Scalar Piece Budgets and Tight Bit Growth on the Full Simplex

Now consider a single loss matrix $`\ell\in\mathbb{Q}^{A\times Y}`$ tested on the *entire* simplex $`\Delta_Y`$. Remove duplicate rows and call a row *essential* if it wins strictly at some strictly positive law $`p\in\Delta_Y^\circ`$ (detectable by LP). By Finocchiaro, Frongillo, and Waggoner (2020, Proposition 10 and Theorems 11–12), $`c(\Delta_Y,\Gamma_\ell)\le 1`$ iff either one essential row suffices ($`c=0`$) or the $`m\ge 2`$ essential rows $`\ell_1,\dots,\ell_m`$ form a path in the adjacency graph of their interior decision cells (decidable in $`\mathrm{P}`$). Let $`v_i = \ell_{i+1}-\ell_i`$ ($`1\le i < m`$); each $`v_i`$ has both positive and negative coordinates, and the adjacent-ratio intervals
``` math
\label{eq:ratio-interval}
D_i = \{q > 0 : v_i \le q v_{i+1}\text{ coordinatewise}\} = [L_i, U_i] \qquad (1\le i < m-1)
```
are nonempty compact intervals with $`0 < L_i \le U_i < \infty`$, where $`L_i = \max_{v_i(y),v_{i+1}(y)>0} v_i(y)/v_{i+1}(y)`$ and $`U_i = \min_{v_i(y),v_{i+1}(y)<0} v_i(y)/v_{i+1}(y)`$.

<div id="lem:compression" class="lemma">

**Lemma 15** (Compression lemma for scalar polyhedral calibrations). *Let $`\ell\in\mathbb{R}^{A\times Y}`$ have $`m\ge 2`$ essential rows forming a scalar path $`\ell_1,\dots,\ell_m`$. For **every** calibrated scalar polyhedral surrogate $`(L,f)`$ on $`\Delta_Y`$—even one that does not embed $`\ell`$ and changes the Bayes risk—after possibly reflecting $`u\mapsto -u`$, the ordered list of common slope vectors of $`L`$ contains $`\alpha_1 v_1, \dots, \alpha_{m-1} v_{m-1}`$ in order for some positive scalars $`\alpha_i > 0`$ satisfying $`\alpha_{i+1}/\alpha_i \in D_i`$ ($`1\le i < m-1`$).*

</div>

<div class="proof">

*Proof.* Refine all $`n`$ sections $`L_y`$ by the union of their breakpoints; the resulting common slope vectors $`s^{(1)}\le\dots\le s^{(K)}\in\mathbb{R}^Y`$ are coordinatewise nondecreasing, with $`s^{(1)}\le 0`$ and $`s^{(K)}\ge 0`$ by boundedness at pure laws, and no $`s^{(k)}=0`$ (a zero slope would give a report simultaneously optimal at every law, contradicting $`m\ge 2`$ essential winners). At the interior wall $`p\cdot v_i = 0`$ separating essential chambers $`i`$ and $`i+1`$, rows $`\ell_i`$ and $`\ell_{i+1}`$ strictly beat all other essential rows on a relatively open patch $`W_i\subseteq \{p\in\Delta_Y^\circ : p\cdot v_i = 0\}`$ (a third incident essential row would form a triangle, impossible on a path). If every common slope $`s^{(k)}`$ satisfied $`p\cdot s^{(k)}\ne 0`$ at some $`p\in W_i`$, then $`R_p`$ would have a unique minimizing breakpoint persisting on a neighborhood of $`p`$, forcing the same linked action on generic laws on both sides of $`W_i`$, a contradiction. Therefore $`W_i`$ is covered by finitely many hyperplanes $`\{p\cdot s^{(k)}=0\}`$; by Baire/measure on the open cone generated by $`W_i`$ in $`v_i^\perp`$, one hyperplane must contain $`v_i^\perp`$, so some nonzero $`s^{(k_i)}`$ is a nonzero scalar multiple $`\alpha_i v_i`$ of $`v_i`$.

To verify common orientation and order, take any positive stitching $`w_i = \beta_i v_i`$ from Finocchiaro, Frongillo, and Waggoner (2020). At a generic law in essential chamber $`j`$, monotonicity and strict optimality give $`p\cdot v_i < 0`$ for $`i<j`$ and $`p\cdot v_i > 0`$ for $`i\ge j`$. If $`\alpha_i > 0 > \alpha_{i'}`$ had opposite signs, then $`p\cdot(\alpha_i v_i)`$ and $`p\cdot(\alpha_{i'} v_{i'})`$ would compare one way in chamber $`1`$ and the opposite way in chamber $`m`$, contradicting coordinatewise comparability of $`s^{(k_i)}`$ and $`s^{(k_{i'})}`$. Reflecting $`u\mapsto -u`$ if needed makes every $`\alpha_i > 0`$. For $`i < i'`$, at a generic law in chamber $`i+1`$ we have $`p\cdot(\alpha_i v_i) < 0 < p\cdot(\alpha_{i'} v_{i'})`$, forcing $`k_i < k_{i'}`$ and hence $`\alpha_i v_i \le \alpha_{i+1} v_{i+1}`$, i.e., $`\alpha_{i+1}/\alpha_i \in D_i`$. ◻

</div>

<div id="thm:scalar-budgets" class="theorem">

**Theorem 16** (Exact attainable piece budgets, sum vs. peak complexity, and tight bit growth; Lean: `Cuts`, `Peak`, `Precision`). *Let $`\ell\in\mathbb{Q}^{A\times Y}`$ have $`n=|Y|`$ outcomes and $`m\ge 2`$ essential rows forming a scalar path with differences $`v_i=\ell_{i+1}-\ell_i`$ and ratio intervals $`D_i`$.*

1.  ***Exact budget characterization.** A per-outcome piece-budget vector $`(B_y)_{y\in Y}`$ is achievable by a calibrated scalar polyhedral surrogate on $`\Delta_Y`$ iff there exist ratios $`q_i\in D_i`$ ($`1\le i\le m-2`$) such that $`C_y(q)\le B_y`$ for every $`y\in Y`$, where
    ``` math
    \label{eq:budget}
      C_y(q) = 1 + [v_1(y)>0] + [v_{m-1}(y)<0] + \sum_{i=1}^{m-2} [v_i(y) < q_i v_{i+1}(y)].
    ```*

2.  ***Total pieces (polynomial).** Minimizing $`\sum_{y\in Y} C_y(q)`$ decouples across $`i`$ and is solved in polynomial time by choosing the endpoint $`q_i\in\{L_i, U_i\}`$ maximizing the number of coordinate equalities $`v_i(y)=q_i v_{i+1}(y)`$. The worst-case total is $`(n-1)m+2`$ (sharp for $`n\ge 3`$ and $`n=2`$), and the worst-case peak is $`m`$ for $`n\ge 3`$ and $`1+\lceil m/2\rceil`$ for $`n=2`$ (both sharp).*

3.  ***Peak pieces ($`\mathrm{NP}`$-complete;** Lean: `Peak.peak_iff`**).** Deciding whether $`\max_{y\in Y} C_y(q) \le m-1`$ is $`\mathrm{NP}`$-complete, even when the ordered path and a scalar feasibility witness are given as input.*

4.  ***Tight rational bit growth ($`\Theta(mB)`$;** Lean: `Precision.bits`**).** For $`B`$-bit rational entries with $`B\gtrsim\log m`$, every feasible piece budget is realized with rational coefficient height $`O(mB)`$. Conversely, on a fixed four-outcome ($`n=4`$) family of $`B`$-bit scalar-path matrices, **every** calibrated rational scalar polyhedral surrogate—without any piece budget—has rational slope height $`\Omega(mB)`$.*

</div>

<div class="proof">

*Proof.* *(1) Budget characterization.* Necessity follows directly from Lemma 15: any sequence of nondecreasing slopes containing $`\alpha_1 v_1,\dots,\alpha_{m-1}v_{m-1}`$ plus nonpositive left and nonnegative right tails must have at least $`C_y(q)`$ distinct slopes in coordinate $`y`$ (`Peak.line_count`). Sufficiency places unit sites $`1,\dots,m`$, sets $`\alpha_1=1`$, $`\alpha_{i+1}=q_i\alpha_i`$, uses slopes $`\alpha_i v_i`$ on $`(i,i+1)`$ with clipped tails, and rounds to nearest site (`Cuts.sound`): at any $`p\in\Delta_Y`$, the signs of $`(p\cdot v_i)_{i=1}^{m-1}`$ form a block of negatives, then zeros, then positives, so the minimizing sites are precisely the Bayes-optimal essential rows and exactly $`C_y(q)`$ distinct slopes appear on outcome $`y`$.

*(2) Sum optimum and sharp worst cases.* Each summand in $`\sum_y C_y(q)`$ depends only on $`q_i\in[L_i,U_i]`$, and equalities occur only at endpoints $`L_i`$ (positive-positive) or $`U_i`$ (negative-negative), or both if $`L_i=U_i`$. Counting $`n`$ base pieces, at most $`n`$ tail changes (each outcome contributes at most one of $`[v_1(y)>0]`$ or $`[v_{m-1}(y)<0]`$ unless sign changes from negative to positive, in which case both tail indicators are $`0`$), and at most $`n-1`$ strict changes per interior transition (at least one coordinate ties at an endpoint) yields $`\sum_y C_y(q)\le (n-1)m+2`$. Sharpness for $`n\ge 3`$: set $`v_i(1)=1`$, $`v_i(n)=-2^{m-i}`$, and $`v_i(y)=i+1`$ for $`2\le y\le n-1`$; then $`D_i=[1,2]`$ with one equality at each endpoint and strictly increasing middle coordinates, and all rows are essential along the segment from $`e_1`$ to $`e_n`$. For $`n=2`$, alternating $`q_i=L_i`$ and $`q_i=U_i`$ gives peak $`1+\lceil m/2\rceil`$.

*(3) Peak $`\mathrm{NP}`$-completeness.* Moving any interior $`q_i\in(L_i,U_i)`$ to an endpoint never loses an equality, giving $`\mathrm{NP}`$ membership. For hardness, reduce from $`3`$-uniform hypergraph two-colorability (Lovász, 1973; Duraj, Gutowski, and Kozik, 2018) on $`t`$ non-isolated vertices and nonempty edge set $`E`$. Set $`m=t+2`$ and create two outcomes $`+e, -e`$ per edge $`e\in E`$. Start $`v_1(+e)=1`$, $`v_1(-e)=-4^t`$, and at transition $`i\in\{1,\dots,t\}`$ define ratios
``` math
\frac{v_i(+e)}{v_{i+1}(+e)} = \begin{cases} 1 & i\in e,\\ 1/2 & i\notin e,\end{cases}
\qquad
\frac{v_i(-e)}{v_{i+1}(-e)} = \begin{cases} 2 & i\in e,\\ 4 & i\notin e.\end{cases}
```
All cumulative matrix entries are $`O(t+\log t)`$-bit integers after column shifts, raw slopes increase coordinatewise, all rows are essential, and $`D_i=[1,2]`$ (`Peak.box`). Section $`+e`$ (resp. $`-e`$) saves a piece below $`m`$ iff some incident $`i\in e`$ has $`q_i=1`$ (resp. $`q_i=2`$). Thus $`\max_y C_y(q)\le m-1`$ iff $`e\mapsto\{q_i : i\in e\}`$ avoids monochromatic $`\{1\}`$ and $`\{2\}`$ on every edge, i.e., proper two-colorability (`Peak.peak_iff`).

*(4) Tight $`\Theta(mB)`$ bit growth.* Each $`v_i`$ and endpoint of $`D_i`$ has $`O(B)`$ bits; taking $`\alpha_i`$ as products of at most $`m-2`$ ratios keeps all unit-site slopes, intercepts, and nonnegative shifts at $`O(mB)`$ bits. For the lower bound on $`n=4`$ outcomes indexed by sign and parity $`(+0,+1,-0,-1)`$, let $`Q=2^b\ge 4m`$ and $`q=(Q+1)/Q`$. For $`1\le i < m`$ and parity $`a\in\{0,1\}`$, let $`k`$ be the largest integer $`\le i`$ of parity $`a`$, and set
``` math
v_i(+a) = \begin{cases} Q+1 & i=k,\\ Q & i=k+1,\end{cases}
\qquad
v_i(-a) = -(2m-k)\, v_i(+a).
```
At transition $`i`$, the two coordinates of parity $`i\bmod 2`$ force $`D_i=\{q\}`$ (`Precision.force`), while the opposite-parity pair satisfies strict inequalities since $`(2m-i-1)(q^2-1)<2`$ (`Precision.strict`). All $`m`$ rows are essential (along mixtures of the uniform positive pair and uniform negative pair, expected scaled slopes strictly increase and cross zero in order), and the shifted cumulative matrix has entry height $`B = b + O(\log m)`$. By Lemma 15, $`\alpha_{m-1}/\alpha_1 = q^{m-2}`$ (`Precision.chain`), whose reduced denominator is $`Q^{m-2}`$. At every wall one positive coordinate equals $`Q`$; comparing those two actual slopes at walls $`1`$ and $`m-1`$ gives ratio exactly $`q^{m-2}`$. If every rational slope has height at most $`H`$, the reduced denominator of a quotient of two slopes is strictly below $`2^{2H}`$, forcing $`2H > b(m-2)`$ and hence $`H = \Omega(mB)`$ (`Precision.obstruction`, `Precision.bits`). ◻

</div>

## An Exponential Dimension–Piece Tradeoff on a Succinct Task

<div id="prop:tradeoff" class="proposition">

**Proposition 17** (Exponential dimension–piece tradeoff; Lean: `Breaks.bits`). *For every $`k\ge 1`$, there exists a task on $`2k+1`$ outcomes (an anchor and $`(i,b)`$ for $`0\le i<k`$, $`b\in\{0,1\}`$) with $`2^k`$ promised laws $`p_x`$ ($`x\in\{0,1\}^k`$, uniform weight $`1/(k+1)`$ on the anchor and each $`(i,x_i)`$) and bit-mismatch loss (unique optimum $`x`$ at $`p_x`$) such that:*

1.  *In dimension $`k`$, a polyhedral surrogate ($`0`$ on the anchor, $`|u_i-b|`$ on $`(i,b)`$, threshold $`1/2`$) uses $`2`$ pieces per non-anchor outcome ($`4k+1`$ total) with gap $`1/(2(k+1))`$.*

2.  *In minimum dimension $`1`$, **every** calibrated polyhedral surrogate uses at least $`2^k + 2k + 1`$ total pieces, peak at least $`1 + \lceil 2^k/(2k+1)\rceil`$ pieces on some outcome, and rational slope height $`\Omega(k)`$.*

3.  *A matching scalar polyhedral surrogate uses $`2^k`$ anchor pieces, $`2`$ pieces per $`(i,1)`$, $`1`$ piece per $`(i,0)`$, and $`O(k)`$-bit coefficients.*

</div>

<div class="proof">

*Proof.* A bounded-below nonconstant scalar polyhedral risk attains its minimum at a common breakpoint (`Breaks.reachable`); a constant risk would share one linked action across all $`2^k`$ laws, impossible. With $`C_y`$ pieces on outcome $`y`$, there are at most $`\sum_y (C_y-1)`$ common breakpoints, so $`2^k`$ distinct unique optimal actions force $`\sum_y (C_y-1) \ge 2^k`$, giving $`\sum_y C_y \ge 2^k + 2k + 1`$ and peak $`\ge 1 + \lceil 2^k/(2k+1)\rceil`$ (`Breaks.count`, `Breaks.bits`). Since height-$`H`$ rationals supply at most $`2^{2H+2}`$ distinct slopes, peak growth forces $`H=\Omega(k)`$. Conversely, placing unit sites $`j=0,\dots,2^k-1`$ with anchor slope $`2j+1`$, bit-$`1`$ slope $`-2^{i+1}`$, and bit-$`0`$ slope $`0`$ on $`(j,j+1)`$ (clipped tails) yields expected slope $`(2j+1-2\operatorname{val}(x))/(k+1)`$ and wrong-link gap $`1/(2(k+1))`$ with $`O(k)`$-bit coefficients. Note this tradeoff is specific to polyhedral surrogates: squared error for a scalar mean remains smooth and single-piece. ◻

</div>

# Exact Certificate Synthesis, Verification, and Empirical Replay

To turn the structural characterizations into an auditable artifact, we implement an exact C++20/GMP synthesizer (`synth.hpp`), independent mathematical verifier and loss evaluator (`cert.hpp`), command-line driver (`synth.cpp`), and test/benchmark suite (`bench.cpp`). All arithmetic is exact arbitrary-precision integer and rational arithmetic (`mpz_class`, `mpq_class`). Any parse error, empty mask, incompatible duplicate law, failed verification check, or unsupported full-simplex matrix terminates with a diagnostic and nonzero exit code.

## Input Domains and Certificate Formats

The tool accepts two input formats:

- `table m n A`: $`m`$ rows of $`n`$ nonnegative integer weights (with positive row sum) and a length-$`A`$ bitmask of allowed actions. The solver is **complete** on all finite tables, including duplicate laws.

- `matrix A n`: $`A`$ rows of $`n`$ rational costs over the full simplex $`\Delta_n`$. The solver handles constants, **all scalar paths**, diagonal discounts, low-cost rejection ($`0<c<1/2`$), all matrices with affine difference rank at most $`2`$, and higher-rank matrices when its positive all-action tie solver succeeds. Unhandled higher-rank full-simplex matrices fail loudly with `unsupported full simplex` (distinct from an infeasibility proof).

No search for an ordering on arbitrary promised edge lists is implemented; binary-face NP-completeness (Theorem 13) is a theoretical complexity result.

Each synthesized witness belongs to one of six independently verifiable formats:

1.  `constant a` ($`d=0`$): verified by a universal allowed-action or column-minimum test. Every non-constant certificate explicitly verifies that no universal action exists.

2.  `packed h` ($`d=1`$, finite tables): lists $`h`$ action labels, $`n`$ integer features $`g_y`$, and $`h-1`$ strictly increasing rational cuts $`t_0<\dots<t_{h-2}`$. The generator chooses mixed-radix weights $`g_y = (1+W^2)^y`$ where $`W`$ is the maximum row weight sum: if two normalized laws share the same $`g`$-mean, clearing denominators produces a zero radix combination with signed coefficients of magnitude $`\le W^2`$, forcing identical normalized laws. Sorting via exact integer cross-multiplication, coalescing duplicate laws (failing on disjoint masks), greedily merging maximal consecutive runs with nonempty mask intersection, and cutting at midpoints minimizes the run count for that fixed order. The verifier checks cut monotonicity, strict interiority, and action membership at every input law, certifying a uniform wrong-link gap $`\min_i \operatorname{dist}(z_i, \{t_k\})/2`$ without depending on how $`g`$ was found.

3.  `path h` ($`d=1`$, full-simplex matrices): lists $`h`$ distinct action indices $`a_0,\dots,a_{h-1}`$ and $`h-1`$ positive rational scales $`\alpha_0,\dots,\alpha_{h-2}`$ with slopes $`s_k = \alpha_k(\ell_{a_{k+1}} - \ell_{a_k})`$. The verifier checks mixed signs, coordinatewise monotonicity $`s_0\le\dots\le s_{h-2}`$, and that every omitted row dominates some point of a retained segment $`[\ell_{a_k},\ell_{a_{k+1}}]`$ (a rational interval test). The generator selects $`\alpha_k`$ minimizing total affine pieces via Theorem 16(2).

4.  `squares d` ($`1\le d < n`$, full-simplex matrices): lists $`d`$ feature rows $`H\in\mathbb{Q}^{d\times n}`$, $`A`$ affine score rows $`(b_a, c_a)\in\mathbb{Q}^{d+1}`$, and either a positive all-action tie $`p^*\in\Delta_n^\circ`$ (`tie`) or `nonpath` (requiring $`d=2`$ and verifying absence of a scalar path). The verifier checks $`\ell_a(y)-\ell_0(y) = b_a + c_a\cdot H_{:y}`$ exactly, and for `tie` independently eliminates the original loss differences to verify rank $`d`$ on the unit-mass tangent space (applying Ramaswamy and Agarwal, 2016, Theorem 16). The surrogate is $`L_y(u) = \|u - H_{:y}\|_2^2`$ with $`\arg\min_a (b_a + c_a\cdot u)`$ decoding and pointwise wrong-link excess bound $`\min_{j: \Delta_j>0,\ c_j\ne c_a} \Delta_j^2 / \|c_j - c_a\|_2^2`$ by Cauchy–Schwarz.

5.  `diagonal` ($`d=n-1`$, full-simplex matrices): verifies $`A=n\ge 2`$ and $`\ell_a(y) = b_y - w_y\mathbf{1}_{a=y}`$ with $`w_y > 0`$, using squared loss on the first $`n-1`$ indicator coordinates and decoding $`\arg\max_y w_y u_y`$ (with $`u_{n-1}=1-\sum_{y<n-1} u_y`$). Inverse-discount masses $`p_y\propto 1/w_y`$ form a positive tie of rank $`n-1`$; recognizing this identity replaces $`O(n^3)`$ Gaussian elimination with an $`O(n^2)`$ scan and shrinks the witness for $`100`$-way classification from $`73{,}251`$ bytes to $`9`$ bytes.

6.  `chow c` ($`d=2`$, full-simplex rejection): verifies $`n\ge 3`$, zero-one rows $`0,\dots,n-1`$, and constant abstention row $`c\in(0,1/2)`$. Uses the Cao, Bao, and An (2026, Eq. (5)) surrogate with fixed $`\lambda = 2/(1-2c)`$:
    ``` math
    L_y(\theta, r) = \lambda|\theta - y| + r + c^{-1}(|\theta-y| - r)_+,
    ```
    decoding class $`j`$ if $`|\theta-j|<1/4`$ and $`r<1/4`$, else rejecting. For a wrongly accepted class $`j`$ with $`p_j < 1-c`$, raising $`r`$ by $`1/2`$ lowers risk by at least $`(1-c-p_j)/(2c)`$. For $`p_j > 1-c`$, writing $`t = |\theta-j|`$ and $`A(\theta,r) = \sum_y p_y(r + c^{-1}(|\theta-y|-r)_+)`$, triangle inequality gives $`A(\theta,r)\ge A(j,r+t) - t`$ and $`A(j,s)-A(j,0)\ge ((p_j+c-1)/c)s_+`$, while the $`\lambda|\theta-y|`$ term contributes at least $`\lambda(2p_j-1)t \ge 2t`$; total excess over $`(j,0)`$ is at least $`t + ((p_j+c-1)/c)(r+t)_+`$, giving wrong-link gap at least $`\min(1, (p_j+c-1)/c)/4`$ even for negative radii $`r<0`$.

## Completeness of LP-Free Path Detection

A notable algorithmic feature of `synth.hpp` is that full-simplex scalar path detection is complete *without invoking a general LP solver*. Excluding constants, on any scalar path the first essential row $`\ell_1`$ wins strictly among essential rows at some pure outcome $`y_1`$ (any coordinate with $`v_1(y_1) > 0`$ has $`v_i(y_1) > 0`$ for all $`i`$), and $`\ell_m`$ wins strictly at some pure outcome $`y_m`$. For each non-constant column $`y`$, let $`g>0`$ be the smallest positive gap above the column minimum and $`B`$ the range of row sums; the strictly positive weight vector $`\mathbf{1} + (1 + B/g)e_y`$ preserves all strict victories at column $`y`$ while placing the witness inside $`\Delta_n^\circ`$. Along the interior segment between the witnesses for $`y_1`$ and $`y_m`$, the expected rescaled differences cross zero strictly in order at distinct instants (two consecutive rescaled differences cannot agree at a positive law without agreeing coordinatewise, which would eliminate the intervening row). Computing the lower envelope of all row lines on each of the at most $`\binom{n}{2}`$ witness pairs via a monotone stack visits every essential row on a positive-length interval in exact path order. Any redundant row lies in the convex hull of the essential rows plus $`\R_{\ge 0}^n`$; interpolating the retained rows at spacings $`1/\alpha_k`$ forms a coordinatewise convex polygonal chain, so Jensen’s inequality guarantees that every redundant row dominates some point on a retained segment. Thus the negative scalar test certifying `nonpath` at $`d=2`$ is exact.

## Benchmark Replay and Exact Verification Checks

Table 2 reports single-threaded exact replay measurements on an AMD EPYC 9965 (GCC 15.2.0, GMP, `-std=c++20 -O2 -Wall -Wextra -Wpedantic -Werror`), taking the median of nine in-memory calls per workload followed by textual certificate round-trip parsing and full verification. The two CIFAR-10H tables use the $`511{,}000`$ human annotations across $`10{,}000`$ test images from Peterson et al. (2019) (`cifar10h-counts.npy`, pinned public commit `389f22d9d300ec71a4c44735d46f550c94b957ab`, SHA-256 `9b36b4550349af56c79083356312eb4af856cc5fd3caf1f669d40b9d0bbb69ff`), with all tied modes allowed and abstention at cost $`1/4`$; note that these finite-table witnesses certify calibration strictly on the listed $`10{,}000`$ empirical vote laws (not out-of-list generalization).

<div id="tab:bench">

| **Workload** | **Actions** | **Outcomes** | **Laws** | **Min $`d`$** | **Solve / Check ($`\mu`$s)** | **Witness (B)** |
|:---|---:|---:|---:|---:|---:|---:|
| 10-way 0–1 (`diagonal`) | 10 | 10 | $`\Delta_{10}`$ | 9 | 0.32 / 0.31 | 9 |
| 100-way 0–1 (`diagonal`) | 100 | 100 | $`\Delta_{100}`$ | 99 | 31.22 / 30.26 | 9 |
| 10-way abstain, $`c=1/4`$ (`chow`) | 11 | 10 | $`\Delta_{10}`$ | 2 | 1.24 / 1.22 | 9 |
| 100-way abstain, $`c=1/4`$ (`chow`) | 101 | 100 | $`\Delta_{100}`$ | 2 | 100.08 / 100.75 | 9 |
| DCG, 5 items, reciprocal (`squares`) | 120 | 32 | $`\Delta_{32}`$ | 4 | 2,352.6 / 2,301.4 | 2,819 |
| MAP, 5 items (`squares`) | 120 | 32 | $`\Delta_{32}`$ | 13 | 4,306.3 / 4,742.1 | 7,981 |
| Forced precision, $`m=32`$, $`b=16`$ (`path`) | 32 | 4 | $`\Delta_4`$ | 1 | 185.8 / 31.7 | 4,666 |
| CIFAR-10H mode (`packed`, 1,016 sites) | 10 | 10 | 10,000 | 1 | 7,753.4 / 4,249.9 | 31,713 |
| CIFAR-10H abstain (`packed`, 1,064 sites) | 11 | 10 | 10,000 | 1 | 7,830.8 / 4,290.1 | 33,245 |

Exact C++20/GMP synthesis and verification replay (median of 9 runs, AMD EPYC 9965, GCC 15.2.0). Both CIFAR-10H tables certify raw wrong-link excess risk gap at least $`5{,}028{,}723/11{,}024`$ on the listed vote laws. The full benchmark suite passes $`17{,}678`$ exact checks with $`0`$ failures.

</div>

Across all workloads and regression tests, `./bench` executes **17,678 exact checks with zero failures**: score links at feature means, exact wrong-link excess bounds, all $`91`$ ternary distributions on the denominator-$`12`$ simplex grid crossed with $`169`$ two-dimensional rejection reports (covering all breakpoints, quarter-grid link boundaries, and negative radii) and $`21`$ scalar reports, textual certificate round trips, corrupted certificates (zero ratios, altered scores, altered ties, disturbed off-diagonal entries, altered rejection cost, altered cuts), incompatible and compatible duplicate laws, redundant rows, non-path rank-$`2`$ matrices, and the forced multiplicative precision chain ($`4097/4096`$ ratio at every wall).

# Formal Verification Map, Limitations, and Open Problems

The Lean 4.33.0 formalization compiles under `--trust=0 -DwarningAsError=true` via `./run.sh`, auditing all 17 `ScalarDesign` modules (353 declarations, 222 theorems; axioms `[Quot.sound, Classical.choice, propext]`) alongside their 11 read-only dependencies in `ConvexReports`. Table 3 maps each Lean module to the results in Sections 3–5.

<div id="tab:lean">

| **Module** | **Key theorems** | **Formalized content** |
|:---|:---|:---|
| `Center` | `iff_avoids`, `bilinear` | Calibration iff linear avoidance ($`Fp\notin FS`$); strict bilinear characterization (2) |
| `Sign` | `reduction`, `positive`, `eq_mass` | Positive $`\{1,2,3\}`$-mass sign-gadget equivalence with oriented hyperplanes in every $`d`$ |
| `Trim` | `projected`, `small_reduction` | Carathéodory truncation to hulls of at most $`d+1`$ vertices |
| `Pieces` | `Chart.compress`, `Chart.extra` | Universal lower bound of $`n+r+1`$ total affine forms at minimum dimension $`r>0`$ |
| `Hinge` | `Design.convex`, `calibrates` | Simplex-facet loss (5), convexity, exact form count, and global wrong-link gap |
| `Transfer` | `extract`, `weighted`, `full`, `crossing` | Marker-cancellation lower bound, weighted quadratic upper principle, open full-simplex iff, combinatorial order extraction from crossing parities |
| `Segment` | `crossing`, `interval` | Scalar supporting slopes, forbidden-report crossing, connectedness of good sublevel unions |
| `Faces` | `glue_target`, `pair_target`, `meets_iff` | Explicit $`\{0,1/2,1\}`$ matrix, Bayes masks on all anchor and triple mixtures |
| `Order` | `extract`, `between_iff` | Scalar order extraction on binary edges; Betweenness/Non-Betweenness equivalence |
| `Detour` | `majority`, `midpoint`, `sound` | Generic metric-like detour code calibration on binary faces |
| `Dimension` | `scalar_iff`, `not_zero`, `planar` | Scalar iff, $`c\ne 0`$ on nonempty triple lists, unconditional $`2`$-D upper bound |
| `Simplex` | `extract`, `not_zero`, `sound` | Full-simplex H-polytope reduction, strict single/pair gap bounds |
| `Full` | `scalar_iff`, `planar` | Full-simplex H-polytope scalar equivalence and unconditional $`2`$-D construction |
| `Cuts` | `convex`, `pieces`, `sound` | Convex affine envelope, repeated-slope merging, clipped tails, strict wrong-link gap |
| `Breaks` | `reachable`, `count`, `bits` | Breakpoint lower bound from distinct unique actions; exponential $`2^k`$ lower bound |
| `Peak` | `line_count`, `box`, `peak_iff` | Exact slope-change piece count and equivalence of peak budget $`m-1`$ to hypergraph 2-coloring |
| `Precision` | `force`, `strict`, `chain`, `bits` | Forced parity ratio $`q`$, opposite-pair slack, iterated scale, coprime denominator $`\Omega(mB)`$ bound |

Lean 4.33.0 (`--trust=0 -DwarningAsError=true`) module coverage across all 17 modules of `ScalarDesign` (353 declarations, 222 theorems).

</div>

## Limitations and Open Problems

1.  **Unrestricted full-simplex loss matrices at $`d\ge 2`$ (open).** Deciding whether $`c(\Delta_Y, \Gamma_\ell)\le d`$ for an arbitrary rational loss matrix $`\ell\in\mathbb{Q}^{A\times Y}`$ at fixed thresholds $`d\ge 2`$ remains open. Neither our full-simplex relatively open binary regions (Theorem 9) nor our per-action closed H-polytopes (Theorem 10) enforce the coupled cross-row linear structure of matrix-trigger cells.

2.  **Arbitrary polytope promises.** Theorem 8 establishes $`\exists\mathbb{R}`$-completeness on the transferred simplex family when source arrays are given, and $`\exists\mathbb{R}`$-hardness for arbitrary unions of rational simplices under multiclass zero-one loss; membership in $`\exists\mathbb{R}`$ for arbitrary unions of general polytopes under arbitrary loss matrices remains open.

3.  **Rational precision vs. approximate or factored encodings.** The $`\Theta(mB)`$ (Theorem 16) and $`2^{\Theta(n)}`$ (Theorem 7) bit bounds govern explicit rational affine coefficients of exact calibrated polyhedral surrogates, not floating-point approximations within an additive tolerance or factored/implicit representations.

4.  **Solver coverage.** The C++20/GMP tool is complete on finite tables and all scalar full-simplex matrices, diagonal discounts, low-cost rejection, and rank-$`\le 2`$ full-simplex matrices, but intentionally refuses unsupported higher-rank full-simplex matrices without a positive tie witness rather than guessing.

# References

- Anonymous Authors. Ranking is not scoring: From a permutation space perspective. In *ICLR*, 2027 (openreview.net/forum?id=2J9If8LIY9).

- R. Basri, P. Felzenszwalb, R. Girshick, D. Jacobs, and A. Klivans. Visibility constraints on features of 3D objects. In *CVPR*, 2009.

- S. Basu, R. Pollack, and M.-F. Roy. *Algorithms in Real Algebraic Geometry*. Springer, 2nd ed., 2006.

- Y. Cao, H. Bao, and B. An. Toward minimal-dimensional convex calibrated surrogate losses for classification with rejection. In *NeurIPS*, 2026 (<https://www3.ntu.edu.sg/home/boan/papers/NeurIPS26_CwR.pdf>).

- L. Duraj, G. Gutowski, and J. Kozik. Chip games and paintability. In *ICALP*, LIPIcs 107:46:1–46:12, 2018 (<https://drops.dagstuhl.de/storage/00lipics/lipics-vol107-icalp2018/LIPIcs.ICALP.2018.46/LIPIcs.ICALP.2018.46.pdf>).

- Encyclopedia of Mathematics. Brouwer degree. <https://encyclopediaofmath.org/wiki/Brouwer_degree>.

- J. Finocchiaro, R. Frongillo, and B. Waggoner. Embedding dimension of polyhedral losses. In *COLT*, PMLR 125:1–28, 2020 (<https://proceedings.mlr.press/v125/finocchiaro20a/finocchiaro20a.pdf>).

- J. Finocchiaro, R. Frongillo, and B. Waggoner. An embedding framework for the design and analysis of consistent polyhedral surrogates. *Journal of Machine Learning Research*, 25:1–60, 2024 (<https://jmlr.org/papers/volume25/22-0743/22-0743.pdf>).

- W. Guttmann and M. Maucher. Variations on an ordering theme with constraints. In *IFIP TCS*, pp. 77–90, 2006 (<https://dl.ifip.org/db/conf/ifipTCS/ifipTCS2006/GuttmannM06.pdf>).

- R. J. Kang and T. Müller. Sphere and dot product representations of graphs. *Discrete & Computational Geometry*, 47(3):548–568, 2012 (<https://doi.org/10.1007/s00454-012-9394-8>).

- L. Lovász. Coverings and coloring of hypergraphs. In *Proceedings of the Fourth Southeastern Conference on Combinatorics, Graph Theory, and Computing*, Utilitas Mathematica, pp. 3–12, 1973.

- E. Nueve, B. Waggoner, D. Kimpara, and J. Finocchiaro. Trading off consistency and dimensionality of convex surrogates for multiclass classification. In *NeurIPS*, 2024 (<https://proceedings.neurips.cc/paper_files/paper/2024/file/ba9e6976157ee25a10c2e9d95102590f-Paper-Conference.pdf>).

- J. Opatrný. Total ordering problem. *SIAM Journal on Computing*, 8(1):111–114, 1979 (<https://doi.org/10.1137/0208008>).

- J. C. Peterson, R. M. Battleday, T. L. Griffiths, and O. Russakovsky. Human uncertainty makes classification more robust. In *ICCV*, 2019 (<https://arxiv.org/abs/1908.07086>; data at <https://github.com/jcpeterson/cifar-10h>).

- H. G. Ramaswamy and S. Agarwal. Convex calibration dimension for multiclass loss matrices. *Journal of Machine Learning Research*, 17(131):1–45, 2016 (<https://www.jmlr.org/papers/volume17/14-316/14-316.pdf>).

- M. Schaefer, J. Cardinal, and T. Miltzow. The existential theory of the reals as a complexity class: A compendium. arXiv:2407.18006, 2024 (<https://arxiv.org/abs/2407.18006>).

- Seinari Research. Exact prediction dimension of convex surrogates. Companion manuscript and Lean 4 library (`ConvexReports`), December 2026.

- P. J. Tanenbaum, M. T. Goodrich, and E. R. Scheinerman. Characterization and recognition of point-halfspace bitolerance orders. *Order*, 12:107–125, 1995.
