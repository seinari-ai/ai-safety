# Convex Calibration Thresholds in Neural Prediction Heads: Margin Bounds, Basis-Induced Class Erasure, and Empirical Transfer

Seinari Research · December 2026 · [PDF](PAPER.pdf) · [Source](PAPER.tex)

# Abstract

An eight-coordinate classifier trained on CIFAR-10H never predicted deer in $`15{,}000`$ decisions across five seeds ($`3{,}000`$ test images $`\times`$ $`5`$ seeds); its fitted SVD decoder placed the deer vector strictly inside the convex hull of the other nine, making deer impossible to select. On the external CIFAR-10.1 test ($`2{,}000`$ images, $`200`$ deer), switching at the same width ($`d=8`$) to a pre-specified balanced parity contrast raised deer recall from $`0.0\%`$ to $`80.5\%`$ and overall accuracy from $`70.78\%`$ to $`77.09\%`$ ($`+6.31`$ pts, 95% CI $`[4.97, 7.65]`$), alongside a random-projection control at $`78.3\%`$ deer recall and $`76.29\%`$ accuracy. To explain when prediction-head width matters in neural models, we combine two Lean 4 theorems with controlled and natural-data experiments across six tasks whose exact convex calibration dimensions $`r`$ are established in our companion theory \[29\] (binary NDCG $`r=3`$, mean average precision $`r=8`$, mean reciprocal rank $`r=11`$, Borda winner $`r=3`$, Kemeny agreement $`r=6`$, ten-class mode $`r=9`$) plus ten-class half-cost abstention (upper bound $`d=3`$). Formally, (i) for even $`K = 2m \ge 4`$, every linear compression below $`K-1`$ coordinates merges two distributions with distinct winners and top-two margins at least $`2/(K+4)`$, whereas $`K-2`$ within-group contrasts with squared loss decode every distribution with margin strictly above $`2/(K+4)`$; (ii) below $`r`$ on a radial family around a tie, every convex surrogate admits arbitrarily near-optimal reports losing at least half the utility spread. In controlled trials across 20 designs per task, stress-pair regret drops $`46.93`$–$`47.41`$ percentage points from $`r-1`$ to $`r`$ (Bonferroni-adjusted $`p = 5.72 \times 10^{-6}`$), while ordinary below-threshold regret is much smaller ($`2.52\%`$ for MRR under equal-utility sampling) and feature-matched least squares makes $`0/2{,}088{,}960`$ suboptimal decisions at $`d \ge r`$. On real benchmarks (TruthfulQA MC2, OpenAssistant 1, CIFAR-10H), crossing $`r`$ produces mixed results: held-out scores rise clearly on three of six tasks (NDCG $`+2.49`$, Borda $`+8.16`$, mode $`+7.07`$ pts), cross zero on MAP, MRR, and Kemeny, and achieve no statistically clear win over the best development-selected baseline. As a closing example on half-cost abstention, exact integer primal-dual LP certificates verify empirical Bayes utility ($`0.95832`$) for a three-coordinate polyhedral probe at exact conditional optima on all $`1{,}205`$ CIFAR-10H vote tables, whereas 768-step AdamW training collapses to $`7.47\%`$ coverage ($`0.50544`$ utility).

# Introduction

An eight-coordinate classifier never predicted deer in $`15{,}000`$ decisions across five training seeds. Its decoder made that answer impossible. On an external test, a different eight-coordinate representation raised deer recall from zero to $`80.5\%`$.

That single failure captures the practical gap between surrogate-loss theory and trained neural prediction heads. In surrogate risk minimization, a *report* is the vector $`z \in \mathbb{R}^d`$ that a convex loss asks a model to predict, paired with a decoder $`\psi: \mathbb{R}^d \to \mathcal{A}`$ mapping reports to discrete decisions \[33, 3, 32\]. Two consistency guarantees govern $`d`$: correctness at *exact conditional optima* (attained indirect elicitation) and *calibration*, which guarantees optimal decisions for all sufficiently *nearly optimal* reports. Ramaswamy and Agarwal \[26\] formalized the *convex calibration dimension* ($`\mathrm{CCdim}`$) as the smallest report width $`d`$ admitting a calibrated convex surrogate over the full probability simplex, and Finocchiaro et al. and Finocchiaro et al. \[12, 13\] analyzed polyhedral embeddings. Within our series, Seinari Research \[29\] establishes the exact ranking and surrogate dimensions—$`n-1`$ for binary NDCG, $`n + \binom{n}{2} - 2`$ for MAP, $`2^n - n - 1`$ for MRR, $`n-1`$ for Borda, $`\binom{n}{2}`$ for Kemeny, and $`K-1`$ for $`K`$-class mode—and initial constructions for rejection and tail risk; Seinari Research \[30\] owns the additive Bayes regret approximation question; Seinari Research \[31\] sharpens the abstention and tail-risk boundaries; and this paper tests what transfers to trained neural models. Report dimension counts real output coordinates only and by itself gives no runtime or sample-complexity bound.

<figure id="fig:basis">
<embed src="figures/basis.png" />
<figcaption><strong>Width-eight class erasure and external rescue.</strong> Discovery sequence: an exploratory audit on CIFAR-10H (<span class="math inline">3, 000</span> test images <span class="math inline">×</span> <span class="math inline">5</span> seeds <span class="math inline"> = 15, 000</span> decisions) uncovered <span class="math inline">0%</span> deer recall under fitted SVD (<span class="math inline"><em>d</em> = 8</span>); the balanced parity alternative was then pre-specified in <code>CONFIRM.md</code> before evaluating the external CIFAR-10.1 panel (<span class="math inline">2, 000</span> images, including <span class="math inline">200</span> deer; five seeds averaged per image, 95% paired bootstrap intervals). Showing all three width-eight representations on the same scale clarifies the mechanism: deer recall rises from <span class="math inline">0.0%</span> (fitted SVD) to <span class="math inline">78.3%</span> (random projection) and <span class="math inline">80.5%</span> (balanced parity), and overall accuracy rises from <span class="math inline">70.78%</span> to <span class="math inline">76.29%</span> and <span class="math inline">77.09%</span>. <em>One-line proof of erasure:</em> the deer score is a positive weighted average of the nine other scores, so it can never beat them all and the tie rule selects airplane [10, 15].</figcaption>
</figure>

Figure [1](PAPER.pdf#page=2) leads with the external CIFAR-10.1 test comparing three eight-coordinate representations on the same scale. Under fitted SVD ($`d=8`$), deer recall is $`0.0\%`$ and overall accuracy is $`70.78\%`$. Switching to a random orthogonal projection at the same width ($`d=8`$) already recovers $`78.3\%`$ deer recall and $`76.29\%`$ accuracy, while a pre-specified balanced parity contrast reaches $`80.5\%`$ deer recall and $`77.09\%`$ accuracy. The random control makes the diagnosis more convincing: most of the recovery comes from avoiding a particularly damaging data-adapted projection. The underlying proof takes one line: for the fitted SVD decoder, the deer score is a positive weighted average of the nine other scores, so it can never beat them all, and the first-index tie rule selects airplane. This connects directly to convex-hull unargmaxability in low-rank softmax layers \[10, 15\]; what this paper adds is demonstrating deterministic erasure under fitted linear compression, validating a pre-specified width-preserving intervention on external data, and proving the sharp minimax margin guarantee $`2/(K+4)`$ for even class counts.

The paper follows the evidence in five steps: Section [2](PAPER.pdf#page=3) presents the CIFAR-10H erasure, geometric diagnosis, and external CIFAR-10.1 rescue; Section [3](PAPER.pdf#page=3) gives the formal setup, the sharp $`2/(K+4)`$ margin theorem (`Margin.lean`), and the below-threshold half-spread obstruction (`Quantitative.lean`); Section [4](PAPER.pdf#page=5) runs controlled width sweeps pairing engineered collision directions against ordinary test directions across six exact thresholds; Section [5](PAPER.pdf#page=7) evaluates transfer to natural text and vision benchmarks and closes with a short half-cost abstention optimization diagnosis; Section [6](PAPER.pdf#page=8) situates related work, practical guidance, and limitations. The full experimental protocol table, complete abstention training grid, and reproducibility certificates appear in Appendix [A](PAPER.pdf#page=9). Throughout, the Lean 4 audit (`Margin.lean` and `Quantitative.lean`, checked under `--trust=0`) certifies strictly the mathematical statements of Theorems [1](PAPER.pdf#page=4) and [2](PAPER.pdf#page=5) (plus helper lemmas for the pinned abstention restriction), separately from all empirical neural evaluations, exact rational/integer numerical certificates, and cited companion dimensions.

# Basis-Induced Class Erasure and External CIFAR-10.1 Rescue

We begin with the ten-class image classification task where exact convex calibration dimension is $`r = K-1 = 9`$ and compressing by one coordinate yields width $`d = 8`$.

#### Discovery timeline and exploratory diagnosis on CIFAR-10H.

The class-erasure observation was exploratory. Using a shared 6-convolution CNN trained on the $`50{,}000`$ CIFAR-10 training images (32 frozen features: 10 logits plus 22 penultimate PCs), we split the $`10{,}000`$ CIFAR-10H human-vote distributions into $`5{,}000/2{,}000/3{,}000`$ (train/dev/test) and evaluated $`32 \to 64 \to d`$ ReLU heads across five training seeds on the $`3{,}000`$ test images ($`15{,}000`$ seed-by-image decisions). Dropping from full width $`d=9`$ ($`.8500`$ vote accuracy) to fitted training-SVD width $`d=8`$ ($`.7794`$) lost $`7.07`$ percentage points (95% CI $`[6.11, 8.03]`$).

Computing the omitted unit direction’s squared energy per class ($`\ell_k = 0.9 - (AB)_{k,k}`$, summing to $`1`$) exposed a single geometric cause: $`86.96\%`$ of the omitted squared norm fell on class 4 (deer), compared with $`5.72\%`$ on horse, $`2.44\%`$ on bird, $`1.84\%`$ on airplane, $`1.29\%`$ on cat, and under $`0.6\%`$ on each remaining class. Exact rational arithmetic over the stored floating-point decoder matrix $`B \in \mathbb{R}^{8 \times 10}`$ (`results/deer.tsv`) certifies that the deer column is a strict convex combination of the other nine columns:
``` math
b_{\text{deer}} = \sum_{k \ne 4} \lambda_k b_k, \qquad \lambda_k > 0,\quad \sum_{k \ne 4} \lambda_k = 1,
```
with largest barycentric weights on horse ($`\lambda_7 = 0.2565`$), bird ($`\lambda_2 = 0.1674`$), airplane ($`\lambda_0 = 0.1454`$), and cat ($`\lambda_3 = 0.1218`$). Thus for *every* report $`z \in \mathbb{R}^8`$, the decoded deer score $`z \cdot b_{\text{deer}}`$ is a strictly positive weighted average of the nine other scores: it can never strictly beat them all, and a ten-way tie resolves by first-index tie-breaking to airplane. This is an instance of convex-hull unargmaxability \[10, 15\]. No amount of additional training can repair this decoder. On CIFAR-10H, the fitted $`d=8`$ MLP made $`0`$ deer predictions in $`15{,}000`$ decisions, and supplying exact empirical vote distributions directly to the encoder still missed all $`300`$ deer modes among the $`3{,}000`$ test images. Likewise, the fitted $`d=7`$ SVD head erased both airplane and deer, dropping CIFAR-10H vote accuracy to $`.6942`$.

#### Pre-specified intervention and external CIFAR-10.1 test.

After diagnosing this erasure on CIFAR-10H and *before evaluating CIFAR-10.1*, we committed `CONFIRM.md` (pre-release commit `c295651046cf`; included verbatim in this release), specifying a width-8 alternative (`Balanced 8`) that replaces only the omitted direction with the balanced parity vector $`v_i = (-1)^i / \sqrt{10}`$ (allocating $`10\%`$ of omitted energy to every class). By Theorem [1](PAPER.pdf#page=4) below, this balanced contrast guarantees exact recovery of the unique winner whenever the top-two probability margin strictly exceeds $`2/(K+4) = 1/7`$. On CIFAR-10H, $`2{,}983/3{,}000`$ empirical vote distributions exceed margin $`1/7`$, and exact balanced conditional means recover a valid winner on $`3{,}000/3{,}000`$ images (versus $`2{,}700/3{,}000`$ for fitted SVD $`d=8`$); trained on the frozen CNN features, `Balanced 8` reached $`.8490`$ vote accuracy on CIFAR-10H (exploratory), compared with $`.7794`$ for `Square 8` and $`.8396`$ for random orthogonal projection (`Haar 8`).

We then scored all frozen CIFAR-10H-selected models once on the $`2{,}000`$ external hard-labeled CIFAR-10.1 v6 images—including $`200`$ deer images, distinct from the $`3{,}000`$ CIFAR-10H images evaluated across five seeds—with zero refitting or re-selection. Figure [1](PAPER.pdf#page=2) and Table [1](PAPER.pdf#page=4) report the external results.

<div id="tab:external">

| Method | $`d`$ | Params | Acc (%) | $`\Delta`$ vs. Sq. 8 \[95% CI\] | Bal. 8$`-`$row \[95% CI\] | Plane | Cat | Deer | Deer $`\Delta`$ \[95% CI\] |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Square` (SVD) | 7 | 455 | 64.69 | $`-6.09`$ \[$`-7.44,-4.83`$\] | $`+12.40`$ \[$`+10.65,+14.23`$\] | **0.0** | 68.4 | **0.0** | $`0.00`$ \[$`0.00,0.00`$\] |
| `Square` (SVD) | 8 | 520 | 70.78 | $`0.00`$ (ref.) | $`+6.31`$ \[$`+4.97,+7.65`$\] | 72.9 | 66.2 | **0.0** | $`0.00`$ (ref.) |
| `Haar` (rand.) | 8 | 520 | 76.29 | $`+5.51`$ \[$`+4.19,+6.81`$\] | $`+0.80`$ \[$`+0.26,+1.37`$\] | 72.1 | 58.5 | 78.3 | $`+78.30`$ \[$`+73.10,+83.30`$\] |
| `Balanced` | 8 | 520 | **77.09** | $`\mathbf{+6.31}`$ **\[$`+4.97,+7.65`$\]** | $`0.00`$ (ref.) | 71.5 | 62.5 | **80.5** | $`\mathbf{+80.50}`$ **\[$`+75.30,+85.60`$\]** |
| `Square` (full) | 9 | 585 | 77.84 | $`+7.06`$ \[$`+5.78,+8.36`$\] | $`-0.75`$ \[$`-1.21,-0.29`$\] | 72.0 | 63.7 | 81.0 | $`+81.00`$ \[$`+75.80,+86.10`$\] |
| `Square` (isom.) | 10 | 650 | 77.39 | $`+6.61`$ \[$`+5.32,+7.90`$\] | $`-0.30`$ \[$`-0.75,+0.16`$\] | 72.3 | 60.1 | 79.7 | $`+79.70`$ \[$`+74.30,+84.80`$\] |
| `CE` | 10 | 650 | 77.43 | $`+6.65`$ \[$`+5.29,+8.02`$\] | $`-0.34`$ \[$`-1.03,+0.32`$\] | 70.4 | 63.8 | 79.2 | $`+79.20`$ \[$`+73.90,+84.40`$\] |
| `OVA` hinge | 10 | 650 | 77.53 | $`+6.75`$ \[$`+5.41,+8.07`$\] | $`-0.44`$ \[$`-1.01,+0.15`$\] | 72.7 | 61.8 | 81.2 | $`+81.20`$ \[$`+76.10,+86.10`$\] |
| `Frozen` CNN | 10 | 0 | 78.15 | $`+7.37`$ \[$`+5.87,+8.86`$\] | $`-1.06`$ \[$`-1.95,-0.18`$\] | 74.0 | 67.5 | 81.5 | $`+81.50`$ \[$`+76.00,+87.00`$\] |

External evaluation on all $`2{,}000`$ CIFAR-10.1 v6 images ($`200`$ deer images; five head seeds averaged per image). Every model was trained and selected strictly on CIFAR-10H; `Balanced 8` was pre-specified in `CONFIRM.md` before scoring CIFAR-10.1. The three per-class recall columns show the two classes erased by SVD compression (airplane under `Square 7` and deer under `Square 7/8`) plus cat, the lowest-recall non-erased class. Among the three width-eight representations, `Haar 8` recovers most of the gap ($`+5.51`$ pts) simply by avoiding the damaging SVD projection, while `Balanced 8` adds a further $`+0.80`$ pts \[$`+0.26, +1.37`$\] and recovers $`89.4\%`$ of the $`d=8 \to 9`$ gap.

</div>

Both pre-specified predictions in `CONFIRM.md` hold on CIFAR-10.1: `Balanced 8` beats `Square 8` by $`+6.31`$ pts ($`77.09\%`$ vs. $`70.78\%`$, 95% CI $`[4.97, 7.65]`$) and raises deer recall from $`0.0\%`$ to $`80.5\%`$ ($`+80.50`$ pts, $`[75.30, 85.60]`$). The random-projection control (`Haar 8`, $`76.29\%`$ accuracy, $`78.3\%`$ deer recall) captures $`+5.51`$ pts ($`[4.19, 6.81]`$) simply by avoiding the degenerate SVD direction, while `Balanced 8` beats `Haar 8` by a further $`+0.80`$ pts ($`[0.26, 1.37]`$) and sits within $`0.75`$ pts ($`[0.29, 1.21]`$) of exact-width `Square 9` ($`77.84\%`$). This aligns with LP margin diagnostics (`results/margin.tsv`) showing worst-case breakdown gaps of $`0.257`$ to $`0.513`$ across the five random Haar frames (exceeded by $`2{,}908`$ to $`2{,}964`$ of $`3{,}000`$ CIFAR-10H laws) versus $`1/7 \approx 0.143`$ ($`2{,}983/3{,}000`$) for `Balanced 8`.

# Formal Preliminaries and Sharp Margin Guarantee

Let $`\mathcal{Y}`$ be a finite outcome set of size $`M`$, $`\Delta_{\mathcal{Y}}`$ the probability simplex over $`\mathcal{Y}`$, and $`\mathcal{A}`$ a finite nonempty action set. Each action $`a \in \mathcal{A}`$ earns linear expected utility $`R_a(p) = \sum_{y \in \mathcal{Y}} p_y R_{y,a}`$. Subtracting each outcome’s mean reward yields the centered reward matrix $`D \in \mathbb{R}^{M \times |\mathcal{A}|}`$, whose rank $`r = \mathop{\mathrm{rank}}(D)`$ equals the exact convex calibration dimension whenever all actions tie at some strictly positive distribution (`Rewards.sharp` in `convex-surrogate-complexity`). For a training set of distributions $`P`$ (rows in $`\Delta_{\mathcal{Y}}`$) and any width $`d \le r`$, let $`V \in \mathbb{R}^{|\mathcal{A}| \times d}`$ hold the leading $`d`$ right singular vectors of $`PD`$. Define the encoder $`A = DV \in \mathbb{R}^{M \times d}`$ and linear decoder $`B = V^\top \in \mathbb{R}^{d \times |\mathcal{A}|}`$, standardized per coordinate by dividing each column of $`A`$ by its root-mean-square training target scale and multiplying the corresponding row of $`B`$ by that same scale (leaving $`AB`$ unchanged). Training minimizes squared distance $`\|z - pA\|_2^2`$ (or $`\|z - A_y\|_2^2`$ on observed outcomes $`y`$), and decoding selects $`\psi(z) = \mathop{\mathrm{arg\,max}}_{a \in \mathcal{A}} (zB)_a`$ with deterministic first-index tie-breaking. At $`d = r`$ (provided $`\mathop{\mathrm{rank}}(PD) = r`$, verified in every experiment via $`\sigma_r(PD) > 10^{-10}`$), $`AB = D`$ identically, so any report error $`e = z - pA`$ incurs utility regret at most $`2\|eB\|_\infty`$. For the overparameterized width $`d = r+1`$ (labeled `isom.` in Tables [1](PAPER.pdf#page=4)–[5](PAPER.pdf#page=10)), we lift the standardized rank-$`r`$ code $`(A_r, B_r)`$ into $`\mathbb{R}^{r+1}`$ via a random Haar semi-orthogonal matrix $`Q \in \mathbb{R}^{r \times (r+1)}`$ ($`QQ^\top = I_r`$), setting $`(A_r Q, Q^\top B_r)`$ so that $`AB = D`$ still holds identically. Random-frame (`Haar`) controls instead rotate the rank-$`r`$ left singular subspace $`U_r`$ of $`D`$ by a random orthogonal matrix $`Q \in O(r)`$, set $`A = U_r Q`$ and $`B = A^\top D`$, standardize per coordinate, and truncate to the leading $`d`$ coordinates.

We prove two theorems in this repository (`Margin.lean` and `Quantitative.lean`), both machine-checked in Lean 4.33.0 with `--trust=0`.

<div id="thm:margin" class="theorem">

**Theorem 1** (Sharp margin threshold for saving one class coordinate; <span class="nodecor">`Margin.lean`</span>). *Let $`K = 2m \ge 4`$ be an even number of classes, and for $`p \in \Delta_K`$ define the top-two margin of class $`i`$ as $`\mathop{\mathrm{gap}}_i(p) = \min_{k \ne i} (p_i - p_k)`$.*

1.  ***Lower bound (<span class="nodecor">`Margin.lower`</span>).** For every linear measurement $`L: \mathbb{R}^K \to E`$ into a real vector space $`E`$ with $`\dim(E) < K-1`$, there exist probability distributions $`p, q \in \Delta_K`$ and distinct classes $`i \ne j`$ such that $`L(p) = L(q)`$, $`\mathop{\mathrm{gap}}_i(p) \ge \frac{2}{K+4}`$, and $`\mathop{\mathrm{gap}}_j(q) \ge \frac{2}{K+4}`$. Consequently, every decoder $`\psi: E \to \{1,\dots,K\}`$ (without continuity or convexity assumptions) misclassifies at least one of $`p`$ or $`q`$.*

2.  ***Tight upper bound (<span class="nodecor">`Margin.recover`</span>, <span class="nodecor">`Margin.size`</span>, <span class="nodecor">`Margin.upper`</span>).** Partition the $`K = 2m`$ classes into two equal-size groups of size $`m`$, drop one reference class per group, and measure the $`K - 2`$ within-group probability differences relative to each group’s reference. A convex squared loss on these $`K-2`$ coordinates, decoded by maximizing the within-group centered score $`m p_{g,j} - \sum_{k=1}^m p_{g,k}`$, is calibrated on the margin region $`\{p \in \Delta_K : \exists i,\, \mathop{\mathrm{gap}}_i(p) > \frac{2}{K+4}\}`$ and recovers the unique winner at every conditional minimizer on this region.*

</div>

<div class="proof">

*Proof sketch.* For the lower bound, since $`\dim(E) < K-1`$, the restriction of $`L`$ to the $`(K-1)`$-dimensional zero-sum subspace has a nonzero kernel vector $`x`$ with $`\sum_k x_k = 0`$. Splitting $`x = u - v`$ into positive and negative parts ($`u_k = \max(x_k,0)`$, $`v_k = \max(-x_k,0)`$) and partitioning indices into $`a = |\{k : x_k > 0\}|`$ and $`b = |\{k : x_k \le 0\}|`$ ($`a+b=2m`$, assigning zeros to the negative class) with maxima $`u_i, v_j`$ ($`i \ne j`$), we rescale by $`c = ab / \sum_k u_k`$ and add identical peak bonuses $`\beta(a)`$ at $`i`$ and $`\beta(b)`$ at $`j`$ to both $`cu`$ and $`cv`$, where $`\beta(k) = m + \frac{(k-m)^2 + (k-m)}{2} \ge m`$. Because the bonuses appear identically in both vectors, their difference remains $`cx \in \ker(L)`$, while both total masses equal $`m(m+2)`$ and their normalized top-two gaps are at least $`m / (m(m+2)) = \frac{1}{m+2} = \frac{2}{K+4}`$. At equality for $`K=10`$ ($`m=5`$, threshold $`1/7`$), placing mass $`1/7`$ on every even label plus an extra $`1/7`$ on label $`0`$ and $`1/7`$ on label $`1`$ (versus odd labels plus $`1/7`$ on $`0`$ and $`1`$) produces two distributions with identical eight-coordinate within-group contrasts and distinct winners ($`0`$ vs. $`1`$). For the upper bound, within-group differences determine the within-group centered scores exactly (`Margin.decode`), and a direct mass-cap inequality shows the winner’s within-group centered score strictly beats every same-group and opposite-group rival whenever the gap exceeds $`1/(m+2)`$. ◻

</div>

Projecting $`p \in \Delta_K`$ orthogonally onto the $`(K-2)`$-dimensional complement of $`\operatorname{span}(\mathbf{1}, v)`$, where $`v_i = (-1)^i / \sqrt{K}`$ assigns opposite signs to even and odd indices, produces decoded class scores $`p_i - \frac{1}{m}\sum_{k \in g(i)} p_k = \frac{1}{m}\bigl(m p_i - \sum_{k \in g(i)} p_k\bigr)`$ for the parity group $`g(i)`$ containing $`i`$. Thus the orthogonal parity-dropped basis used in Section [2](PAPER.pdf#page=3) induces the exact same linear decoder as Theorem [1](PAPER.pdf#page=4)(2) up to the positive factor $`1/m`$. Our earlier `CONFIRM.md` protocol used a simpler sufficient margin bound of $`2/K = 1/5`$ for dropping $`v`$ (also formalized in `Quantitative.lean` as `spread_code`); Theorem [1](PAPER.pdf#page=4) sharpens this to the exact minimax constant $`2/(K+4) = 1/7`$.

<div id="thm:half" class="theorem">

**Theorem 2** (Half-spread regret obstruction below $`r`$; <span class="nodecor">`Quantitative.lean`</span>). *Let $`p \in \Delta_{\mathcal{Y}}`$ be strictly positive with all actions tied ($`R_a(p) = R_b(p)`$ for all $`a,b`$), and let $`T: V \to \mathbb{R}^{\mathcal{Y}}`$ be a linear map from a finite-dimensional space $`V`$. Suppose a family $`\{P_i\}_{i \in I}`$ of strictly positive distributions contains no completely tied distribution and contains opposite rays $`P_i = p + t Tx`$ and $`P_j = p - s Tx`$ ($`t, s > 0`$) for every nonzero $`x \in V`$. Then for any finite-dimensional real vector space $`E`$ with $`\dim(E) < \dim(V)`$, any nonempty convex report domain $`S \subseteq E`$, any real-valued surrogate loss $`L = (L_y)_{y \in \mathcal{Y}}`$ convex on $`S`$ for every $`y \in \mathcal{Y}`$ whose conditional surrogate risk $`\mathcal{R}_L(u; P_i) = \sum_{y \in \mathcal{Y}} P_{i,y} L_y(u)`$ is bounded below on $`S`$ for every $`P_i`$, and any decoder $`\psi: S \to \mathcal{A}`$, there exists $`i \in I`$ with strictly positive utility spread $`S_i = \max_a R_a(P_i) - \min_a R_a(P_i) > 0`$ such that for every reference report $`v \in S`$ and every $`\varepsilon > 0`$, some report $`u \in S`$ satisfies both
``` math
\mathcal{R}_L(u; P_i) < \mathcal{R}_L(v; P_i) + \varepsilon
\qquad \text{and} \qquad
\max_{a \in \mathcal{A}} R_a(P_i) - R_{\psi(u)}(P_i) \ge \frac{S_i}{2}.
```*

</div>

<div class="proof">

*Proof sketch (`half_failure_nonvacuous`).* Define $`\operatorname{above}(R, q)`$ as the set of actions strictly exceeding the midrange $`(\max_a R_a(q) + \min_a R_a(q))/2`$. Because all actions tie at $`p`$ and $`R_a`$ is linear, opposite rays $`p + tTx`$ and $`p - sTx`$ have disjoint midrange-beating action sets (`opposite`). Applying the radial rank obstruction (`Radial.rank` from `convex-surrogate-complexity`) forces $`\dim(E) \ge \dim(V)`$ whenever a convex surrogate calibrates into $`\operatorname{above}(R, P_i)`$ on all $`i`$; hence below $`\dim(V)`$, some law $`P_i`$ admits arbitrarily near-optimal reports failing to beat the midrange. ◻

</div>

# Controlled Trials Across Six Exact Thresholds

We next test how crossing the exact convex calibration dimension $`r`$ behaves under gradient training across six structured tasks whose exact dimensions come from Seinari Research \[29\] (with the full-simplex binary ranking dimensions for NDCG, MAP, and MRR also established in \[2\], Theorem 6 and Table 1): binary relevance ranking over $`n=4`$ items ($`2^4=16`$ outcomes, $`4!=24`$ permutations) for binary NDCG ($`r=3`$), Mean AP ($`r=8`$), and MRR ($`r=11`$); pairwise preference aggregation over $`n=4`$ items for Borda winner ($`r=3`$) and Kemeny agreement ($`r=6`$); and ten-class mode ($`r=9`$). Pre-specified protocol details and commit hashes appear in Appendix [A](PAPER.pdf#page=9).

In each of 20 independent training designs per task, we factor $`D = U \Sigma V^\top`$ on its rank-$`r`$ subspace and generate strictly positive distributions $`p = \frac{1}{M}\mathbf{1} + \frac{0.85}{M} z G U^\top`$ around the uniform tie (every mass $`\ge 0.15/M`$), under both `utility` geometry ($`G = \sigma_r \Sigma^{-1}`$, equal decoded Euclidean scale) and `mass` geometry ($`G = I`$). Each design samples $`2{,}048`$ training and $`2{,}048`$ ordinary test vectors $`z`$ uniformly on the $`r`$-sphere with radius uniform on $`[0.5, 1]`$, passed through a known invertible nonlinear map into $`\mathbb{R}^{32}`$. A *feature-matched least-squares control* fits both ReLU signs exactly; a *blind ReLU MLP* ($`32 \to 64 \to d`$) trains with AdamW for $`1{,}024`$ steps. Alongside ordinary directions, we construct 64 engineered collision (stress) pairs (128 decisions) per design per projection around the omitted unit kernel vector $`v`$ at width $`r-1`$, with orthogonal offsets $`u`$ bounded in norm ($`\le 0.25`$) and utility spread ($`\le 0.06`$ of $`v`$); both endpoints share identical $`(r-1)`$-projections (max discrepancy $`1.14 \times 10^{-13}`$), forcing any shared action to lose at least $`0.88/2.12 = 41.51\%`$ of the spread.

Figure [2](PAPER.pdf#page=6) and Table [2](PAPER.pdf#page=6) pair the engineered stress pairs directly with ordinary test directions in the same panel and table.

<figure id="fig:cliff">
<embed src="figures/cliff.png" />
<figcaption>Controlled width sweeps (<span class="math inline"><em>r</em> − 2</span> to <span class="math inline"><em>r</em> + 1</span>) pairing engineered collision pairs (red) with ordinary test directions (blue) in the same panel for blind ReLU MLPs under equal utility scale and fitted SVD frames (20 designs per task; thin lines denote individual designs, shaded regions start at the exact dimension <span class="math inline"><em>r</em></span>).</figcaption>
</figure>

<div id="tab:cliff">

| Task | $`r`$ | $`r{-}2`$ | $`r{-}1`$ | Ord.@$`r{-}1`$ | $`r`$ | $`r{+}1`$ | Drop $`r{-}1{\to}r`$ \[95% CI\] | Raw $`r{-}1{\to}r`$ | Err@$`r`$ | Mass@$`r`$ |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Binary NDCG | 3 | 48.27% | 47.01% | 10.56% | 0.0006% | 0.0008% | 47.01 \[46.72, 47.27\] | $`.02763{\to}3.59\text{e-}7`$ | 0.70% | 0.0006% |
| Mean AP | 8 | 47.25% | 46.96% | 3.40% | 0.0312% | 0.0118% | 46.93 \[46.09, 47.76\] | $`.00318{\to}2.03\text{e-}6`$ | 3.44% | 3.828% |
| MRR | 11 | 48.61% | 47.45% | **2.52%** | 0.0435% | 0.0640% | 47.41 \[45.73, 48.96\] | $`.00124{\to}1.04\text{e-}6`$ | 5.59% | 9.735% |
| Borda winner | 3 | 48.34% | 46.95% | 10.52% | 0.0009% | 0.0031% | 46.95 \[46.39, 47.43\] | $`.12217{\to}2.16\text{e-}6`$ | 0.12% | 0.0009% |
| Kemeny agr. | 6 | 46.85% | 47.02% | 4.65% | 0.0076% | 0.0062% | 47.01 \[46.28, 47.81\] | $`.05344{\to}6.97\text{e-}6`$ | 1.37% | 0.393% |
| Ten-class mode | 9 | 48.52% | 47.30% | 3.04% | 0.0421% | 0.0805% | 47.25 \[46.25, 48.28\] | $`.04358{\to}3.68\text{e-}5`$ | 3.91% | 0.0421% |

Controlled stress-pair and ordinary-direction regret across widths $`r-2`$ through $`r+1`$ for blind ReLU heads (fitted SVD frame, equal-utility geometry, 20 designs per task). Pairing engineered stress pairs with ordinary directions at $`r-1`$ shows how much milder typical below-threshold regret is—for MRR, ordinary regret at $`r-1`$ is just $`2.52\%`$ versus $`47.45\%`$ on stress pairs. The last column reports blind stress regret at $`d=r`$ under the `mass` geometry control, where small singular values of $`D`$ amplify neural estimation error on MAP and MRR.

</div>

Every task exhibits a steep transition on stress pairs at $`r`$: all six paired drops from $`r-1`$ to $`r`$ have the predicted sign on 20/20 independent designs (one-sided exact sign test $`p = 2^{-20}`$ per task, $`5.72 \times 10^{-6}`$ after Bonferroni $`\times 6`$). Random-frame controls likewise achieve 20/20 stress drops on every task. Across all conditions at $`d \ge r`$, feature-matched least squares incurs $`0/2{,}088{,}960`$ suboptimal choices (threshold $`10^{-12}`$), verifying that compression error vanishes identically at $`r`$. By contrast, blind ReLU heads on the main width-$`r`$ stress panel still commit $`387/15{,}360`$ suboptimal choices ($`0.12\%`$ to $`5.59\%`$) due to finite-step neural fitting error.

Two controls put this transition in perspective. First, on ordinary uniformly drawn test directions under the equal-utility design, below-threshold regret at $`r-1`$ is far smaller than on engineered stress pairs: $`10.56\%`$ (NDCG), $`3.40\%`$ (MAP), just $`2.52\%`$ for MRR, $`10.52\%`$ (Borda), $`4.65\%`$ (Kemeny), and $`3.04\%`$ (Mode), dropping below $`0.05\%`$ at $`r`$. Second, under `mass` geometry (equal scale in probability space), weak singular directions of $`D`$ amplify neural estimation error: blind MRR stress regret falls from $`57.66\%`$ at $`r-1`$ to $`9.73\%`$ at $`r`$ ($`72.81\%`$ error rate on low-spread pairs), and MAP falls from $`47.86\%`$ to $`3.83\%`$ ($`69.22\%`$ error rate), while ordinary MRR regret drops from $`0.125\%`$ to $`0.064\%`$. Feature-matched least squares remains at $`0\%`$ regret under `mass` geometry as well, confirming that width $`r`$ removes compression error while residual neural regret under `mass` sampling reflects poor singular-value conditioning of $`D`$. Across all $`1{,}920`$ below-$`r`$ stress evaluations ($`360`$ distinct panels after collapsing identical `utility`/`mass` designs on NDCG, Borda, and Mode), the cheapest shared action incurred at least $`44.00\%`$ of the available utility spread (mean of per-panel minima $`44.86\%`$ across distinct panels), matching Theorem [2](PAPER.pdf#page=5)’s $`50\%`$ bound for unshifted rays after accounting for the $`\le 0.06`$-spread transverse offset.

# Transfer to Natural Benchmarks and Half-Cost Abstention

We evaluate natural-data transfer on three public benchmarks with matched $`32 \to 64 \to d_{\mathrm{out}}`$ ReLU MLPs across five seeds and development-selected learning rate/step budgets (complete feature pipelines, splits, and training grid in Appendix [A](PAPER.pdf#page=9)): TruthfulQA MC2 ($`n=157`$ four-item test lists) and OpenAssistant 1 ($`n=419`$ three-reply official validation roots, where Borda has $`r=2`$ and Kemeny has $`r=3`$), both using frozen `Skywork-Reward-V2-Qwen3-0.6B` features \[20, 18, 21\]; and CIFAR-10H ($`n=3{,}000`$ human-vote test distributions) using frozen CNN features \[25\]. Figure [3](PAPER.pdf#page=7) and Table [3](PAPER.pdf#page=8) summarize the six held-out comparisons.

<figure id="fig:transfer">
<embed src="figures/transfer.png" />
<figcaption>Held-out natural-data comparisons (paired 95% bootstrap intervals over held-out questions, conversation roots, or images after averaging five head seeds). Panel A compares width <span class="math inline"><em>r</em></span> against <span class="math inline"><em>r</em> − 1</span>; Panel B compares width <span class="math inline"><em>r</em></span> against the highest-development-utility baseline.</figcaption>
</figure>

<div id="tab:transfer">

| Task | $`r`$ | Width-$`r`$ ($`\pm`$SD) | $`\Delta`$ vs. $`r{-}1`$ \[95% CI\] | Best dev base. | Ours$`-`$base \[95% CI\] | Gap | ECE | Params |
|:---|:--:|---:|:---|---:|---:|---:|---:|---:|
| TQA NDCG | 3 | $`.8560{\pm}.0019`$ | $`+2.49`$ \[$`+0.95,+4.08`$\] | ListNet(4): $`.8580`$ | $`-0.20`$ \[$`-0.92,+0.56`$\] | $`.074/.072`$ | $`.047/.044`$ | 195/260 |
| TQA MAP | 8 | $`.8277{\pm}.0091`$ | $`+0.22`$ \[$`-0.34,+0.81`$\] | ListNet(4): $`.8248`$ | $`+0.28`$ \[$`-1.18,+1.78`$\] | $`.102/.105`$ | $`.056/.047`$ | 520/260 |
| TQA MRR | 11 | $`.8379{\pm}.0067`$ | $`-0.06`$ \[$`-0.96,+0.85`$\] | ListNet(4): $`.8423`$ | $`-0.44`$ \[$`-2.10,+1.08`$\] | $`.092/.088`$ | $`.051/.045`$ | 715/260 |
| OASST Borda | 2 | $`.5671{\pm}.0105`$ | $`+8.16`$ \[$`+3.44,+12.84`$\] | JointCE(6): $`.5862`$ | $`-1.91`$ \[$`-4.49,+0.76`$\] | $`.291/.276`$ | $`.034/.036`$ | 130/390 |
| OASST Kemeny | 3 | $`.7055{\pm}.0057`$ | $`+0.75`$ \[$`-0.54,+2.08`$\] | JointCE(6): $`.7020`$ | $`+0.35`$ \[$`-1.13,+1.81`$\] | $`.295/.298`$ | $`.015/.027`$ | 195/390 |
| CIFAR Mode | 9 | $`.8500{\pm}.0010`$ | $`+7.07`$ \[$`+6.11,+8.03`$\] | Frozen(10): $`.8556`$ | $`-0.55`$ \[$`-1.03,-0.07`$\] | $`.108/.102`$ | $`.011/.018`$ | 585/0 |

Natural-data transfer results. Gains and baseline differences are in percentage points with pointwise paired 95% bootstrap intervals. Gap and ECE columns list ours / baseline; text gaps compare against hindsight single-outcome oracles (Borda gap uses expected random-opponent win rate while its score is winner accuracy), and image gaps compare against the empirical CIFAR-10H vote-law oracle ($`0.9580`$). Params count output weights plus bias ($`65d`$, excluding the shared $`2{,}112`$-parameter hidden layer).

</div>

Exact-width gains over $`r-1`$ appear only where the $`(r-1)`$ code drops pure-outcome information. NDCG ($`+2.49`$ pts), Borda ($`+8.16`$ pts), and Mode ($`+7.07`$ pts) show clear positive jumps from $`r-1`$ to $`r`$, whereas on MAP ($`+0.22`$), MRR ($`-0.06`$), and Kemeny ($`+0.75`$), the 95% intervals cross zero. A direct projection diagnostic (`results/atoms.tsv`, `results/projection.tsv`) explains why: passing pure outcomes directly through the $`(r-1)`$ SVD encoder-decoder misses $`4/16`$ relevance vectors on NDCG ($`39/157`$ test lists), $`2/6`$ permutations on Borda ($`136/419`$ roots), and $`1/10`$ classes on Mode ($`300/3{,}000`$ images), whereas the $`(r-1)`$ SVD codes for MAP, MRR, and Kemeny preserve an optimal action on every pure outcome ($`0`$ held-out misses). Against development-selected standard baselines (ListNet \[9\], LambdaRank \[6, 5\], Joint CE, Bradley-Terry \[4\], vote CE, OVA hinge, and frozen CNN), exact-width quadratic heads yield zero statistically clear wins across all six tasks.

#### Closing example: half-cost abstention optimization failure.

Even when a low-dimensional calibrated convex surrogate exists, first-order neural optimization can fail completely. For ten-class abstention at rejection payoff $`1/2`$, Seinari Research \[29\] construct a three-coordinate polyhedral surrogate (`Probe.three`, $`d=3`$, with sharper abstention boundaries analyzed in Seinari Research \[31\]). On all $`1{,}205`$ distinct vote tables among the $`3{,}000`$ CIFAR-10H test images, exact bounded-`int64` primal-dual LP certificates (`results/probe.tsv`) confirm that unrestricted `Probe` attains the empirical Bayes utility $`0.95832`$ ($`0/3{,}000`$ suboptimal decisions, $`99.47\%`$ coverage, zero integer duality gap, max float64 residual $`1.14 \times 10^{-13}`$). Yet trained as a $`32 \to 64 \to 3`$ MLP under the matched 768-step AdamW budget (even with affine coordinate rescaling), literal `Probe` collapses to $`7.47\%`$ coverage and $`0.50544`$ utility (mean excess surrogate risk $`280.96`$ in physical units), whereas 4-bit `BEP` \[27\] uses one additional coordinate ($`d=4`$) and trains stably to $`0.83683`$ utility ($`80.41\%`$ coverage, $`91.89\%`$ accepted accuracy). Under a fixed first-order training budget, surrogate smoothness and conditioning outweigh a one-coordinate dimensional saving. The complete 13-method abstention table and `Pinned` endpoint diagnostic appear in Appendix [A](PAPER.pdf#page=9) (Table [5](PAPER.pdf#page=10)).

# Related Work, Practical Guidance, and Limitations

#### Related work.

Surrogate calibration theory \[33, 3, 32\] was generalized to finite loss matrices by Ramaswamy and Agarwal \[26\] (defining $`\mathrm{CCdim}`$, proving $`\Omega(n^2)`$ lower bounds for MAP and pairwise disagreement beyond the argsort-restricted impossibility of \[11, 7\]), linked to property elicitation by Frongillo and Kash and Agarwal and Agarwal \[14, 1\], and extended to polyhedral embeddings by Finocchiaro et al. and Finocchiaro et al. \[12, 13\] and differentiable calibration by Khurana et al. \[17\]. For $`d < K-1`$ multiclass compression, Nueve et al. \[23\] study dominant-class Massart low-noise consistency and *hallucinations*; Theorem [1](PAPER.pdf#page=4) sharpens the single-coordinate removal boundary to the exact minimax top-two margin $`2/(K+4)`$ for even $`K`$, while our CIFAR-10H/10.1 experiment exhibits the dual failure mode, *total class erasure*. In low-rank softmax layers, Demeter et al. \[10\] and Grivas et al. \[15\] analyzed convex-hull unargmaxability (rare in trained language models); under cross-entropy and hyperspherical constraints, Neural Collapse \[24, 34, 19\] and Generalized Neural Collapse \[22, 16\] keep prototypes on the hull boundary, in sharp contrast to our deterministic SVD erasure under linear squared-loss projections. On half-cost abstention, Ramaswamy et al. \[27\] introduced OVA hinge and $`\lceil\log_2 K\rceil`$-coordinate BEP, Cao et al. \[8\] established $`\mathrm{CCdim}=2`$ for $`c \in (0,1/2)`$ and a 4-dimensional calibrated surrogate at $`c=1/2`$, Seinari Research \[29\] lowered the upper bound at $`c=1/2`$ to $`d=3`$, and Seinari Research \[31\] characterized the cost staircase and sharper four-class calibration boundary.

#### Pre-training decoder audit.

Before training any compressed prediction head ($`d < r`$), pass every pure outcome through the encoder and decoder and test whether any class column lies inside the convex hull of competing columns. A decoder that erases a class is a structural defect that training cannot repair. When compressing $`K`$-class classification from $`K-1`$ to $`K-2`$, replacing a variance-minimizing SVD drop with an equal-amplitude balanced contrast achieves the minimax top-two margin threshold $`2/(K+4)`$.

#### Limitations.

Seven scope bounds qualify our findings:

1.  *Frozen-feature MLP heads.* All natural-data experiments train shallow $`32 \to 64 \to d_{\mathrm{out}}`$ MLPs on frozen Skywork-Reward-V2 or CNN features rather than fine-tuning deep backbones end to end, where representation adaptation can interact with head geometry.

2.  *Small custom text splits and single vision backbone.* TruthfulQA ($`n=157`$ four-item lists) and OpenAssistant ($`n=419`$ three-reply roots) have modest statistical power and use custom sampled subsets rather than full benchmark evaluation protocols. Vision experiments rely on a single CNN backbone seed (seed 119) and hard labels on CIFAR-10.1.

3.  *Fixed 768-step training horizon.* Because 46 of 56 trainable natural-data task-method evaluations selected step 768, training was not converged to asymptote for all objectives; the literal `Probe` failure is established under the matched 768-step AdamW budget with affine coordinate rescaling, without longer horizons or smooth surrogate approximations.

4.  *Decoding complexity vs. report dimension.* Exact linear decoders evaluate $`|\mathcal{A}|`$ length-$`d`$ inner products ($`d \times |\mathcal{A}|`$ multiply-adds, with $`|\mathcal{A}| = n!`$ for permutation ranking and $`|\mathcal{A}| = n`$ for Borda winner), which is fast for $`n=4`$ ($`72/192/264`$ multiply-adds for NDCG/AP/MRR) and $`n=3`$ ($`6/18`$ for Borda/Kemeny) but scales factorially with list length on permutation tasks; report dimension counts coordinates alone and gives no runtime or sample bound.

5.  *Even class counts and linear measurements in Theorem [1](PAPER.pdf#page=4).* `Margin.lean` proves the exact $`2/(K+4)`$ minimax threshold for even $`K = 2m \ge 4`$ under linear measurements; the odd-$`K`$ exact constant and nonlinear convex lower bounds under top-two margins remain open.

6.  *Unknown reward-model pretraining overlap.* Potential pretraining exposure of the frozen Skywork-Reward-V2-Qwen3-0.6B scorer to public TruthfulQA or OpenAssistant texts is unknown, though all trainable heads share the exact same frozen features.

7.  *Pointwise natural-data intervals.* Natural-data bootstrap intervals condition on selected hyperparameters and are pointwise without family-wise multiplicity correction across the 63 table entries.

# Supplementary Material: Experimental Protocol, Full Abstention Grid, and Certificates

#### Pre-specification chronology and datasets.

To prevent post-hoc selection bias, we froze the experimental design before training in dated Git commits and separated confirmatory tests from exploratory controls (Table [4](PAPER.pdf#page=10)). Natural-data pipelines use: (i) **TruthfulQA MC2** \[20\]: 783 of 817 validation questions with $`\ge 4`$ candidates split 469/157/157 (seed 7130), four choices sampled blind to relevance (11 test lists have zero hits); (ii) **OpenAssistant 1** \[18\]: undeleted deduplicated root prompts with $`\ge 3`$ distinctly ranked replies, 3,200/800 train/dev roots and 419 eligible official validation roots for test, three replies sampled blind to rank; (iii) **Frozen text features**: `Skywork-Reward-V2-Qwen3-0.6B` \[21\] (pinned revision `8c14a4e9e6321deaf572544339b16b8d6bbe8886`) in BF16, left-padded, head/tail truncated at 384 tokens ($`0/3{,}132`$ TruthfulQA and $`2{,}403/13{,}257`$ OpenAssistant candidates truncated), forming 32 features (score, $`\log(1+\text{chars})`$, 6 or 8 final-token PCs per candidate, plus score mean/SD on 3-item roots), with all slot permutations augmenting training; (iv) **CIFAR-10H and CIFAR-10.1 v6** \[25, 28\]: shared 6-convolution CNN ($`647{,}386`$ params, seed 119, 16 epochs, $`87.89\%`$ CIFAR-10 test accuracy), 10 logits + 22 penultimate PCs as 32 features, CIFAR-10H split 5,000/2,000/3,000 (seed 1780; empirical vote oracle $`0.9580`$), and all $`2{,}000`$ hard-labeled CIFAR-10.1 v6 images held out strictly as an external panel.

Every trainable natural-data head uses the same $`32 \to 64 \to d_{\mathrm{out}}`$ ReLU MLP ($`2{,}112 + 65d_{\mathrm{out}}`$ params), five seeds ($`11, 29, 47, 71, 97`$), two learning rates ($`0.002, 0.01`$), AdamW (weight decay $`0.01`$, batch 128, shared minibatch seed 4910, 768 steps), and development-set selection over steps $`\{32, 128, 384, 768\}`$ and both rates (42 distinct head specifications, 420 training trajectories, 56 trainable task-method evaluations plus 7 frozen-scorer rows $`= 63`$ held-out rows). Expected calibration error (ECE) fits isotonic regression per seed on development data (10 equal-width bins) without changing decisions.

<div id="tab:protocol">

| Phase | Protocol record | Status | Primary contrast | Replication & inference |
|:---|:---|:---|:---|:---|
| Controlled synthetic study | `DESIGN.md` (`e60c50647c4a`, pre-fit) | Confirmatory (`utility` & `mass` both pre-specified) | Stress regret $`d=r-1`$ minus $`d=r`$ across 6 tasks; LS & random-frame controls | designs/task; 1-sided exact sign test (Bonferroni $`\times 6`$); 5,000 paired bootstrap draws |
| Natural transfer (TruthfulQA, OASST1, CIFAR-10H) | `DESIGN.md` (`e60c50647c4a`, pre-fit) | Confirmatory for $`r`$ vs. $`r-1`$ & best dev baseline; Haar exploratory | Held-out metric at $`r`$ vs. $`r-1`$ and best dev baseline; half-cost rejection | Held-out units ($`n=157, 419, 3{,}000`$), 5 seeds averaged; pointwise 95% paired bootstrap |
| External CIFAR-10.1 basis rescue | `CONFIRM.md` (`c295651046cf`, pre-scoring) | Confirmatory (`Balanced 8` $`>`$ `Square 8`, deer recall $`>0`$) | All $`2{,}000`$ CIFAR-10.1 v6 hard-labeled images; frozen CNN, splits, seeds, dev selection | $`n=2{,}000`$ images, 5 seeds averaged before resampling; 5,000 paired bootstrap draws |
| Sharp $`1/7`$ proof & CIFAR-10H audit | `Margin.lean` (`1011b20137ac`, post-10.1) | Theory refinement & exploratory CIFAR-10H analysis | Tightened $`1/5 \to 1/7`$ exact minimax threshold; rational deer hull certificate | Lean 4 (`--trust=0`); exact rational & int64 checks |

Experimental contract separating pre-specified confirmatory analyses from exploratory controls. The authors recorded these plans in their internal development repository prior to the corresponding evaluations (hashes `e60c50647c4a`, `c295651046cf`, `1011b20137ac`, and `570c34c42107`; because the public release uses a squashed history, commit chronology is not externally verifiable, and `DESIGN.md`, `CONFIRM.md`, and `Margin.lean` are included verbatim). Prior to all reported fits, pre-release commit `570c34c42107` corrected the Borda reward matrix from winner-only indicators to signed incident edge flows.

</div>

#### Complete half-cost abstention training grid and LP certificates.

For ten-class abstention at cost $`1/2`$, `Probe.three` \[29\] defines $`L_i(m,h,r) = 8H + 2W - 5h`$ with $`d_i = m - e_i`$, $`H = \max(|d_i|, h)`$, $`W = \max(2H + |r| - 8, h + |d_i - r|)`$, and label codes $`e_i = 32i`$. Training rescales $`(m, h, r) = (32 z_0 + 144, 32 z_1, 4 z_2)`$ and divides the loss by $`32`$; `Pinned` fixes interval endpoints to the label codes of the CNN’s top two predicted classes (justified by `pinned_left` and `pinned_other` in `Quantitative.lean`) and learns $`d_{\mathrm{out}} = 1`$ signed scalar (reproducing the frozen CNN’s top-1 decisions at $`100\%`$ coverage, utility $`.85558`$). Table [5](PAPER.pdf#page=10) reports all 13 abstention rows, and Table [6](PAPER.pdf#page=11) summarizes the single-command reproduction and Lean 4 audit scripts.

<div id="tab:reject">

| Method | $`d`$ | Params | Utility ($`\pm`$ seed SD) | Gap to Bayes | Coverage (%) | Accepted acc. (%) | ECE |
|:---|---:|---:|---:|---:|---:|---:|---:|
| Exact `Probe` LP (oracle) | 3 | – | .95832 (exact) | .00000 | 99.47 | 96.08 | – |
| `Frozen` CNN | 10 | 0 | .86248 (single) | .09584 | 96.93 | 87.39 | .00836 |
| `Pinned` endpoints (`Probe` 1D) | 3 | 65 | $`.85558 \pm .00000`$ | .10273 | 100.00 | 85.56 | .01219 |
| `CE` | 10 | 650 | $`.85504 \pm .00078`$ | .10328 | 91.39 | 88.85 | .00919 |
| `OVA` hinge | 10 | 650 | $`.85054 \pm .00143`$ | .10778 | 89.53 | 89.15 | .01062 |
| `Square` (full) | 9 | 585 | $`.84770 \pm .00094`$ | .11061 | 83.79 | 91.50 | .00681 |
| `Square` (isom.) | 10 | 650 | $`.84746 \pm .00097`$ | .11085 | 83.59 | 91.57 | .00451 |
| `BEP` (max-hinge) | 4 | 260 | $`.83683 \pm .00051`$ | .12149 | 80.41 | 91.89 | .00690 |
| `Balanced` (parity) | 8 | 520 | $`.83443 \pm .00232`$ | .12388 | 77.43 | 93.19 | .00391 |
| `Haar` (random) | 8 | 520 | $`.82253 \pm .01045`$ | .13578 | 75.65 | 92.64 | .00634 |
| `Square` (SVD) | 8 | 520 | $`.81648 \pm .00167`$ | .14184 | 75.83 | 91.73 | .00486 |
| `Square` (SVD) | 7 | 455 | $`.77835 \pm .00124`$ | .17996 | 67.10 | 91.48 | .00908 |
| Literal `Probe` (MLP) | 3 | 195 | $`.50544 \pm .00544`$ | .45288 | 7.47 | 57.29 | .00370 |

Full half-cost abstention training grid on CIFAR-10H ($`3{,}000`$ test images, five head seeds). The exact LP row solves the unrestricted 3-coordinate `Probe` conditional loss pointwise on empirical vote laws ($`1{,}205`$ distinct vote tables; 15 strictly favor abstention, 2 tie), verifying conditional calibration in exact `int64` arithmetic. Under the matched 768-step AdamW budget, literal `Probe` collapses to $`7.47\%`$ coverage (low ECE $`.00370`$ reflects predicting constant abstention payoff $`0.5`$ on $`92.53\%`$ of examples) while 4-bit `BEP` reaches $`.83683`$ utility.

</div>

<div id="tab:repro">

| Command | Environment | Wall time | Verified output |
|:---|:---|---:|:---|
| `./run.sh` | CPU (Python, NumPy, SciPy, pandas, Matplotlib, PyArrow; fetches upstream labels via `inputs.tsv`) | 15.0–25.0 s | Rescores $`7{,}680`$ controlled rows, $`63`$ held-out rows, $`455`$ dev rows, $`1{,}205`$ int64 LP certificates, exact rational deer hull identity; exact match to all 12 archived TSVs plus runtime-verified `decisions.npz` and `probe-optima.npz` |
| `./check-lean.sh` | CPU, offline (Lean 4.33.0, `--trust=0`) | 10.7 s | Type-checks `Margin.lean` (5 axiom-checked theorems) and `Quantitative.lean` (6 axiom-checked theorems); axioms strictly `[propext, Classical.choice, Quot.sound]` |
| `./retrain.sh` | Parallel single-device NVIDIA A100-SXM4-80GB jobs (10 GPU jobs) with local dataset/checkpoint cache | 76.2 s | Rebuilds all 18 weight archives ($`4{,}691`$ arrays), 12 TSVs, and 6 PDF/PNG figures from pinned datasets (`inputs.tsv`) and checkpoint (`checkpoint.txt`); byte-identical weights and figures |

One-command reproduction and formal verification suite from the artifact root (`convex-surrogate-empirical/`). The Lean 4 audit certifies strictly the mathematical theorems in `Margin.lean` and `Quantitative.lean`, separately from the empirical replay and retraining pipelines.

</div>

## References

32

**[1]** Arpit Agarwal and Shivani Agarwal. On consistent surrogate risk minimization and property elicitation. In *Proceedings of the 28th Conference on Learning Theory (COLT)*, PMLR 40:4–22, 2015.

**[2]** Anonymous Authors. Ranking is Not Scoring: From A Permutation Space Perspective. In *International Conference on Learning Representations (ICLR)*, 2027. OpenReview id: `2J9If8LIY9` (submitted August 19, 2026; accepted December 16, 2026).

**[3]** Peter L. Bartlett, Michael I. Jordan, and Jon D. McAuliffe. Convexity, classification, and risk bounds. *Journal of the American Statistical Association*, 101(473):138–156, 2006.

**[4]** Ralph Allan Bradley and Milton E. Terry. Rank analysis of incomplete block designs: I. The method of paired comparisons. *Biometrika*, 39(3/4):324–345, 1952.

**[5]** Christopher J. C. Burges. From RankNet to LambdaRank to LambdaMART: An overview. Technical Report MSR-TR-2010-82, Microsoft Research, 2010.

**[6]** Christopher J. C. Burges, Robert Ragno, and Quoc V. Le. Learning to rank with nonsmooth cost functions. In *Advances in Neural Information Processing Systems (NeurIPS)*, 19:193–200, 2006.

**[7]** Clément Calauzènes, Nicolas Usunier, and Patrick Gallinari. On the (non-)existence of convex, calibrated surrogate losses for ranking. In *Advances in Neural Information Processing Systems (NeurIPS)*, 25:197–205, 2012.

**[8]** Yuzhou Cao, Han Bao, and Bo An. Toward minimal-dimensional convex calibrated surrogate losses for classification with rejection. In *Advances in Neural Information Processing Systems (NeurIPS)*, 39, 2026.

**[9]** Zhe Cao, Tao Qin, Tie-Yan Liu, Ming-Feng Tsai, and Hang Li. Learning to rank: From pairwise approach to listwise approach. In *Proceedings of the 24th International Conference on Machine Learning (ICML)*, pages 129–136, 2007.

**[10]** David Demeter, Gregory Kimmel, and Doug Downey. Stolen probability: A structural weakness of neural language models. In *Proceedings of the 58th Annual Meeting of the Association for Computational Linguistics (ACL)*, pages 2191–2197, 2020.

**[11]** John C. Duchi, Lester W. Mackey, and Michael I. Jordan. On the consistency of ranking algorithms. In *Proceedings of the 27th International Conference on Machine Learning (ICML)*, pages 327–334, 2010.

**[12]** Jessie Finocchiaro, Rafael M. Frongillo, and Bo Waggoner. Embedding dimension of polyhedral losses. In *Proceedings of the 33rd Annual Conference on Learning Theory (COLT)*, PMLR 125:1558–1585, 2020.

**[13]** Jessie Finocchiaro, Rafael M. Frongillo, and Bo Waggoner. An embedding framework for the design and analysis of consistent polyhedral surrogates. *Journal of Machine Learning Research*, 25(63):1–60, 2024.

**[14]** Rafael M. Frongillo and Ian A. Kash. Vector-valued property elicitation. In *Proceedings of the 28th Conference on Learning Theory (COLT)*, PMLR 40:710–727, 2015.

**[15]** Andreas Grivas, Nikolay Bogoychev, and Adam Lopez. Low-rank softmax can have unargmaxable classes in theory but rarely in practice. In *Proceedings of the 60th Annual Meeting of the Association for Computational Linguistics (ACL)*, pages 6738–6758, 2022.

**[16]** Jiachen Jiang, Jinxin Zhou, Peng Wang, Qing Qu, Dustin G. Mixon, Chong You, and Zhihui Zhu. Generalized neural collapse for a large number of classes. In *Proceedings of the 41st International Conference on Machine Learning (ICML)*, PMLR 235:22010–22041, 2024.

**[17]** Drona Khurana, Anish Thilagar, Dhamma Kimpara, and Rafael M. Frongillo. Consistency conditions for differentiable surrogate losses. In *Advances in Neural Information Processing Systems (NeurIPS)*, 38, 2025.

**[18]** Andreas Köpf, Yannic Kilcher, Dimitri von Rütte, Sotiris Anagnostidis, Zhi-Rui Tam, Keith Stevens, Abdullah Barhoum, Duc Minh Nguyen, Oliver Stanley, Richárd Nagyfi, Shahul ES, Sameer Suri, David Glushkov, Arnav Dantuluri, Andrew Maguire, Christoph Schuhmann, Huu Nguyen, and Alexander Mattick. OpenAssistant Conversations: Democratizing large language model alignment. In *Advances in Neural Information Processing Systems (NeurIPS)*, 36 (Datasets and Benchmarks Track), 2023.

**[19]** Panagiotis Koromilas, Theodoros Giannakopoulos, Mihalis Nicolaou, and Yannis Panagakis. Neural collapse by design: Learning class prototypes on the hypersphere. In *Proceedings of the 43rd International Conference on Machine Learning (ICML)*, PMLR 306:60339–60369, 2026.

**[20]** Stephanie Lin, Jacob Hilton, and Owain Evans. TruthfulQA: Measuring how models mimic human falsehoods. In *Proceedings of the 60th Annual Meeting of the Association for Computational Linguistics (ACL)*, pages 3214–3252, 2022.

**[21]** Chris Yuhao Liu, Liang Zeng, Yuzhen Xiao, Jujie He, Jiacai Liu, Chaojie Wang, Rui Yan, Wei Shen, Fuxiang Zhang, Jiacheng Xu, and Yang Liu. Skywork-Reward-V2: Scaling preference data curation via human-AI synergy. In *International Conference on Learning Representations (ICLR)*, 2026.

**[22]** Weiyang Liu, Longhui Yu, Adrian Weller, and Bernhard Schölkopf. Generalizing and decoupling neural collapse via hyperspherical uniformity gap. In *International Conference on Learning Representations (ICLR)*, 2023.

**[23]** Enrique Nueve, Bo Waggoner, Dhamma Kimpara, and Jessie Finocchiaro. Trading off consistency and dimensionality of convex surrogates for multiclass classification. In *Advances in Neural Information Processing Systems (NeurIPS)*, 37, 2024.

**[24]** Vardan Papyan, X. Y. Han, and David L. Donoho. Prevalence of neural collapse during the terminal phase of deep learning training. *Proceedings of the National Academy of Sciences*, 117(40):24652–24663, 2020.

**[25]** Joshua C. Peterson, Ruairidh M. Battleday, Thomas L. Griffiths, and Olga Russakovsky. Human uncertainty makes classification more robust. In *Proceedings of the IEEE/CVF International Conference on Computer Vision (ICCV)*, pages 9617–9626, 2019.

**[26]** Harish G. Ramaswamy and Shivani Agarwal. Convex calibration dimension for multiclass loss matrices. *Journal of Machine Learning Research*, 17(14):1–45, 2016.

**[27]** Harish G. Ramaswamy, Ambuj Tewari, and Shivani Agarwal. Consistent algorithms for multiclass classification with an abstain option. *Electronic Journal of Statistics*, 12(1):530–554, 2018.

**[28]** Benjamin Recht, Rebecca Roelofs, Ludwig Schmidt, and Vaishaal Shankar. Do ImageNet classifiers generalize to ImageNet? In *Proceedings of the 36th International Conference on Machine Learning (ICML)*, PMLR 97:5389–5400, 2019.

**[29]** Seinari Research. Exact prediction dimension of convex surrogates. Companion technical report and Lean 4 library (`convex-surrogate-complexity`), 2026.

**[30]** Seinari Research. Convex surrogate dimension under additive Bayes regret. Companion technical report and Lean 4 library (`convex-surrogate-approx`), 2026.

**[31]** Seinari Research. Exact convex surrogate dimensions for tail risk, selective prediction, and pairwise preference learning. Companion technical report and Lean 4 library (`convex-surrogate-targets`), 2026.

**[32]** Ambuj Tewari and Peter L. Bartlett. On the consistency of multiclass classification methods. *Journal of Machine Learning Research*, 8(36):1007–1025, 2007.

**[33]** Tong Zhang. Statistical behavior and consistency of classification methods based on convex risk minimization. *Annals of Statistics*, 32(1):56–85, 2004.

**[34]** Zhihui Zhu, Tianyu Ding, Jinxin Zhou, Xiao Li, Chong You, Jeremias Sulam, and Qing Qu. A geometric analysis of neural collapse with unconstrained features. In *Advances in Neural Information Processing Systems (NeurIPS)*, 34:29820–29834, 2021.
