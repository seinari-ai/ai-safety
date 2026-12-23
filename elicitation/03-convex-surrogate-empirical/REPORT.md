# What breaks when a neural head loses one coordinate?

**All six tasks showed a sharp drop in regret on deliberately difficult pairs. Three showed a clear gain on natural data.** The largest surprise came from the image classifier: a least-squares compression made deer impossible to select outright. Changing the missing direction, at identical width and training budget, restored deer recall from **0% to 80.5%** on 2,000 fresh CIFAR-10.1 images.

[Replay and methods](REPLAY.md) · [Initial design](DESIGN.md) · [External prediction](CONFIRM.md) · [All test scores](results/heads.tsv) · [Lean foundations](../06-convex-surrogate-complexity/PROOF_NOTE.md)

## 1. A prediction that survived a dataset change

We trained 32→64→8 ReLU heads to estimate eight linear summaries of human class votes. The training SVD minimizes squared reconstruction error for the centered class scores. **86.96% of its omitted direction’s squared norm fell on deer.** The deer column of the 8×10 decoder lies strictly inside the simplex of the other nine columns. The [exact rational coefficients](results/deer.tsv) are positive and sum to one. Thus for *any* report its deer score is a weighted average of the other nine scores. A tie for first requires a ten-way tie, which the fixed first-index rule resolves to airplane. More training cannot fix this decoder.

On CIFAR-10H it made zero deer predictions in 15,000 decisions. Even supplying the true vote vectors to the encoder lost all 300 deer modes. After seeing this failure we [specified](CONFIRM.md) a different width-eight code and predicted the direction of the change on CIFAR-10.1 **before scoring that panel**. Split labels by parity and center within each group of five. Each class now contributes 10% of the omitted direction’s energy. We changed the code and retrained with the same feature extractor, seeds and selection procedure.

![Omitted energy, external recall by class and accuracy](figures/basis.png)

**External accuracy rose from 70.78% to 77.09%**, a paired gain of 6.31 points [4.97, 7.65]. Deer recall gained 80.50 points [75.30, 85.60] on 200 deer images. The nine-coordinate code reached 77.84%, ahead of the balanced code by 0.75 points [0.29, 1.21]. A random eight-coordinate control reached 76.29%, ten-logit cross-entropy 77.43%, and the frozen reference 78.15%. Each width-eight head learned 520 output parameters; width nine learned 585. [All classes, seeds averaged](results/external.tsv) · [Vector figure](figures/basis.pdf)

### Why balance works: a sharp theorem

For **K = 2m ≥ 4** classes, write the gap as the largest probability minus the second largest. [Margin.lean](Margin.lean) proves:

* Every linear measurement into fewer than K−1 coordinates identifies two distributions with distinct unique winners, **both with gap at least 2/(K+4)**. Any decoder fails on one.
* K−2 within-group contrasts suffice on **all** laws with gap **strictly greater** than 2/(K+4). A convex squared loss is calibrated there and every conditional minimizer decodes correctly.

The lower result covers linear means with arbitrary links. For unrestricted convex losses on the entire simplex the exact threshold is K−1. The upper construction compares each probability with its own group average. The lower proof takes a zero-sum kernel vector, splits it into positive and negative parts and adds the same pair of peak bonuses to both laws (canceling in their difference) to create distinct, well-separated winners without changing the shared measurement.

For ten labels the bound is **1/7**. At equality, put one unit on every even label in one law and on every odd label in the other, then add one unit at both 0 and 1 in each law and divide by seven. Winners 0 and 1 give the same eight coordinates. On CIFAR-10H, **2,983/3,000** empirical laws exceed 1/7; the balanced conditional means recovered a valid winner on **3,000/3,000**. The trained network scored 84.90% expected vote accuracy. These measure different errors: compression versus predicting the compressed coordinates from pixels. [Gap diagnostics](results/margin.tsv) · [Related work on low-noise embeddings, NeurIPS 2024](https://proceedings.neurips.cc/paper_files/paper/2024/hash/ba9e6976157ee25a10c2e9d95102590f-Abstract-Conference.html)

## 2. Controlled test of six exact dimensions

The exact dimension **r** is the minimum number of real report coordinates for a convex surrogate to recover the target uniformly over the stated laws. It concerns conditional risks. A neural network may fit a restricted sample below r or miss the conditional optimum above it.

We constructed positive laws around a complete tie and trained on their conditional means. For each task and design, the width r−1 SVD drops a direction. Test pairs move in opposite directions along it, plus the same small transverse offset. Their optimal narrow reports coincide, their preferred actions differ, and the same pairs test every width. We built the pairs from training geometry before evaluating the networks. Ordinary test directions were independently drawn. The main table uses equal scale in utility space; the raw-law and random-code controls are below.

![Range-normalized regret by width for six ranking, preference and classification tasks](figures/cliff.png)

**Learned ReLU heads.** Regret is best expected utility minus chosen utility. Percentages divide each example’s regret by its best-to-worst spread before averaging. The interval is a paired 95% bootstrap over 20 training designs. The last column gives unscaled mean regret, exposing the narrower utility range for reciprocal rank.

| Task | r | r−1 | r | Drop in points [95%] | Raw regret, r−1 → r |
|:--|--:|--:|--:|--:|--:|
| Binary NDCG | 3 | 47.012% | 0.00063% | 47.01 [46.72, 47.27] | .02763 → 3.59e−7 |
| Mean AP | 8 | 46.959% | 0.03119% | 46.93 [46.09, 47.76] | .00318 → 2.03e−6 |
| MRR | 11 | 47.454% | 0.04351% | 47.41 [45.73, 48.96] | .00124 → 1.04e−6 |
| Borda winner | 3 | 46.946% | 0.00091% | 46.95 [46.39, 47.43] | .12217 → 2.16e−6 |
| Kemeny agreement | 6 | 47.021% | 0.00763% | 47.01 [46.28, 47.81] | .05344 → 6.97e−6 |
| Ten-class mode | 9 | 47.296% | 0.04209% | 47.25 [46.25, 48.28] | .04358 → 3.68e−5 |

All six drops had the predicted sign on **20/20 designs each**. The exact one-sided sign-test p-value is 2⁻²⁰ per task, **5.72×10⁻⁶** after multiplying by six. Across the full experiment, the scheduled grid ran 1,920 learned blind heads for 1,024 AdamW steps each; because NDCG, Borda and Mode have constant nonzero singular values, the utility and mass geometries coincide on those three tasks, leaving 1,440 distinct blind fits (the mass control adds distinct designs on MAP, MRR and Kemeny). On the table’s width-r stress panel they still made **387/15,360** suboptimal choices. With the representation supplied, least-squares ReLU heads achieved **0/2,088,960** suboptimal choices at widths r and r+1 across all conditions, counting repeated evaluations of shared examples. A utility gap above 10⁻¹² counts as a miss.

**Limits and controls.** Ordinary examples at r−1 lost 2.52–10.56% of the available range in the main geometry. Random frames also gave 20/20 stress wins for each task. With equal scale in probability space instead, learned MRR stress regret fell from 57.66% to **9.73%** at r; ordinary MRR fell from 0.125% to 0.064%. Weak utility directions amplify estimation error. [All contrasts](results/stress.tsv) · [Raw curves](results/curves.tsv) · [Vector figure](figures/cliff.pdf)

[Quantitative.lean](Quantitative.lean) proves a stronger worst-case obstruction than an incorrect decision: on a rich family with both rays in every direction around a positive tie, below r some law allows reports arbitrarily close to the surrogate infimum that lose **at least half** the available utility range (non-vacuous whenever no law in the family is completely tied, proved explicitly in `half_failure_nonvacuous`). This covers convex report domains, finite conditional risks and arbitrary links. The theorem concerns a worst law, whereas the plot averages shifted pairs. The exact compressed means coincide to 1.14×10⁻¹³; for every observed pair below r, the cheapest shared decision lost at least 44.00% of the available range averaged over the pair’s two endpoints (46.92% mean across pairs; 44.80% mean of per-design minima in `cliff.tsv`). Fitted networks can output different reports on the two inputs.

## 3. Transfer to real questions, preferences and votes

The text heads use **the same frozen Skywork Reward V2 Qwen3 0.6B** in BF16. TruthfulQA MC2 supplies 157 held-out four-answer lists. OpenAssistant supplies 419 held-out three-reply roots, hence Borda r=2 and Kemeny r=3 here. CIFAR-10H contributes 3,000 held-out human vote distributions. Every trainable method sees the same 32 features per example, five starts and eight development settings. Intervals pair questions, roots or images after averaging starts.

![Direct width comparisons and development-selected competitors](figures/transfer.png)

| Target | Exact-width score | Gain vs r−1 | Best dev baseline: test | Gap, ours / baseline | ECE, ours / baseline | Output weights incl. bias |
|:--|--:|--:|:--|--:|--:|--:|
| NDCG | .8560 | +2.49 pts | ListNet .8580 | .0739 / .0719 | .0475 / .0438 | 195 / 260 |
| Mean AP | .8277 | +0.22 | ListNet .8248 | .1023 / .1051 | .0558 / .0468 | 520 / 260 |
| MRR | .8379 | −0.06 | ListNet .8423 | .0920 / .0877 | .0514 / .0446 | 715 / 260 |
| Borda winner accuracy | .5671 | +8.16 | Joint CE .5862 | .2907 / .2761 | .0343 / .0359 | 130 / 390 |
| Kemeny pair agreement | .7055 | +0.75 | Joint CE .7020 | .2945 / .2980 | .0150 / .0268 | 195 / 390 |
| Vote accuracy | .8500 | +7.07 | Frozen CNN .8556 | .1079 / .1024 | .0111 / .0175 | 585 / 0 added |

NDCG, Borda and mode gained at r. The other three paired intervals cross zero. The r−1 fitted codes for AP, MRR and Kemeny preserved an optimal action on **every individual relevance vector or complete order** when fed directly. Mixed conditional laws can still defeat these codes. The text gaps compare to each observed outcome in hindsight; Borda gap uses win rate against a random opponent, while its score uses winner accuracy. Population text Bayes risks are unknown. Image gaps compare directly to the vote-law oracle. ECE measures predicted score after development calibration.

The exact-width codes had **zero clear wins over the development-selected baselines**. For example, LambdaRank achieved .8681 NDCG and .8403 MAP, Joint CE reached .8441 MRR, and Bradley–Terry scored .5671 winner accuracy and .6996 agreement. The ten-logit CE and one-vs-all hinge heads reached .8476 and .8493 vote accuracy, while the random eight-coordinate Haar control reached .8396 on CIFAR-10H (ahead of fitted SVD width 8 at .7794). [Full results](results/heads.tsv) · [Paired intervals](results/paired.tsv) · [Direct projection test](results/projection.tsv) · [Vector figure](figures/transfer.pdf)

## 4. Half-cost rejection: an optimization failure

Three coordinates **suffice** for a calibrated convex loss; the known lower bound here is two. We compared the literal signed probe with its pointwise optimum. Exact integer primal–dual checks certified **1,205 distinct vote tables covering all 3,000 images**. The optimal reports chose Bayes actions throughout, with utility **.95832**. Fifteen images strictly favored rejection and two tied it with a class.

| Method | Report width | Utility | Gap | Coverage | ECE |
|:--|--:|--:|--:|--:|--:|
| Frozen CNN | 10 | .86248 | .09584 | 96.93% | .00836 |
| CE | 10 | .85504 | .10328 | 91.39% | .00919 |
| One-vs-all hinge | 10 | .85054 | .10778 | 89.53% | .01062 |
| Binary encoded predictions | 4 | .83683 | .12149 | 80.41% | .00690 |
| Signed probe | 3 | .50544 | .45288 | 7.47% | .00370 |
| Pinned endpoints | 3 | .85558 | .10273 | 100% | .01219 |

Under the matched 768-step budget, the signed probe learned to reject almost everything while still climbing on development utility at step 768 (46/56 trainable natural-transfer heads selected step 768; longer training or coordinate rescaling remain untested). Its small ECE reflects the known payoff of rejection. Fixing the two endpoints to the CNN’s top two labels and learning the sign never learned to abstain: it stayed at 100% coverage and yielded exactly the frozen top-one decisions on all 15,000 trials. That restriction uses the CNN’s logits at prediction time and learns one scalar. [LP checks and excess risk](results/probe.tsv)

**Practical test:** before training a compressed report, feed every pure outcome through its encoder and decoder, then check plausible mixtures near a tie. A decoder that cannot select an entire class is a design error. A safe width buys a conditional guarantee; a useful trained head also needs a well-conditioned representation and an optimizer that reaches it.
