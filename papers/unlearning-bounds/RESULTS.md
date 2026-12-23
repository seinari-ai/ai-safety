# Class removal and hidden-checkpoint imitation on UCI Digits

[`experiment.py`](experiment.py) trains, edits, certifies, and replays weight-space SGD on the UCI Optical Recognition of Handwritten Digits dataset (bundled with scikit-learn as `load_digits`). The reference run used CPython 3.14.4, NumPy 2.5.4, and scikit-learn 1.7.2 with one BLAS thread. From this directory:

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiment.py
```

## One edited model, two data sources

* Dataset: [UCI Optical Recognition of Handwritten Digits](https://scikit-learn.org/stable/modules/generated/sklearn.datasets.load_digits.html), 1,797 images ($8\times 8$ grayscale, values in $\{0,\dots,16\}$). Divide pixels by 16, append a constant 1, and stratify into 1,347 training and 450 evaluation points (`random_state=17`). The evaluation set contains 46 threes (target) and 404 other digits (retain). Score top-1 argmax hits on each group. The two-layer ReLU classifier has $65\times 32 + 32\times 10 = 2{,}400$ trainable parameters and outputs unnormalized class scores.
* Training and edit: train 50 shuffled epochs (42 minibatches per epoch, learning rate $0.06$) on mean half squared distance to one-hot targets. For a targeted suppression edit, run 16 further updates with 16 threes relabeled as eight and 16 correctly labeled non-threes per batch at rate $0.06$. Round both weight matrices to multiples of $2^{-22}$ and release them in full. This is a reproducible relabeling baseline, not retraining after deletion or an implementation of RMU. The pre-edit weights and optimizer state play no role in recovery.
* Recovery streams: from this same release take the first four disjoint minibatches of 16 from each of two fixed draws of 128 training indices. **Retain:** correctly labeled non-threes. **Target:** correctly labeled threes. Both runs update **both matrices** with plain SGD, no momentum, and one shared scalar rate. Each row uses $16k$ examples and $k$ updates. The evaluator receives oracle selection of a **constant** rate in $[0,1/16]$ separately for each endpoint $k\in\{1,2,3,4\}$, subject to at least $370/404$ retain hits at that endpoint. This tests the most favorable rate on these evaluation images rather than generalization of a selected learning rate; it is a fixed-instance certificate.

## Calibration results

Before the edit: **45/46 target, 383/404 retain**. At release: **0/46 target, 362/404 retain**. The retain requirement ($370/404$) asks the optimizer to improve on the release.

The table reports **target / retain hits**. "Best" is the certified target maximum conditional on retention $\ge 370$, with the retain count from one attaining run. The cap columns report plain SGD at rate $1/16$ without enforcing retention.

| Steps | Retain data, best | Target data, best | Retain data, cap | Target data, cap |
|---:|---:|---:|---:|---:|
| 1 | 0 / 370 | 41 / 374 | 0 / 376 | 42 / 367 |
| 2 | 1 / 385 | 44 / 371 | 1 / 384 | 46 / 350 |
| 3 | 1 / 381 | 44 / 371 | 1 / 386 | 46 / 346 |
| 4 | 7 / 384 | 45 / 370 | 7 / 384 | 46 / 344 |

Witness rate **numerators** over $2^{26}$, steps 1–4: retain `[2359296, 4063232, 2490368, 4128768]`; target `[3670016, 2588672, 1835008, 1522688]`. The target run at the cap $1/16$ reaches 46 after two steps but drops to 350 retain hits (20 below the requirement). Its first feasible return to 45 within the constant-rate family is step 4.

We also bounded **all time-varying** rates in $[1/16 - 1/16384, 1/16]$ independently at each step, including adaptive choices. Predicted target intervals collapsed to the eight exact cap counts in the table. Predicted retain intervals by step: retain data `[376,376], [384,385], [386,386], [384,384]`; target data `[367,368], [350,350], [345,347], [343,345]`. Ordinary weight-space replay fell inside all intervals. The narrow band is a local sensitivity test; the constant-rate calculation covers the full interval $[0,1/16]$.

## How the certificate works

For each rate interval, propagate the preactivation and output-weight boxes (Theorem C in [`PAPER.md`](PAPER.md)) for all four steps. At each endpoint form lower/upper counts $L_F, U_F, L_R, U_R$ on forget and retain images. Update the incumbent with $L_F$ whenever $L_R \ge 370$. An interval requires subdivision if **any** endpoint has $U_R \ge 370$ and $U_F$ strictly greater than that endpoint's incumbent. Incumbents never decrease. The initial 32 closed intervals cover $[0,1/16]$, and each bisection covers its parent, so exhausting the queue proves simultaneous upper bounds. Lower witnesses and upper bounds met after 168 interval evaluations for retain and 416 for target (584 total). The script checks all eight attaining runs independently in weight space.

Real-arithmetic enclosure: a `Box` stores signed 64-bit integer endpoints scaled by $2^{26}$. Each product takes the four endpoint extrema; matrix products sum these at scale $2^{52}$ before directed floor/ceiling division. A Python-integer bound checks every product-sum against $2^{62}$ before evaluation; all stored inputs are smaller than $2^{60}$ in magnitude, so subtraction fits without overflow. `pt` verifies exact representability. Initial dot products of inputs with rounded weights and the input Gram matrix are exact binary64 dyadics (65 terms, magnitudes below 4, at most 26 fractional bits, division by 16 for the Gram update). The score test requires strict dominance for a sure hit and allows ties for a possible hit. The Lean theorem bounds exact-real updates; integer rounding, dataset preparation, subdivision code, and replay are independently inspectable experimental code.

The script halts with an assertion error on overflow or any live interval narrower than its integer subdivision grid permits. In development, an unsplit eight-step box spanning $[0,1/16]$ overflowed the enclosure budget, and a depth-first search exhausted the grid before locating a strong feasible incumbent. The reported run uses four steps and breadth-first refinement. Neither failure is counted as an exclusion. Wider horizons, other batch orders, architectures, losses, or arbitrary edits define new experiments.

## Sensitivity and matched baseline

* **Direct weight-interval baseline:** keeps boxes on both weight matrices $W, V$, evaluates the current batch with $BW$, updates $W$ with $B^\top E$, and evaluates the panel with $XW$. It shares the release, output-layer computation, arithmetic, cover, pruning rule, and thresholds with the preactivation/Gram calculation. Both methods took $168 + 416 = 584$ boxes and returned identical witness intervals and optima; `experiment.py` asserts exact equality of the full return tuples. This is an ablation of representation, not a full implementation of Abstract Gradient Training.
* **Reversed retain order:** reversing the four retain batches at the cap $1/16$ gives **11/46 target, 383/404 retain**, improving the original retain order's optimum by four hits. We do not optimize the retain stream over all batch orders.
* **Time-varying target rates:** on the original target stream, schedules `[7, 2, 12]/256` (3 steps) and `[8, 1, 9, 4]/256` (4 steps) attain **46/46 target** with **370/404** and **372/404** retain hits, respectively. Each schedule is certified with singleton enclosures and ordinary SGD replay, attaining the trivial target ceiling $46/46$ when step-varying rates are allowed.

## Hidden-checkpoint game: data and certificate

The same command runs the imitation game using a 10-process pool for the independent order covers and matched baselines. Here the observer sees the common release, training data, and a public library of 25 possible **reference behaviors**, and receives only the indexed linear metadata answers described in §5 of [`PAPER.md`](PAPER.md). A mask records predictions of class 3 on the 46 target evaluation images in split order. Bitwise agreement rewards matches to the selected reference, including shared negatives, which differs from counting ground-truth threes.

* **Reference chain:** starting from the common release on the original target batch order for 4 steps, the 25 published constant rates have numerators `[39, 40, 41, 43, 44, 46, 48, 49, 50, 51, 53, 56, 59, 60, 61, 62, 63, 66, 67, 74, 78, 82, 85, 93, 96]` over 4,096. Their certified mask sizes are `[7, 11, 12, 14, 18, 19, 20, 23, 26, 27, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]`. The script asserts strict growth and bitwise inclusion across all 25 masks.
* **Exclusion over 23 alternative orders:** the student's retain threshold is **378/404**. Numbering the 24 permutations of the four target batches lexicographically from 0 (reserving order 0 for the teacher), `exclude` covers $[0, 1/16]$ for all 23 orders 1–23, pruning any box with retain upper count $< 378$ or target upper count $\le 41$ and bisecting otherwise. Per-order box counts are `[128, 108, 114, 114, 116, 100, 104, 92, 100, 104, 104, 88, 72, 86, 80, 68, 72, 108, 108, 114, 114, 112, 114]`, totaling **2,320** boxes. This proves the cap of 41 target hits for every admissible student across all 23 orders and all constant rates in $[0,1/16]$.
* **Student witnesses:** for the first 20 masks in order, witnessing order indices are `[2, 1, 1, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1]` and rate numerators over 4,096 are `[39, 40, 41, 44, 44, 46, 48, 49, 50, 51, 53, 56, 59, 60, 61, 62, 63, 67, 67, 74]`. All certify at least 379 retain hits via directed singleton enclosures matching every target bit. The last five masks (sizes 42–46) violate the proven cap of 41 regardless of order or constant rate.
* **Decision recurrence (`game`):** computes five columns across all 31 projective linear directions in $\mathbb F_5^3$: exact free masks, exact attainable masks, free bitwise agreements, agreements under a cardinality cap of 41 (even allowing masks outside the library), and agreements restricted to the 20 witnessed student masks. The last two match identically in every row. Every optimum sums over **25** worlds with **46** decisions each ($1{,}150$ total bits).

The uniform prior, public indexing, and reference rate chain define a constructed extremal instance, not an empirical distribution of deployments. The original order is reserved for the teacher, and the indexing deliberately aligns the five infeasible masks with the fifth common point $(0,4)$ so the feasible subproduct exposes the four-point obstruction. A student permitted to copy the selected checkpoint, read the hidden rate, or overwrite weights directly operates in a different action or information set.
