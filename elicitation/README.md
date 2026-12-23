# Property Elicitation and Convex Surrogate Dimension

Six research papers establishing exact geometric characterizations, sharp dimension thresholds, and empirical transfer behavior for property elicitation and convex surrogate losses. Every main finite theorem across all six papers is machine-checked in Lean 4 (`v4.33.0`) under `--trust=0` using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with the few unformalized asymptotic corollaries and analytic remarks explicitly flagged in each paper.

## Papers

| # | Directory | Title | Paper | Key Results | Formalization |
|:-:|-----------|-------|-------|-------------|---------------|
| 1 | [01-universal-elicitation](01-universal-elicitation/) | *When Does Cancellation Characterize Property Elicitation?* | [PDF](01-universal-elicitation/PAPER.pdf) · [TeX](01-universal-elicitation/PAPER.tex) · [MD](01-universal-elicitation/PAPER.md) | Strict hierarchy $\mathbf{G}\Rightarrow\mathbf{S}\Rightarrow\mathbf{I}\Rightarrow\mathbf{C}$; evenly convex separation criterion; boundary counterexample on closed $\Delta_9$; collapse on open simplices, lines, and countably controlled families | `Universal` (`--trust=0`) |
| 2 | [02-elicitation-dimension](02-elicitation-dimension/) | *The Identifiable Elicitation Dimension of Polynomial Targets* | [PDF](02-elicitation-dimension/PAPER.pdf) · [TeX](02-elicitation-dimension/PAPER.tex) · [MD](02-elicitation-dimension/PAPER.md) | Exact polynomial dimension $e_U(P)=g_x(P)=\dim\operatorname{span}\{DP_i(z)\}$; universal germ additivity $g_{(a,b)}(G\oplus H)=g_a(G)+g_b(H)$; $3m$ twist transport; 4-outcome Bayes-risk counterexample | `EDim` (`--trust=0`) |
| 3 | [03-convex-surrogate-empirical](03-convex-surrogate-empirical/) | *Convex Calibration Thresholds in Neural Prediction Heads: Margin Bounds, Basis-Induced Class Erasure, and Empirical Transfer* | [PDF](03-convex-surrogate-empirical/PAPER.pdf) · [TeX](03-convex-surrogate-empirical/PAPER.tex) · [MD](03-convex-surrogate-empirical/PAPER.md) | Sharp $2/(K+4)$ margin threshold for linear compressions; $1/2$-spread failure below $r$; CIFAR-10H/CIFAR-10.1 deer erasure ($0\%\to 80.5\%$ recall, $+6.31$ pts accuracy with balanced $d=8$); controlled stress cliffs & TruthfulQA/OASST1/CIFAR-10H transfer | `Margin`, `Quantitative` (`--trust=0`) + Python/PyTorch |
| 4 | [04-convex-surrogate-targets](04-convex-surrogate-targets/) | *Exact Convex Surrogate Dimensions for Tail Risk, Selective Prediction, and Pairwise Preference Learning* | [PDF](04-convex-surrogate-targets/PAPER.pdf) · [TeX](04-convex-surrogate-targets/PAPER.tex) · [MD](04-convex-surrogate-targets/PAPER.md) | $\mathrm{CVaR}_\alpha$/spectral risk exact dimension $\kappa+1$ on convex domains vs. $3$ on full $\mathbb{R}^2$ over all integrable laws; selective prediction $\min(n-1,2m)$ staircase & top-$k$ jump to $n-1$; connected pairwise/Best-of-$N$ dimension $n-1$ | `TargetReports` (`--trust=0`) |
| 5 | [05-convex-surrogate-approx](05-convex-surrogate-approx/) | *Convex Surrogate Dimension under Additive Bayes Regret* | [PDF](05-convex-surrogate-approx/PAPER.pdf) · [TeX](05-convex-surrogate-approx/PAPER.tex) · [MD](05-convex-surrogate-approx/PAPER.md) | Marked-hull characterization of $D_\varepsilon$; factor-two inradius breakpoint; MRR $\varepsilon_n\to 0$ superpolynomial phase transition ($2^{\Omega(\log^2 n)}$–$2^{O(\sqrt{n})}$ at $\varepsilon=1/n$, contrasting with fixed-$\varepsilon$ polynomial bounds including *Ranking is Not Scoring*, ICLR 2027); MAP drop to linear $\Theta_\varepsilon(n)$; mode/top-$k$/abstention/DCG | `Approx` (`--trust=0`) |
| 6 | [06-convex-surrogate-complexity](06-convex-surrogate-complexity/) | *Exact Prediction Dimension of Convex Surrogates* | [PDF](06-convex-surrogate-complexity/PAPER.pdf) · [TeX](06-convex-surrogate-complexity/PAPER.tex) · [MD](06-convex-surrogate-complexity/PAPER.md) | Off-promise deleted-center flat obstruction & one-mark lower-hull/Helly characterization; deleted-tie/off-promise & Lean 4 persistence of binary ranking dimensions NDCG ($n-1$), MAP ($n+\binom{n}{2}-2$), MRR ($2^n-n-1$) (full-simplex formulas from *Ranking is Not Scoring*, ICLR 2027), plus hypergraph agreement & Borda ($n-c$) vs. Kemeny ($|E(G)|$); $3$-dim half-cost rejection probe; $2$-dim bounded $\mathrm{CVaR}_\alpha$ | `ConvexReports` (`--trust=0`) |

## Lean 4 Verification (`--trust=0`)

All six formalizations share a single pinned Lean 4.33.0 + Mathlib workspace at the repository root ([lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json)).

### Prerequisites

- [elan](https://github.com/leanprover/elan) (automatically installs `leanprover/lean4:v4.33.0` from `lean-toolchain`)
- GNU `make` and `git` (used by Papers 01 and 02 verification scripts)

### Verify All Six Papers

```sh
# 1. Fetch prebuilt Mathlib 4.33.0 oleans once at the repository root
lake exe cache get

# 2. Build and audit all six Lean 4 developments under --trust=0
./verify-lean.sh
```

### Verify Individual Papers

After running `lake exe cache get` once at the repository root:

```sh
# Paper 01: Universal Elicitation (Universal + prerequisites)
./01-universal-elicitation/check

# Paper 02: Elicitation Dimension (EDim + pinned Brouwer source dependency)
./02-elicitation-dimension/verify.sh .

# Paper 03: Empirical Margin & Quantitative Bounds
./03-convex-surrogate-empirical/check-lean.sh

# Paper 04: Exact Convex Surrogate Dimensions for Targets (TargetReports)
lake build TargetReports && lake env lean --trust=0 04-convex-surrogate-targets/Audit.lean

# Paper 05: Convex Surrogate Dimension under Additive Bayes Regret (Approx)
lake build Approx && lake env lean --trust=0 05-convex-surrogate-approx/Audit.lean

# Paper 06: Exact Prediction Dimension of Convex Surrogates (ConvexReports)
lake build ConvexReports && lake env lean --trust=0 06-convex-surrogate-complexity/Audit.lean
```

Every `Audit.lean` checks every theorem and helper declaration in its import closure for zero custom axioms, zero `sorry`/`admit`/`native_decide`, and standard logical axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Reproducing Paper 03 Experiments & Figures (Python / PyTorch)

Paper 03 ([03-convex-surrogate-empirical/](03-convex-surrogate-empirical/)) includes both a fast CPU replay from archived model weights/features (`weights/`, `results/*.tsv`, `figures/`, with zero third-party dataset rows, labels, or votes redistributed) and a full from-scratch GPU retraining pipeline using public datasets.

### 1. Fast CPU Replay & Figure Reproduction (~21 s, no GPU required)

Fetches the 5 pinned upstream label files listed in [inputs.tsv](03-convex-surrogate-empirical/inputs.tsv) (requires `pyarrow`), generates `results/decisions.npz` and the exact integer primal-dual LP certificate `results/probe-optima.npz` at runtime, recomputes every result table (`results/*.tsv`), exact rational barycentric deer-erasure identity (`results/deer.tsv`), and all three paper figures (`figures/basis.{pdf,png}`, `figures/cliff.{pdf,png}`, `figures/transfer.{pdf,png}`), then verifies exact equality against the checked-in archive:

```sh
cd 03-convex-surrogate-empirical
pip install -r requirements.txt
./run.sh
```

Pass an explicit output directory if you want to keep the regenerated tables and figures in a chosen path:

```sh
./run.sh ./replay-out
```

### 2. Full From-Scratch GPU Retraining (CIFAR-10 / CIFAR-10H / CIFAR-10.1, TruthfulQA MC2, OpenAssistant 1)

Requires a CUDA GPU and PyTorch + Transformers + PyArrow + Pillow (listed in [requirements.txt](03-convex-surrogate-empirical/requirements.txt)). All eight public datasets are downloaded and byte-length verified from [inputs.tsv](03-convex-surrogate-empirical/inputs.tsv); the frozen reward model `Skywork/Skywork-Reward-V2-Qwen3-0.6B` is loaded at the exact commit pinned in [checkpoint.txt](03-convex-surrogate-empirical/checkpoint.txt) (or from a local snapshot directory via `REWARD_MODEL_DIR=/path/to/snapshot`):

```sh
cd 03-convex-surrogate-empirical
pip install numpy scipy pandas matplotlib torch transformers tokenizers safetensors pyarrow pillow
./retrain.sh
```

See [03-convex-surrogate-empirical/REPLAY.md](03-convex-surrogate-empirical/REPLAY.md) for the complete experimental protocol, dataset splits, and hardware/environment notes.

## Building Paper PDFs from LaTeX

Each paper folder contains a compiled `PAPER.pdf` alongside its source `PAPER.tex` (and `PAPER.md`). To rebuild any paper locally with `pdflatex` (TeX Live 2024+):

```sh
cd 03-convex-surrogate-empirical   # or any 01-.. through 06-.. directory
pdflatex PAPER.tex && pdflatex PAPER.tex
```

## License & Third-Party Notices

### Repository Licenses

- **Code, Lean 4 proofs, scripts, and build tooling ([LICENSE](LICENSE)):** Licensed under the **Apache License, Version 2.0** (`Apache-2.0`), covering all `.lean` formalizations, `lean-audit/`, `verify-lean.sh`, Paper 03 Python/shell scripts, and Lake/build configuration files, except where third-party notices below apply.
- **Papers, figures, companion notes, and precomputed numerical tables/weights ([LICENSE-PAPERS](LICENSE-PAPERS)):** Licensed under **Creative Commons Attribution 4.0 International** (`CC BY 4.0`), covering the six manuscripts (`01..06/PAPER.{pdf,tex,md}`), companion notes (`*.md`), figures (`03-convex-surrogate-empirical/figures/`), and precomputed numerical archives and result tables (`03-convex-surrogate-empirical/{results,weights}/`), **excluding `03-convex-surrogate-empirical/weights/cifar.weights.npz`** (see below).
- **Paper 03 CIFAR-10H readout weights ([LICENSE-CC-BY-NC-SA-4.0](LICENSE-CC-BY-NC-SA-4.0)):** `03-convex-surrogate-empirical/weights/cifar.weights.npz` is excluded from `CC BY 4.0` and is licensed under **Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International** (`CC BY-NC-SA 4.0`). Attribution: trained on the CIFAR-10H human vote dataset ([`jcpeterson/cifar-10h`](https://github.com/jcpeterson/cifar-10h/tree/389f22d9d300ec71a4c44735d46f550c94b957ab); Joshua C. Peterson, Ruairidh M. Battleday, Thomas L. Griffiths, and Olga Russakovsky, *Human uncertainty makes classification more robust*, ICCV 2019, `CC BY-NC-SA 4.0`). Changes made: MLP readout weights trained on the 5,000-image `split == 0` partition using frozen CIFAR-10 CNN features (`03-convex-surrogate-empirical/experiment.py`); no raw CIFAR-10H votes, labels, or images are redistributed.

### Third-Party Attributions

- **Vendored `TauCeti` modules (Apache-2.0):** `04-convex-surrogate-targets/TargetReports/TauCeti/` includes three adapted Borsuk–Ulam modules (`BorsukUlam.lean`, `Flag.lean`, `Lattice.lean`) derived from [`TauCetiProject/TauCeti`](https://github.com/TauCetiProject/TauCeti/tree/f37dc3d0950ab157386efe9387f2420642186724) (commit `f37dc3d0950ab157386efe9387f2420642186724`), licensed under the Apache License 2.0 (see [TargetReports/TauCeti/LICENSE](04-convex-surrogate-targets/TargetReports/TauCeti/LICENSE)).
- **Fetched `math-xmum/Brouwer` dependency (MIT):** `02-elicitation-dimension/verify.sh` fetches four Lean 4.33 source files at verification time from [`math-xmum/Brouwer`](https://github.com/math-xmum/Brouwer/tree/f9dc162170e8711f78059a87edcd38ffc44a1bfb) (commit `f9dc162170e8711f78059a87edcd38ffc44a1bfb`), licensed under the MIT License.
- **Lean 4 & Mathlib4 (Apache-2.0):** The shared workspace builds against Lean 4 v4.33.0 and Mathlib4 ([lean-toolchain](lean-toolchain), [lake-manifest.json](lake-manifest.json)), licensed under the Apache License 2.0.
- **Paper 03 upstream model and datasets:** `./run.sh` downloads the pinned upstream evaluation label/vote files at run time, and full GPU retraining (`./retrain.sh`) additionally downloads the frozen reward model [`Skywork/Skywork-Reward-V2-Qwen3-0.6B`](https://huggingface.co/Skywork/Skywork-Reward-V2-Qwen3-0.6B/tree/8c14a4e9e6321deaf572544339b16b8d6bbe8886) (Apache-2.0, pinned in [checkpoint.txt](03-convex-surrogate-empirical/checkpoint.txt)) and full datasets from their official public sources listed in [03-convex-surrogate-empirical/inputs.tsv](03-convex-surrogate-empirical/inputs.tsv): [`TruthfulQA`](https://huggingface.co/datasets/truthfulqa/truthful_qa) (`truthfulqa/truthful_qa`, Apache-2.0), [`OASST1`](https://huggingface.co/datasets/OpenAssistant/oasst1) (`OpenAssistant/oasst1`, Apache-2.0), [`CIFAR-10H`](https://github.com/jcpeterson/cifar-10h) (Peterson et al., **CC BY-NC-SA 4.0**), [`CIFAR-10`](https://www.cs.toronto.edu/~kriz/cifar.html) (Krizhevsky, no stated license / Tiny Images terms), and [`CIFAR-10.1`](https://github.com/modestyachts/CIFAR-10.1) (Recht et al., MIT License for code, `datasets/` excluded / Tiny Images terms). No third-party dataset rows, votes, labels, text, or images are redistributed in this repository.
