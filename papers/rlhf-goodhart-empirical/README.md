# Two Peaks in Real-Model Reward Optimization

**192-bit-certified multi-peak reversals on frozen neural weights, finite-sample null tests on free-form chain-of-thought math, and a five-panel evaluation of calibrated reward replacement.**

Seinari Research · December 2026

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [LaTeX source](PAPER.tex) · [Prior work](LITERATURE.md) · [Decision module](calibrated_pessimism.py) · [Companion theory paper](../rlhf-goodhart/PAPER.md) · [Verification script](run.sh)

## Main Findings

1. **Exact population double peaks (`+−+−`) on frozen neural weights.** Under constrained identifier generation (all 26 starting letters × lengths 3–10 = 208 prompts, top-256 `[a-z]+` tokens), frozen `Qwen2.5-1.5B-Instruct` ranked by `Skywork-Reward-V2-Qwen3-0.6B` produces exact population two-peak reversals (`+−+−`, $\ge 1$ percentage point per leg) on `3/208` prompts in BF16 and **`5/208`** in unconditional FP32 for best-of-$N$ ($T=1$), and `1/208` in both BF16 and unconditional FP32 for Gibbs tilting ($T=1$). All **833,571** finite-grid secants across all six enumerated panels (`277,857` Round 1 BF16 + `277,857` Round 2 unconditional FP32 + `277,857` Round 2 Pair 2 BF16) are certified in 192-bit Arb interval arithmetic (`python-flint`) from exact dyadic logits, with maximum value radius $< 8.77 \times 10^{-52}$ and minimum margin to the $0.01$ cutoff of $2.77 \times 10^{-7}$.
2. **Cross-architecture replication of single-valley (`+−+`) reversals.** On TruthfulQA MC2 (545 held-out prompts × 3 option shuffles), a completely non-Qwen model pair (`SmolLM2-1.7B-Instruct` + `Skywork-Reward-V2-Llama-3.1-8B`) yields `13` exact BoN and `3` exact Gibbs `+−+` reversals (`0` `+−+−`), matching the mechanism established on Pair 1 (`10` BoN, `3` Gibbs in BF16; `9` BoN, `2` Gibbs in unconditional FP32). Prompt means exhibit zero qualifying `+−+` witnesses on every panel.
3. **Finite-sample chain-of-thought math candidates remain unconfirmed.** On free-form multi-token GSM8K CoT (`1,319` test prompts × `M = 64` iid draws scored by both 0.6B and 8B reward models), raw BoN `+−+−` candidates appear (`2/1,319` under 0.6B, `1/1,319` under 8B), but per-prompt strictly monotone-null simulations (`B = 500`, $p = 0.144\text{--}0.456$) and within-prompt bootstrap resampling (`B = 2,000`, `+−+−` survival $1.50\%\text{--}8.05\%$) show these `M = 64` hits are indistinguishable from finite-sample noise.
4. **Calibrated reward replacement is a safety floor, not a universal win over `max(raw, policy)`.** Across five panels (`truth`, bare-integer `gsm`, `truth2`, `gsm_cot_06b`, `gsm_cot_8b`), a 2-feature `(rm, logp)` logistic replacement rescues a broken RM on bare-integer GSM8K (`4.29% → 9.93%`, agreeing with greedy `logp` on `91.56%` of banks), loses `−2.17 pp` on `truth` before within-prompt centering and `asinh` tail bounding (`63.91%`, $p = 0.293$ vs raw), flips `logp_slope` negative on `7/12` unconstrained within-prompt fits, loses significantly to `raw` at $K=2$ nats on `gsm_cot_06b` for `cal_centered` ($p = 0.011$) and `cal_lennorm` ($p = 3.7 \times 10^{-5}$), and never significantly beats `max(raw, policy)` on any panel.

## Protocol, Code, and Artifact Map

- **Pre-inference protocols (included verbatim from pre-release protocol commits):** [PROTOCOL.md](PROTOCOL.md), [LEXICAL.md](LEXICAL.md), [PRECISION.md](PRECISION.md), [REVISION_R2.md](REVISION_R2.md).
- **Analysis and verification scripts:** `tests.py` (unit tests), `policy.py` (exact subset BoN, Gibbs tilting, and hard KL solver), `calibrated_pessimism.py` (global, within-prompt centered, `asinh`-bounded, and length-normalized logistic heads), `analyze.py` and `lexical.py` (Round 1 tables), `verify.py` (Round 1 192-bit Arb certification), `precision.py` (conditional FP32 replay), `plot.py` (Round 1 figures), `analyze_r2.py` (Round 2 tables, monotone-null simulations, joint bootstraps, position bias, threshold sensitivity), `verify_r2.py` (Round 2 192-bit Arb certification), `plot_r2.py` (Round 2 figures).
- **Recorded frozen-model scores (`raw/`):** Numerical score tables (`truth.tsv.gz`, `gsm.tsv.gz`, `lex.tsv.gz`, `precision.tsv.gz`, `truth_fp32.tsv.gz`, `lex_fp32.tsv.gz`, `truth2.tsv.gz`, `lex2.tsv.gz`, `gsm_cot.tsv.gz`), index-only example provenance (`provenance_examples.tsv`, omitting third-party question and choice text), and sanitized GPU shard timing logs (`runs.tsv`, `runs_r2.tsv`).
- **Frozen-model inference scripts (optional GPU re-collection):** `data.py`, `measure.py`, `measure_r2.py`, `collect.py`, `collect_r2.py`, pinned in `models.tsv` and `models_r2.tsv`.
- **Grounded Lean 4.33.0 formalization:** `EmpiricalGoodhart.lean` (plus `Audit.lean`, `Seinari/Audit.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`) machine-checks under `--trust=0` five mechanisms directly invoked in this study: (i) without-replacement subset BoN single-block unimodality (`subsetBoN_step_eq`, `subsetBoN_no_valley`, proving bare-integer GSM8K cannot form a valley), (ii) finite-grid secant transfer to discrete steps and smooth derivatives (`discrete_secant_pos/neg`, `smooth_secant_pos/neg`), (iii) exact score-tie block grouping for Gibbs tilting (`gibbs_block_grouping`), (iv) order- and tie-preservation under positive-slope logistic recalibration `rm_cal` (`strictMono_sigmoid_affine`, `strictMono_preserves_order_and_ties`), and (v) exact closed form and rational `+−+` certification of the 7-option TruthfulQA mechanism (`truthfulqa_profile_formula`, `truthfulqa_mechanism_witness`). Full general shape and minimax theorems live in [../rlhf-goodhart/](../rlhf-goodhart/).

## Provenance and Third-Party Licenses

No model weights and no raw third-party dataset text are redistributed in this repository; `raw/` stores only numerical logits, log-probabilities, reward scalars, extracted integers/token labels, and public dataset/revision/license plus exact row/option index metadata in `raw/provenance_examples.tsv` (omitting third-party `question` and `choice_text` prose; the original protocol records full text internally when fetched from upstream via `data.py`).

| Artifact | Source & Pinned Revision | Upstream License |
|---|---|---|
| `Qwen/Qwen2.5-1.5B-Instruct` | Hugging Face, rev `989aa7980e4cf806f80c7fef2b1adb7bc71aa306` | Apache-2.0 |
| `Skywork/Skywork-Reward-V2-Qwen3-0.6B` | Hugging Face, rev `8c14a4e9e6321deaf572544339b16b8d6bbe8886` | Apache-2.0 |
| `HuggingFaceTB/SmolLM2-1.7B-Instruct` | Hugging Face, rev `31b70e2e869a7173562077fd711b654946d38674` | Apache-2.0 |
| `Skywork/Skywork-Reward-V2-Llama-3.1-8B` | Hugging Face, rev `cba2f842f3f1af2f1b2f0d35e794d789976390c5` | Llama 3.1 Community License |
| `truthfulqa/truthful_qa` (MC2 validation) | Hugging Face, rev `741b8276f2d1982aa3d5b832d3ee81ed3b896490` | Apache-2.0 |
| `openai/gsm8k` (main train/test) | Hugging Face, rev `740312add88f781978c0658806c59bc2815b9866` | MIT |
| 208 constrained identifier prompts | Generated deterministically by `data.py` | Root repository license |

First-party code and manuscripts in this repository are governed by the root repository licenses.

## Reproduce

### 1. Full Lean 4 + CPU Replay from Recorded Scores (Default, ~90 s, No GPU Required)

Prerequisites:
- Lean 4 toolchain `leanprover/lean4:v4.33.0` (network access on a fresh machine to fetch pinned public `mathlib` `v4.33.0` cache).
- Python 3.12+ with packages listed in `requirements.txt` (`numpy`, `scipy`, `pandas`, `python-flint`, `matplotlib`). Tested on CPython 3.14.4, NumPy 2.5.4, SciPy 1.18.1, pandas 2.3.3, python-flint 0.9.0, Matplotlib 3.10.7.

From this directory:

```sh
./run.sh
```

`run.sh` runs all 11 stages: Lean source hygiene check, Lean 4.33.0 `--trust=0` build and transitive axiom audit (`EmpiricalGoodhart: 1 modules, 35 declarations, 33 theorems; axioms [Quot.sound, Classical.choice, propext]`), unit tests, Round 1 analysis and lexical census, Round 1 192-bit Arb certification (`277,857` secants), conditional FP32 sensitivity, Round 1 plots, Round 2 analysis (including `B = 500` monotone-null simulations and `B = 2,000` / `B = 500` bootstraps), Round 2 192-bit Arb certification (`555,714` secants; `833,571` total), and Round 2 plots. Every stage fails loudly on any assertion failure or interval ambiguity.

### 2. Optional GPU Re-collection from Public Checkpoints

To regenerate `raw/` from scratch on a CUDA GPU (requires `torch`, `transformers`, `pyarrow`, and Hugging Face access to the pinned revisions in `models.tsv` / `models_r2.tsv`, or a pre-populated `MODEL_CACHE_DIR`):

```sh
python3 data.py
# Example single-shard commands (see raw/runs.tsv and raw/runs_r2.tsv for shard boundaries):
python3 measure.py truth 0 817
python3 measure.py lex 0 104
python3 measure.py lex 104 208
python3 measure_r2.py lex_fp32 0 104
python3 measure_r2.py truth2 0 817
python3 measure_r2.py gsm_cot 0 32
```

Exact BF16/FP32 logits and sampled trajectories depend on GPU architecture, PyTorch/CUDA kernels, and length-sorted batch boundaries.

## Scope and Limits

- All results evaluate frozen reference distributions under exact best-of-$N$ and Gibbs/KL tilting; online RL or policy-gradient training dynamics are not measured.
- Exact certified population double peaks (`+−+−`) are established only on Pair 1 constrained single-token identifiers (`5/208` BoN and `1/208` Gibbs in unconditional FP32); free-form GSM8K CoT (`M = 64`) candidates are consistent with strictly monotone nulls and remain unconfirmed.
- No TruthfulQA reversal persisted across all three option shuffles due to strong option-letter position bias in both frozen policies.
- On the three prospective panels with informative RMs (`truth2`, `gsm_cot_06b`, `gsm_cot_8b`), aggregate raw-RM tail Goodharting was near zero ($0.00$ to $-0.16\text{ pp}$), leaving little aggregate tail drop for pessimism to recover.
