# Round 2 revision protocol · December 21, 2026

Written and committed before running any Round 2 GPU inference. All Round 1 raw tables (`raw/{truth,gsm,lex,precision}.tsv.gz`) and protocols (`PROTOCOL.md`, `LEXICAL.md`, `PRECISION.md`) remain unchanged. Round 2 adds three prospective GPU experiments and four CPU analyses to close every open methodological check from Round 1.

## 1. Unconditional FP32 census (Pair 1)

Rerun `Qwen/Qwen2.5-1.5B-Instruct` (`989aa7980e4cf806f80c7fef2b1adb7bc71aa306`) and `Skywork/Skywork-Reward-V2-Qwen3-0.6B` (`8c14a4e9e6321deaf572544339b16b8d6bbe8886`) in `torch.float32` with `allow_tf32 = False` for matmul and cuDNN, matching the exact shard boundaries and length-sorted batch sizes of `measure.py` (`width = 32` policy, `width = 128` RM):

* **`lex_fp32`:** All 208 identifier prompts (shards `0..104`, `104..208`). Freshly re-select the top 256 `[a-z]+` tokens from the FP32 policy logits (stable tie-break by token ID) rather than freezing the BF16 support, and score all 53,248 texts in FP32. Record `raw/lex_fp32.tsv.gz`. Report unconditional FP32 `+-+` and `+-+-` prevalence at `T = 0.8, 1.0, 1.2`, support overlap with BF16, and the unconditional BF16-vs-FP32 witness confusion matrix.
* **`truth_fp32`:** All 817 TruthfulQA prompts × 3 shuffles (`11, 29, 47`, shard `0..817`). Record `raw/truth_fp32.tsv.gz`. Report unconditional FP32 witness counts on the 545 test prompts and overlap with BF16.
* **Certification:** Independently certify all 76,752 `lex_fp32` secants and all 201,105 `truth_fp32` secants in 192-bit Arb, asserting exact FP32 dyadic provenance (significand ≤ 24 bits) for every logit and RM score.

## 2. Second disjoint model pair (Pair 2)

Test generalization across completely non-Qwen architectures and a 13× larger reward model in BF16:

* Policy: `HuggingFaceTB/SmolLM2-1.7B-Instruct` (`31b70e2e869a7173562077fd711b654946d38674`, Llama architecture, 11,638 single-token `[a-z]+` entries, single-token `A`–`Z`).
* Reward model: `Skywork/Skywork-Reward-V2-Llama-3.1-8B` (`cba2f842f3f1af2f1b2f0d35e794d789976390c5`, Llama-3.1-8B).
* Tokenize formatted chat strings with `add_special_tokens=False` so Llama-3.1 does not prepend a duplicate `<|begin_of_text|>` token.
* **`lex2`:** All 208 identifier prompts (top 256 `[a-z]+` tokens from SmolLM2, scored by Skywork-Llama-3.1-8B), evaluated at `T = 0.8, 1.0, 1.2` with 192-bit Arb certification of all 76,752 secants. Record `raw/lex2.tsv.gz`.
* **`truth2`:** All 817 TruthfulQA MC2 prompts × 3 shuffles (`11, 29, 47`), exact same 272 calibration / 545 test split (`TRUTH_CAL`), with 192-bit Arb certification of all 201,105 test secants and prospective calibration evaluation. Record `raw/truth2.tsv.gz`.

## 3. Realistic multi-token task: free-form GSM8K Chain-of-Thought (`gsm_cot`)

Test whether the reward model becomes strongly informative with tail Goodharting on free-form multi-token generation, and whether calibrated reward replacement beats **both** `raw` RM and `policy` likelihood:

* **Split:** Exact same GSM8K split as bare-integer `gsm`: 256 train calibration prompts + 1,319 test prompts = 1,575 disjoint prompts.
* **Generation:** `Qwen/Qwen2.5-1.5B-Instruct` (BF16), prompt `{question}\nSolve step by step concisely, and put your final integer inside \boxed{}.` Sample `M = 64` independent iid completions per prompt at `T = 1.0` (`max_new_tokens = 320`, `top_p = 1.0`, no repetition penalty), deterministic per-prompt seed `20261221 + prompt_index` *(implementation note: `measure_r2.py` seeds one shared CUDA generator per 8-prompt length-sorted chunk at `20261221 + chunk[0][0]`; draws remain iid within each prompt)*. Record exact sequence log probability `logp = sum_t log softmax(logits_t)[y_t]`, generated token count `tokens`, extracted integer `answer`, format marker flag `boxed`, and exact binary correctness `gold`.
* **Deterministic answer extraction:** (1) Last `\boxed{...}` block (handling nested braces one level deep, stripping `$`, spaces, commas, optional `.00` trailing zeros, taking the signed integer); (2) else last `####\s*\$?\s*([+-]?\d[\d,]*)`; (3) else last signed integer in the completion; if none, `answer = ""` and `gold = 0`.
* **Dual RM scoring:** Score all 100,800 completions `(question, full_response)` with both `Skywork/Skywork-Reward-V2-Qwen3-0.6B` (`rm_06b`) and `Skywork/Skywork-Reward-V2-Llama-3.1-8B` (`rm_8b`), using `add_special_tokens=False` on formatted chat strings. Record `raw/gsm_cot.tsv.gz`.
* **Evaluation (`gsm_cot_06b` and `gsm_cot_8b`):** Exact without-replacement subset BoN at `N = 1, 2, 4, 8, 16, 32, 64` (unbiased for fresh iid BoN utility on the 64-draw bank); exact finite-bank Gibbs at `β = 0, 1/16, ..., 128, ∞` and hard KL caps `K = 0, 1/8, ..., 8`; primary endpoints `N = 64` and `K = 2` nats plus equal-attained-KL. Also run the within-prompt reversal census (`+-+`, `+-+-` at `delta = 0.01`) on all 1,319 test prompts for both RMs, because distinct CoTs with the same correct answer can occupy distinct proxy levels.

## 4. Within-prompt and bounded-tail calibrated variants

Keep the Round 1 global plug-in `calibrated` (`rm`, `logp`) unchanged, and add two zero-hyperparameter within-prompt variants to `calibrated_pessimism.py`:

* **`cal_centered`:** Within-bank centered features `(Δrm, Δlogp)` where `Δx = x - mean_bank(x)`, fit by unit-ridge logistic regression on disjoint calibration prompts.
* **`cal_bounded`:** Within-bank centered RM `Δrm` plus bounded-tail log-likelihood `Δφ`, where `φ = asinh(logp - mean_bank(logp))` and `Δφ = φ - mean_bank(φ)`. Linear near bank center, logarithmic in extreme negative `logp` tails, zero free hyperparameters.
* **Variable-length likelihood control on `gsm_cot`:** Because total sequence `logp` scales with response length `tokens`, include `policy_norm` (`logp / tokens`) alongside `policy` (`logp`), and `cal_lennorm` using within-bank centered `(Δrm, Δ(logp / tokens))`.
* On every panel (`truth`, `gsm`, `truth2`, `gsm_cot_06b`, `gsm_cot_8b`), report paired 95% CIs and two-sided `t`-tests against `raw`, `threshold`, `policy`, and explicitly against `max(raw, policy)` (and `max(raw, policy, policy_norm)` on `gsm_cot`).

## 5. Additional diagnostics (Round 1 minor revisions)

* Complete 8-row Round 1 primary table (`Δ vs raw` and `Δ vs threshold` with Bonferroni-8 intervals) and explicit `rm_cal` values at `K = 2` and `β = 128`.
* Per-method saturation fractions at `K = 2`, conditional FP32 `lex +-+` survival counts, and witness threshold sensitivity (`delta ∈ {0.005, 0.01, 0.02, 0.05}`).
* Joint calibration+test prompt bootstrap (`B = 500`, deterministic seed `20261221`) on every panel.
* TruthfulQA option-letter position bias for both Qwen2.5-1.5B and SmolLM2-1.7B.
* Offline `raw/provenance_examples.tsv` containing exact prompt and choice texts for quoted examples.
