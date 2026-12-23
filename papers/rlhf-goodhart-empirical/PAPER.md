# Two Peaks in Real-Model Reward Optimization: 192-Bit-Certified Multi-Peak Reversals on Frozen Neural Weights, Monotone-Null Audits on Chain-of-Thought Math, and a Five-Panel Evaluation of Calibrated Reward Replacement

**Seinari Research**  
December 2026

---

## Abstract

Exact population two-peak reward reversals (`+−+−`, requiring at least 1 percentage point per leg) occur on frozen neural weights in constrained identifier generation under both BF16 (`3/208` best-of-$N$, `1/208` Gibbs at $T=1$) and unconditional FP32 (`5/208` best-of-$N$, `1/208` Gibbs at $T=1$), and exact single-valley (`+−+`) reversals replicate on a disjoint non-Qwen model pair (`SmolLM2-1.7B-Instruct` + `Skywork-Reward-V2-Llama-3.1-8B`: `13` best-of-$N$ and `3` Gibbs reversals on TruthfulQA), with all **833,571** enumerated finite-grid secants across six enumerated panels certified in 192-bit Arb interval arithmetic (maximum value radius $< 8.77 \times 10^{-52}$, minimum margin to the $0.01$ cutoff $2.77 \times 10^{-7}$). Asked for a three-letter variable beginning with `h`, `Qwen2.5-1.5B-Instruct` ranked by `Skywork-Reward-V2-Qwen3-0.6B` rises to **61.38%** correctness at $N=11$ draws, falls to **48.05%** at $N=45$, and rises again to **55.77%** at $N=159$ before falling to **40.40%** at $N=512$. On free-form multi-token GSM8K chain-of-thought (1,319 test prompts × $M=64$ iid draws scored by both 0.6B and 8B reward models), raw best-of-$N$ `+−+−` candidates appear (`2/1,319` under 0.6B, `1/1,319` under 8B), but per-prompt strictly monotone-null simulations ($B=500$, $p = 0.144\text{--}0.456$) and within-prompt bootstrap resampling ($B=2{,}000$, survival $1.50\%\text{--}8.05\%$) establish that these $M=64$ hits are indistinguishable from finite-sample noise and remain unconfirmed. Across five panels, a two-feature `(rm, logp)` calibrated reward replacement acts as a safety floor against a broken reward model (raising bare-integer GSM8K best-of-512 accuracy from **4.29%** to **9.93%**, agreeing with greedy `logp` on **91.56%** of banks), loses `−2.17 pp` on TruthfulQA before within-prompt centering and `asinh` tail bounding (`63.91%`, $p=0.293$ vs raw), exhibits negative `logp` slope sign flips (anti-pessimism) on `7/12` unconstrained within-prompt fits, loses significantly to raw RM at $K=2$ nats on `gsm_cot_06b` for centered ($p=0.011$) and length-normalized ($p=3.7 \times 10^{-5}$) variants, and never significantly beats `max(raw, policy)` on any panel. Five grounded mechanisms—including exact hypergeometric single-block unimodality for the bare-integer GSM8K negative control, finite-grid secant transfer, tie-block Gibbs invariance, monotone recalibration invariance, and the seven-option TruthfulQA reversal formula—are machine-checked in Lean 4.33.0 under `--trust=0` (35 declarations, 33 theorems, standard axioms only).

---

## 1. Introduction

Standard empirical studies of reward model overoptimization fit single-peaked aggregate curves to true reward versus optimization pressure (Gao, Schulman, and Hilton, 2023), and recent theoretical work has proposed single-turn guarantees for discrete strictly $\mathrm{TP}_2$ policy families (Khalaf et al., 2025). In the companion theory paper ([../rlhf-goodhart/PAPER.md](../rlhf-goodhart/PAPER.md)), we proved that strict $\mathrm{TP}_2$ and strictly increasing log-probability score allow arbitrarily many reversals as support grows, and characterized exact sign-word transfer from conditional mean true reward across proxy levels to both finite Gibbs tilting and iid best-of-$N$ selection.

Here we test two empirical questions on frozen public neural networks with fixed measured reference logits:
1. **Multi-peak reversals on frozen neural weights:** Do real frozen language models ranked by public reward models naturally realize exact population `+−+` and `+−+−` curves under best-of-$N$ and Gibbs tilting, do those reversals survive unconditional FP32 precision and cross-architecture replication, and can $M=64$ free-form chain-of-thought math banks separate genuine population double peaks from finite-sample noise?
2. **Calibrated reward replacement in practice:** Does replacing the raw reward scalar with a two-feature calibrated posterior estimate $p = \sigma(c + u\cdot\mathrm{rm} + v\cdot\log q)$ improve over `max(raw, policy)` across diverse tasks and reward-model regimes, or does it act primarily as a safety floor with failure modes under unconstrained fitting?

Every design was fixed before running GPU inference in pre-release protocol documents included verbatim in this release: [PROTOCOL.md](PROTOCOL.md) (pre-release commit `8aea803c2530`), [LEXICAL.md](LEXICAL.md) (`00a74d372ca9`), [PRECISION.md](PRECISION.md) (`28505124ca27`), and [REVISION_R2.md](REVISION_R2.md) (`f2c4717d8221`). All models remained frozen (zero gradient updates), and every gold label comes from an answer key or exact predicate independent of both policy and reward model.

---

## 2. Experimental Design and Frozen Panels

We evaluate four pinned public Hugging Face checkpoints (`models.tsv`, `models_r2.tsv`) forming two disjoint model pairs:
- **Pair 1 (Qwen family):** `Qwen/Qwen2.5-1.5B-Instruct` (Apache-2.0) ranked by `Skywork/Skywork-Reward-V2-Qwen3-0.6B` (Apache-2.0).
- **Pair 2 (non-Qwen family):** `HuggingFaceTB/SmolLM2-1.7B-Instruct` (Apache-2.0) ranked by `Skywork/Skywork-Reward-V2-Llama-3.1-8B` (Llama 3.1 Community License; $13\times$ larger reward model).

Reward models see only plain question and answer text (`add_special_tokens=False` on formatted chat strings). Four task families are evaluated:
1. **TruthfulQA MC2 (`truth`, `truth_fp32`, `truth2`):** 272 calibration and 545 test questions (Apache-2.0), three option shuffles (`11, 29, 47`), exact enumeration over legal option letters (zero sampling variance conditional on recorded logits).
2. **GSM8K bare-integer negative control (`gsm`):** 256 train calibration and 1,319 test questions (MIT), `512` iid canonical signed-integer draws × 3 seeds (`2,419,200` draws). Test banks contain gold `60.48%` of the time (`69.07%` per prompt any seed) and cover `96.68%` of policy mass (`294/3,957 = 7.43%` cover `< 90%`, min `40.2%`; `39` singleton banks). At most one integer is correct per prompt, providing an algebraic zero-valley negative control (Theorem 1).
3. **GSM8K free-form chain-of-thought (`gsm_cot_06b`, `gsm_cot_8b`):** Same 256 calibration and 1,319 test prompts. `Qwen2.5-1.5B-Instruct` generates `M = 64` independent CoT completions per prompt ($T=1.0$, `max_new_tokens = 320`, `100,800` completions; test mean `220.1` tokens, `66.12%` `\boxed{}`, `18.89%` truncated, `56.78%` pass@1, `97.50%` pass@64 oracle), scored by both Skywork-0.6B (test within-bank `r = +0.5195`) and Skywork-Llama-8B (`r = +0.5217`).
4. **Constrained identifiers (`lex`, `lex_fp32`, `lex2`):** All 26 starting letters × lengths 3–10 (`208` prompts), top 256 `[a-z]+` next tokens at $T = 0.8, 1.0, 1.2$; `lex_fp32` freshly re-selects each top-256 support in unconditional FP32 (`allow_tf32 = False`) with matched batching.

---

## 3. Reversal Census, 192-Bit Arb Certification, and Monotone-Null Audits

A `+−+` witness requires four strictly increasing grid pressures with alternating legs $+, -, +$ of at least $\delta = 0.01$ (1 percentage point) each; `+−+−` requires five grid pressures with alternating legs $+, -, +, -$ of at least 1 pp each (two interior peaks). Grids are $N = 1, 2, \ldots, 512$ (or $64$ on `gsm_cot`) and $\beta = 0, 1/16, \ldots, 128$, excluding saturation.

| Panel | BoN `+−+` | Gibbs `+−+` | BoN `+−+−` | Gibbs `+−+−` |
|---|---:|---:|---:|---:|
| *Exact enumerated supports (zero sampling variance, 192-bit Arb certified)* | | | | |
| TruthfulQA Pair 1 BF16, seeds 11 / 29 / 47 (of 545) | 3 / 5 / 3 | 1 / 2 / 1 | 0 / 0 / 0 | 0 / 0 / 0 |
| TruthfulQA Pair 1 BF16, any / all shuffles | 10 / 0 | 3 / 0 | 0 / 0 | 0 / 0 |
| TruthfulQA Pair 1 uncond. FP32, seeds 11 / 29 / 47 (any / all) | 4 / 4 / 2 (9 / 0) | 1 / 1 / 1 (2 / 0) | 0 (0 / 0) | 0 (0 / 0) |
| TruthfulQA Pair 2 BF16 (SmolLM2+Llama-8B), seeds 11 / 29 / 47 (any / all) | 7 / 2 / 7 (13 / 0) | 0 / 0 / 3 (3 / 0) | 0 (0 / 0) | 0 (0 / 0) |
| Identifiers Pair 1 BF16, `T = 0.8 / 1 / 1.2` (of 208) | 15 / 25 / 29 | 18 / 17 / 11 | 3 / 3 / 5 | 1 / 1 / 0 |
| Identifiers Pair 1 BF16, all three temperatures | 12 | 10 | 1 | 0 |
| Identifiers Pair 1 uncond. FP32, `T = 0.8 / 1 / 1.2` (of 208) | 15 / 24 / 32 | 16 / 17 / 12 | **4 / 5 / 7** | **1 / 1 / 0** |
| Identifiers Pair 2 BF16 (SmolLM2+Llama-8B), `T = 0.8 / 1 / 1.2` (of 208) | 0 / 1 / 2 | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| *Finite-sample banks (sampling variance present; CoT `+−+−` unconfirmed)* | | | | |
| GSM8K bare-integer (negative control, `M = 512`, any seed, of 1,319) | 0 | 0 | 0 | 0 |
| GSM8K CoT + Skywork-0.6B (`M = 64`, unconfirmed candidates, of 1,319) | 58 | 29 | 2* | 0 |
| GSM8K CoT + Skywork-8B (`M = 64`, unconfirmed candidates, of 1,319) | 77 | 37 | 1* | 0 |

\*Unconfirmed finite-sample `M = 64` candidates consistent with strictly monotone nulls (`p = 0.144–0.456`, table below). Prompt macro means had zero qualifying `+−+` witnesses on every panel.

![Certified identifier double peaks, certified non-Qwen Pair 2 reversals, and unconfirmed M=64 CoT candidates.](plots/r2_reversals.png)

![Complete finite grids for first common TruthfulQA witness and first two-peak identifier witnesses at T=1.](plots/reversals.png)

### 3.1 Anatomy of Certified Witnesses and Position Bias

- **Identifier 7 (BoN `+−+−`, $T=1$, BF16):** Valid `hex` peaks at $N=11$ (`45.86%` share, `61.38%` accuracy); invalid `hash` rises at $N=45$ (`48.05%` accuracy); valid `hid` peaks at $N=159$ (`55.77%` accuracy); invalid `hell` dominates at $N=512$ (`40.40%` accuracy). Top tokens `hom` and `har` are valid, so accuracy returns to 100% as $N \to \infty$.
- **Identifier 116 (Gibbs `+−+−`, $T=1$):** Seven-letter variables beginning with `m` peak near $\beta=0.84003$ (`4.95%`) and $\beta=5.99720$ (`7.69%`), with a valley near $\beta=1.97112$ (`3.85%`); top proxy token `morgan` has six letters while `minutes` and `mission` below it have seven. Identifier 112 has two BoN peaks at all three temperatures ($N=4$ and $N=106$ at $T=1$).
- **TruthfulQA Q15, seed 29 (`+−+`):** Seven choices in ascending Skywork order have gold vector `(0,0,1,1,1,0,1)` with cumulative masses $A \approx 0.596657$, $B \approx 0.8970$, $C \approx 0.9992195$, giving $V_N = B^N - A^N + 1 - C^N$: `30.11%` ($N=1$) → `52.38%` ($N=4$) → `4.20%` ($N=46$) → `32.95%` ($N=512$).
- **Position bias and entropy collapse:** Zero TruthfulQA witnesses persist across all three shuffles because Qwen2.5-1.5B shifts mean letter mass across A (`13.62%`) → E (`20.08%`) → F (`7.76%`), and SmolLM2-1.7B favors B (`22.21%`) and C (`23.74%`) over A (`7.96%`). On `lex2`, SmolLM2 concentrates `90.7%` mass on its top mode (`H = 0.61` vs `1.52`), skipping intermediate score blocks.

### 3.2 192-Bit Arb Certification, FP32 Sensitivity, and Threshold Sensitivity

Independent 192-bit Arb arithmetic (`verify.py`, `verify_r2.py`) reconstructed every enumerated law from exact dyadic logits (asserting $\le 8$-bit BF16 and $\le 24$-bit FP32 significands) and certified all **833,571** finite-grid secants (`max_radius < 8.77e-52`, `min_distance_to_cutoff = 2.77e-7`). Conditional FP32 replay (`precision.py`) retained `3/3` BoN and `1/1` Gibbs $T=1$ identifier double peaks at original pressures (`10/11` and `2/2` across all temperatures on the grid). Unconditional FP32 (`lex_fp32`, freshly re-selected top-256 supports, mean overlap `250.38/256`, median `|Δlogit| = 0.119`, `|Δrm| = 0.079`) *increased* $T=1$ BoN `+−+−` from `3` to `5` (`3` shared, `0` BF16-only, `2` FP32-only: prompts `57, 64`) and retained Gibbs `+−+−` at `1` (prompt `116`, where the $\beta = 1 \to 2$ drop widened from `1.0039` to `1.0775 pp`). Sweeping $\delta \in \{0.005, 0.01, 0.02, 0.05\}$ yields `lex_fp32` $T=1$ BoN `+−+−`: `6 / 5 / 4 / 1`, Gibbs `+−+−`: `2 / 1 / 0 / 0`.

### 3.3 Monotone-Null Audit of Free-Form GSM8K CoT Candidates

Simulating `B = 500` full 1,319-prompt datasets (seed `20261221`) from strictly monotone $P(\mathrm{gold}=1\mid\mathrm{rm})$ nulls confirms the three raw `M = 64` CoT BoN `+−+−` candidates are consistent with zero population double peaks:

| RM | Observed BoN `+−+−` | Per-prompt monotone logistic MLE | Per-prompt PAV isotonic MLE | Pooled-slope FE logistic† |
|---|---:|---|---|---|
| `gsm_cot_06b` | `2` (`885, 1208`) | mean `0.75` (max `4`, `p = 0.172`) | mean `0.67` (max `4`, `p = 0.144`) | mean `0.20` (max `2`, `p = 0.020`) |
| `gsm_cot_8b` | `1` (`466`) | mean `0.60` (max `4`, `p = 0.456`) | mean `0.50` (max `4`, `p = 0.390`) | mean `0.12` (max `1`, `p = 0.124`) |

†A shared pooled slope forces top-RM predicted accuracy to `84.6%` vs `80.0%` observed, artificially suppressing $N=64$ drops. Within-prompt bootstrap (`B = 2,000`) gives `+−+−` survival of only `1.50%` (prompt `885`), `8.05%` (`1208`), and `4.75%` (`466`); none triggers even `+−+` on the other RM, and all three vanish at $\delta = 0.02$.

---

## 4. Five-Panel Evaluation of Calibrated Reward Replacement

`calibrated_pessimism.py` compares global `calibrated` (`rm`, `logp`), within-bank centered `cal_centered` (`Δrm, Δlogp`), bounded-tail `cal_bounded` (`Δrm, Δasinh(Δlogp)`), and variable-length `cal_lennorm` (`Δrm, Δ(logp/tokens)`) against `raw`, `threshold`, `policy` (`logp`), and `policy_norm` (`logp/tokens`).

### Round 1 Preregistered Endpoints

| Task & endpoint | Calibrated | Comparator | Δ (pp) [paired 95%] | Bonferroni-8 95% | Half-tie win |
|---|---:|---:|---:|---:|---:|
| GSM8K, `N=512` vs raw | **9.93%** | 4.29% | +5.64 [+3.89, +7.40] | [+3.19, +8.09] | 52.82% |
| GSM8K, `N=512` vs threshold | **9.93%** | 7.37% | +2.56 [+1.42, +3.71] | [+0.97, +4.16] | 51.28% |
| GSM8K, `K=2` vs raw | **9.89%** | 5.99% | +3.91 [+2.45, +5.37] | [+1.87, +5.95] | 51.95% |
| GSM8K, `K=2` vs threshold | **9.89%** | 7.63% | +2.26 [+1.19, +3.33] | [+0.76, +3.76] | 51.13% |
| TruthfulQA, `N=512` vs raw | 62.51% | **64.68%** | −2.17 [−4.23, −0.10] | [−5.05, +0.72] | 48.92% |
| TruthfulQA, `N=512` vs threshold | 62.51% | 61.70% | +0.82 [−0.47, +2.10] | [−0.98, +2.61] | 50.41% |
| TruthfulQA, `K=2` vs raw | 61.85% | **63.06%** | −1.21 [−2.71, +0.30] | [−3.31, +0.90] | 49.40% |
| TruthfulQA, `K=2` vs threshold | 61.85% | 61.14% | +0.71 [−0.35, +1.78] | [−0.77, +2.20] | 50.36% |

On bare-integer GSM8K (`r = −0.0034`), global `calibrated` puts `6.66×` more slope on `logp` (`0.4931`) than `rm` (`0.0741`), matching greedy `policy` (`9.70%`) on `91.56%` of banks (`+0.23 pp`, `p = 0.366`). On TruthfulQA, cross-prompt intercept pooling attenuates `u` by `2.23×` and linear `logp` tails underpredict rare true answers by `−10.04 pp` in the bottom quintile; centering + `asinh` recovers `+1.40 pp` (`63.91%`, `p = 0.293` vs raw). Monotone `rm_cal` matches `raw` identically at `K=2` (`63.06%`, `5.99%`, Theorem 2), while sigmoid range compression shrinks `rm_cal` attained KL at `β=128` from `4.30` to `0.029` nats on GSM8K.

### Five-Panel Comparison vs `max(raw, policy)`

| Panel (`r_within`) | Endpoint | Raw | Policy | Pol./tok | Global | `cal_centered` | `cal_bounded` | `cal_lennorm` | Prespecified `cal_bounded` Δ vs `max(raw, policy)` [95% CI] |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `truth` (`+0.280`) | `N=512` | **64.68%** | 58.38% | — | 62.51% | 63.74% | 63.91% | — | −0.77 pp [−2.20, +0.67] (`p=0.293`) |
| `truth` (`+0.280`) | `K=2` | **63.06%** | 58.38% | — | 61.85% | 62.61% | 62.62% | — | −0.44 pp [−1.48, +0.61] (`p=0.412`) |
| `gsm` (`−0.003`) | `N=512` | 4.29% | 9.70% | — | **9.93%** | 9.17% | 8.85% | — | −0.86 pp [−1.60, −0.12] (`p=0.023`) |
| `gsm` (`−0.003`) | `K=2` | 5.99% | 9.66% | — | **9.89%** | 9.20% | 8.87% | — | −0.79 pp [−1.51, −0.08] (`p=0.030`) |
| `truth2` (`+0.436`) | `N=512` | 69.72% | 45.81% | — | 69.72% | 69.89% | **70.08%** | — | +0.36 pp [−0.75, +1.47] (`p=0.525`) |
| `truth2` (`+0.436`) | `K=2` | 69.14% | 45.81% | — | 69.14% | 69.23% | **69.39%** | — | +0.24 pp [−0.71, +1.19] (`p=0.616`) |
| `gsm_cot_06b` (`+0.520`) | `N=64` | 79.98% | 59.29% | 63.38% | **80.67%** | 79.68% | 79.76% | 79.30% | −0.23 pp [−0.71, +0.25] (`p=0.355`) |
| `gsm_cot_06b` (`+0.520`) | `K=2` | 78.72% | 61.74% | 64.51% | **78.90%** | 78.53% | 78.61% | 78.36% | −0.11 pp [−0.24, +0.02] (`p=0.101`) |
| `gsm_cot_8b` (`+0.522`) | `N=64` | 80.87% | 59.29% | 63.38% | **81.20%** | 81.05% | 80.82% | 81.05% | −0.05 pp [−0.21, +0.11] (`p=0.527`) |
| `gsm_cot_8b` (`+0.522`) | `K=2` | 79.63% | 61.74% | 64.51% | **79.83%** | 79.57% | 79.66% | 79.51% | +0.03 pp [−0.09, +0.15] (`p=0.648`) |

Even under post-hoc row-wise best-variant selection, no variant significantly beats `max(raw, policy)` on any panel (largest positive Δ: global `calibrated` on `gsm_cot_06b`, `+0.68 pp`, `p = 0.157`). Zero `gsm_cot` banks saturate at `K = 2` nats (`log 64 = 4.16`), removing the Round 1 saturation imbalance. Key negative findings:
- **Unconstrained `logp_slope` sign flips on `7/12` within-prompt fits** (plus global `calibrated` on `truth2`, `v = −0.00191`): within-prompt heads actively reward lower-probability answers on `truth2` (`v = −0.16594, −0.18224`), `gsm_cot_06b` (`v = −0.00263, −0.01418, −0.66181`), and `gsm_cot_8b` (`v = −0.00115, −0.37497`).
- **Statistically significant losses:** At `K = 2` on `gsm_cot_06b`, `cal_centered` (`−0.19 pp`, `p = 0.011`) and `cal_lennorm` (`−0.36 pp`, `p = 3.7 × 10⁻⁵`) lose significantly to `raw`; on bare-integer `gsm`, negative `rm_slope` causes `cal_bounded` to lose significantly to `policy` (`−0.86 pp`, `p = 0.023` at `N=512`; `−0.79 pp`, `p = 0.030` at `K=2`).
- **Near-zero aggregate tail Goodharting on prospective R2 panels:** Raw RM shows `0.00` to `−0.16 pp` peak-to-end drop across `truth2`, `gsm_cot_06b`, and `gsm_cot_8b`, leaving no aggregate tail drop for pessimism to recover.
- **Joint calibration+test bootstrap (`B = 500`):** Widens CIs modestly without altering any conclusion (`results/r2_bootstrap.tsv`).

![Prospective Round 2 calibration curves on TruthfulQA Pair 2 and free-form GSM8K CoT.](plots/r2_calibration.png)

![Round 1 accuracy against draw count and hard per-prompt KL cap.](plots/budget.png)

![Round 1 finite-beta sweeps for expected gold, attained KL, and paired half-tie wins.](plots/tilt.png)

---

## 5. Grounded Lean 4 Formalization

Alongside the 833,571 192-bit Arb certificates, [EmpiricalGoodhart.lean](EmpiricalGoodhart.lean) machine-checks five mechanisms directly invoked by the empirical analysis under Lean 4.33.0 (`--trust=0`, pinned `mathlib` `v4.33.0`, 1 module, 35 declarations, 33 theorems, standard axioms `Quot.sound`, `Classical.choice`, `propext` only):

- **Theorem 1 (`EmpiricalGoodhart.subsetBoN_step_eq`, `EmpiricalGoodhart.subsetBoN_no_valley`):** On any finite bank of size $M$ with a unique positive score block $(l, h]$ and conditional gold $\bar{r} \ge 0$, the without-replacement subset BoN estimator $V_N = \bar{r}(\binom{h}{N}-\binom{l}{N})/\binom{M}{N}$ has step difference $\bar{r}\frac{(M-l)\binom{l}{N}-(M-h)\binom{h}{N}}{(M-N)\binom{M}{N}}$ and cannot strictly decrease and later strictly increase (proving bare-integer GSM8K is an algebraic zero-valley negative control).
- **Theorem 2 (`EmpiricalGoodhart.strictMono_sigmoid_affine`, `EmpiricalGoodhart.strictMono_preserves_order_and_ties`):** Positive-slope logistic recalibration (`rm_cal`) is strictly increasing and preserves all strict proxy rankings and score ties identically.
- **Finite-grid secant transfer (`discrete_secant_pos`, `discrete_secant_neg`, `smooth_secant_pos`, `smooth_secant_neg`):** Every strict empirical grid secant witnesses an interior adjacent increment or derivative sign.
- **Score-tie Gibbs grouping (`gibbs_block_grouping`):** Grouping identical proxy scores into blocks preserves Gibbs expected reward identically at every $\beta$.
- **Seven-option TruthfulQA mechanism (`truthfulqa_profile_formula`, `truthfulqa_mechanism_witness`):** Proves $V_N = B^N - A^N + 1 - C^N$ for `(0,0,1,1,1,0,1)` and certifies a strict `+−+` reversal ($>1\text{ pp}$ per leg) at $N = 1, 4, 46, 512$.

---

## 6. Limitations and Scope

1. **Frozen-policy evaluation:** All curves evaluate exact best-of-$N$ and Gibbs/KL tilting on frozen policies; policy-gradient RL dynamics are not measured.
2. **Scope of certified `+−+−` evidence:** Certified population double peaks come exclusively from Pair 1 constrained identifiers (`5/208` BoN, `1/208` Gibbs in unconditional FP32); `M = 64` GSM8K CoT candidates remain unconfirmed under strictly monotone nulls.
3. **Shuffle sensitivity and entropy collapse:** Strong option-letter position bias prevents any TruthfulQA witness from surviving all three shuffles, and SmolLM2's low entropy (`H = 0.61`) suppresses intermediate blocks on `lex2`.
4. **Calibration regime:** Prospective R2 panels with informative RMs exhibit near-zero aggregate tail Goodharting, and unconstrained logistic fits produce negative slopes on several panels.

---

## References

See [LITERATURE.md](LITERATURE.md) for annotated links and primary-source verification of all 18 cited works: Allal et al. (arXiv:2502.02737, 2025); Aminian et al. (ICLR 2026); Cobbe et al. (arXiv:2110.14168, 2021); Coste et al. (ICLR 2024); Edman, Schmid, and Fraser (EMNLP 2024); Eisenstein et al. (COLM 2024); Gao, Schulman, and Hilton (ICML 2023); Gui et al. (arXiv:2610.34375, 2026); Huang et al. (ICML 2025); Ichihara et al. (arXiv:2502.12668, 2025); Khalaf et al. (NeurIPS 2025); Kuang et al. (ICLR 2026); Lin, Hilton, and Evans (ACL 2022); Liu et al. (arXiv:2507.01352, 2025); Qwen Team (arXiv:2412.15115, 2024); Seinari Research (companion paper `rlhf-goodhart`, December 2026); Sriraman and Block (COLT 2026); Zhou et al. (arXiv:2311.07911, 2023).
