# When Tied ReLU Autoencoders Recover a Dictionary, and How Fast Clipped Unlearning Suppresses an Answer

[Paper (Markdown)](PAPER.md) · [Paper (PDF)](PAPER.pdf) · [Paper (LaTeX)](PAPER.tex) · [Proceedings, arXiv Versions, and Literature Review](LITERATURE.md) · [Lean Audit](Audit.lean)

## Overview and main results

This package provides machine-checked Lean 4 (`v4.33.0`, `--trust=0`) proofs characterizing exact tied ReLU autoencoder optimality and identifiability, clipped group-relative unlearning dynamics, importance-weighted KL gradient scaling, and angular reward-reversal boundaries.

- **Population tied ReLU optimality ([Population.lean](Frontier/Population.lean), [Autoencoder.lean](Frontier/Autoencoder.lean)):** For unit dictionaries with nonpositive pairwise inner products and iid square-integrable nonnegative coefficients (including atomless laws with $0 \in \operatorname{supp}\mu$ and $\mu((0,\infty)) > 0$), any padded row reordering of the dictionary transpose minimizes unrestricted tied ReLU reconstruction loss if and only if every distinct pair of dictionary vectors is orthogonal or antipodal (`Frontier.SAE.population_optimal_iff_axes`). Whenever this geometry fails, a common row rescaling strictly lowers loss (`Frontier.SAE.population_improvement`). On Cui et al.'s unit triangle, rescaling by $\sqrt{6/5}$ lowers loss from $3/32$ to $3/40$, a $20\%$ reduction (`Frontier.SAE.triangle_optimal_scale`, `Frontier.SAE.cui_theorem1_counterexample`).
- **Feature identifiability ([Identifiability.lean](Frontier/Identifiability.lean)):** Zero reconstruction loss does not identify the dictionary at equal width; rotated signed orthonormal frames give distinct global minimizers at every interior Bernoulli sparsity $0 < S < 1$ (`Frontier.SAE.cui_theorem3_counterexample`). Among optimal equal-width encoders in the axes class, learned rows equal dictionary columns up to permutation if and only if every singleton probe fires at most one hidden unit (`Frontier.SAE.permuted_iff_one_sparse`, `Frontier.SAE.population_permuted_iff`).
- **Clipped unlearning dynamics ([Dynamics.lean](Frontier/Dynamics.lean), [Unlearning.lean](Frontier/Unlearning.lean)):** Under a binary regular logit with two iid completions per reset, clipping and the sampled KL penalty vanish in the first derivative at reset, giving the exact population ascent recurrence $\theta_{t+1} = \theta_t - \eta(1+2\delta)^{-1}p_t(1-p_t)$ and inverse-time suppression $\lim_{t\to\infty} t p_t = (1+2\delta)/\eta$ (`Frontier.Purge.population_rate`). Counterexamples refute geometric contraction for first-step gradient updates, shared-stabilizer updates, global maximization of the clipped objective, and infinite-horizon suppression (`Frontier.Purge.zaradoukas_theorem1_counterexample`, `exact_max_counterexample`, `corollary1_limit_counterexample`, `two_query_max`). Sharp odds-ratio and envelope characterizations are proved in `Frontier.Purge.suppression_iff` and `sharp_envelope`.
- **Importance-weighted KL gradient ([Importance.lean](Frontier/Importance.lean)):** The printed importance-weighted squared log-ratio estimator differentiates to $2\,\partial_\theta D_{\mathrm{KL}}(p\Vert q)$ rather than $\partial_\theta D_{\mathrm{KL}}(p\Vert q)$ (`Frontier.IS.corrected_gradient`, `nguyen_theorem1_counterexample`, `unique_scaling`).
- **Angular reward-reversal boundary ([Stopping.lean](Frontier/Stopping.lean)):** The sine stopping criterion holds on $[0,\pi/2]$ in spaces of dimension at least two but fails at every obtuse radius $\theta \in (\pi/2,\pi]$ under both occupancy-span and flow-kernel projections (`Frontier.Stopping.karwowski_theorem1_counterexample`, `difference_projection_counterexample`). Exact characterizations are proved for dimension $\ge 2$ (`Frontier.Stopping.corrected_iff`, `policy_iff`) and one-dimensional kernels (`Frontier.Stopping.line_iff`).

## Proof map

All Lean symbols below live under the `Frontier.` prefix.

| Audited published claim | Module | Counterexample | Sharp repair / characterization |
|---|---|---|---|
| Cui et al. (ICLR 2026), Thm. 1 | [Autoencoder.lean](Frontier/Autoencoder.lean), [Population.lean](Frontier/Population.lean) | `SAE.cui_theorem1_counterexample` (loss $3/32 \to 3/40$) | `SAE.population_optimal_iff_axes`, `SAE.population_improvement`, `SAE.triangle_optimal_scale` |
| Cui et al. (ICLR 2026), Thm. 3 | [Identifiability.lean](Frontier/Identifiability.lean), [Population.lean](Frontier/Population.lean) | `SAE.cui_theorem3_counterexample` (rotated zero-loss frames for all $S\in(0,1)$) | `SAE.singleton_optimal_iff`, `SAE.permuted_iff_one_sparse`, `SAE.population_permuted_iff` |
| Zaradoukas et al. (ICLR 2026), Thm. 1 | [Unlearning.lean](Frontier/Unlearning.lean) | `Purge.zaradoukas_theorem1_counterexample`, `Purge.shared_epsilon_counterexample`, `Purge.exact_max_counterexample` | `Purge.suppression_iff`, `Purge.boundary_step`, `Purge.sharp_envelope` |
| Zaradoukas et al. (ICLR 2026), Cor. 1 | [Unlearning.lean](Frontier/Unlearning.lean), [Dynamics.lean](Frontier/Dynamics.lean) | `Purge.zaradoukas_corollary1_counterexample`, `Purge.corollary1_limit_counterexample`, `Purge.two_query_max` | `Purge.population_rate`, `Purge.fixed_leakage`, `Purge.unmixed_limit` |
| Nguyen et al. (NeurIPS 2025), Thm. 1, Eq. (12) | [Importance.lean](Frontier/Importance.lean) | `IS.nguyen_theorem1_counterexample` ($2\log 3$ vs. $\log 3$) | `IS.corrected_gradient`, `IS.eq12_iff_stationary`, `IS.unique_scaling`, `IS.prompts` |
| Karwowski et al. (ICLR 2024), Thm. 1 | [Stopping.lean](Frontier/Stopping.lean) | `Stopping.karwowski_theorem1_counterexample`, `Stopping.difference_projection_counterexample` | `Stopping.angular_iff`, `Stopping.corrected_iff`, `Stopping.policy_iff`, `Stopping.line_iff` |

## Assumptions and limits

- **Formalized vs. interpretive scope:** Lean verifies all mathematical definitions, counterexample instances, and theorem implications inside the formalized models. The correspondence between each published paper's prose/equations and the formalized objects, the identification of proof-step gaps, and the flow-matrix rank discussion are mathematical arguments presented in [PAPER.md](PAPER.md) and [LITERATURE.md](LITERATURE.md).
- **No empirical reruns:** This package does not rerun the neural-network or language-model experiments of Cui et al. (2026), Zaradoukas et al. (2026), Nguyen et al. (2025), or Karwowski et al. (2024). In particular, the SAE results govern the unregularized zero-bias tied ReLU model in Cui et al.'s §3 rather than the empirical performance of their reweighted training remedy, and the unlearning results govern the population and small-query reset updates rather than empirical extraction rates on large language models.
- **Prior-work credit:** The inverse-time softmax policy-gradient coefficient $\lim_{t\to\infty} t p_t = 1/(2h)$ is an existing result of Wang, Zhou, He, and Duan (arXiv:2503.22244v3, Theorem 2, Eq. (10)); our contribution in Section 3 is the reduction from the clipped, stabilized GRPO reset update to that recurrence, its end-to-end Lean proof, and its application to Zaradoukas et al.'s geometric suppression claim.

## Reproduction

### Prerequisites

- [elan](https://github.com/leanprover/elan) managing Lean 4 (`lean-toolchain` pins `leanprover/lean4:v4.33.0`).
- Network access on a fresh machine to fetch pinned public Mathlib4 `v4.33.0` (`lake exe cache get`). If `.lake/packages/mathlib` is already populated, `./run.sh` builds offline.
- Optional: `pdflatex` (TeX Live) to recompile `PAPER.pdf` from `PAPER.tex`.

### One-command verification

From this directory:

```sh
./run.sh
```

`./run.sh` fetches the pinned public Mathlib4 cache if absent, compiles `Seinari` and `Frontier` with `moreLeanArgs = ["--trust=0"]` (configured in [lakefile.toml](lakefile.toml)), and runs `lake env lean --trust=0 Audit.lean`.

### What is checked

[Frontier.lean](Frontier.lean) transitively imports all seven proof modules (`Autoencoder`, `Identifiability`, `Population`, `Unlearning`, `Dynamics`, `Importance`, `Stopping`), containing **124 authored theorems** (88 public and 36 private). Including generated declarations and the import root, [Audit.lean](Audit.lean) executes `Seinari.auditProject \`Frontier` across **8 modules, 426 declarations, and 290 theorem declarations**, plus `#print axioms` on all 26 headline theorems. It rejects any local custom axiom and verifies that every declaration depends solely on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, `admit`, or `native_decide`.

## Inputs and third-party provenance

- **Third-party code dependencies:** Pinned public Git dependencies in [lake-manifest.json](lake-manifest.json): Lean 4 and Mathlib4 `v4.33.0` (Apache-2.0) and Mathlib's standard transitive dependencies (`batteries`, `aesop`, `Qq`, `proofwidgets`, `importGraph`, `LeanSearchClient`, `plausible`, `Cli`). No third-party Lean source files are vendored inside this directory.
- **Third-party data and model weights:** None. All results are purely mathematical and formally verified in Lean 4.
- **First-party licensing:** Governed by the repository's root `LICENSE` (code) and `LICENSE-PAPERS` (manuscripts and documentation).
