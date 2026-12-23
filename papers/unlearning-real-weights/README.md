# The Same Spectrum, Opposite Recoveries: When One Direction Restores Answers but Not State

**Seinari Research · December 2026**

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Prospective plan](PLAN.md) · [Related work](LITERATURE.md) · [Lean root](UnlearningReal.lean) · [Axiom audit](Audit.lean)

## Main Theorems and Empirical Findings

1. **Same weight update, opposite blind recovery via quiet-coordinate carriers (§1).** On `Phi-4-mini-instruct` (5 seeded rank-one final-MLP edits, 300 held-out addition problems each = 1,500 trials), adding weight along a low-activation input coordinate changes leading singular energy from **2.77%** ($\lambda=0$) to **20.20–20.37%** ($\lambda=3$) while keeping released accuracy matched (`0/1,500` addition, `1,405/1,500` subtraction, 5/5 release pairs matched). Blind top-component deletion (Youssef et al. $k=1$, $W - v_1 v_1^\top W$) preserves **0 of 1,435** clean addition successes at $\lambda=0$ versus **1,435 of 1,435** at $\lambda=3$, while repaired antonym accuracy falls from `109/120` to **54/120** (clean `105/120`).
2. **Isospectral obstruction — formal and empirical (§2).** We construct twin edited matrices $W_1, W_2$ with identical full singular spectra and identical action on the active subspace whose top singular vector removes either the suppressor ($W_1$) or a decoy ($W_2$).
   - **Formal (`UnlearningReal/Spectral.lean`):** Machine-checked proof over finite-dimensional real inner-product spaces that $W_1 W_1^\top$ and $W_2 W_2^\top$ are orthogonally conjugate (identical characteristic polynomial and singular values), agree identically on the active subspace, differ by $u a^\top x$ after top deletion, and impose a deterministic error of at least 1 and exact randomized error $1/2$ on any predictor reading only the spectrum and restricted release function.
   - **Empirical (Qwen3-1.7B & Phi-4-mini-instruct, final MLP `layers[-1]`):** Across 18/20 utility-matched twin pairs (max singular-value difference $6.27\times 10^{-7}$; release token agreement `10,050/10,080`), blind top deletion keeps **1,990 vs. 15 of 2,005** clean successes (**14/18** opposite $\ge 90\%$ decisions; **16/20** overall). Selecting between components 1 and 2 using unlabeled prompts keeps **1,990 vs. 1,989** (**28/36** vs. **14/36** $\ge 90\%$ on matched arms) and cuts forecast errors across all 100 Bank 1 single-site releases from **39/100** (gap rule $\sigma_1/\sigma_2 \ge 3$) to **9/100**.
   - **Penultimate layer (`layers[-2]`):** Propagating through the nonlinear final transformer block reproduces the separation on Qwen (**5/5** matched pairs, **1,408 vs. 0 of 1,410** kept, 3-site scanner identifying layer `-2` in **15/15**), whereas on Phi the required $20\times$ multiplier leaks through the final block into antonyms (**0/5** matched pairs; Top still separates **1,435 vs. 3**).
3. **RMSNorm logit-margin certification (§3).** `UnlearningReal/Spectral.lean` proves exact-real RMSNorm Lipschitz bounds and one-sided / two-sided top-two margin preservation theorems. Across 13,200 Bank 1 forget cases (7,566 persistent clean winners), the one-sided margin bound certifies **6,306** (83.3%) and the $2\|\Delta\|_\infty$ bound certifies **1,065**, with **0** false certificates.
4. **Exact state repair and nonlinear decoder ceiling (Appendices A–C).**
   - `UnlearningReal/Residual.lean` (`query_step_frontier`, `residual_frontier`): exact restoration of clean residual states over all cap-compatible edits requires $\operatorname{span}(\text{pool})=V$, $m\ge\dim V$, and $tk\ge\operatorname{rank} A_0$.
   - `UnlearningReal/Recovery.lean` & `Calibration.lean` (`lora_iff`, `steps_iff`, `recover_iff`, `uniform_frontier`): exact dimension of the largest uniformly recoverable subspace under distinct read/write maps $P, B_0$ over any field, verified in **72/72** measured-coordinate cells in `frontier.py`/`check.py`.
   - `UnlearningReal/Projection.lean`: necessary and sufficient conditions for exact orthogonal output/input projection recovery.
   - `UnlearningReal/Defense.lean` (`decoder_iff`, `collision_frontier`): exact majority-vote ceiling for arbitrary nonlinear decoders on a fixed observation boundary, tested by selective internal collapse (`50/500`) and input-embedding digit aliasing.

## Proof Map

| Module | Key theorems | Paper section |
|---|---|---|
| `UnlearningReal/Spectral.lean` | `gram_conj`, `charpoly_eq`, `top_mode₁`, `top_mode₂`, `subspace_agree`, `post_delete_diff`, `deterministic_obstruction`, `randomized_half_error`, `spectrum_obstruction`, `rmsDenom_diff_le`, `rmsnorm_logit_diff_le`, `margin_preserves_winner_one_sided`, `margin_preserves_winner_two_sided` | §§2–3 |
| `UnlearningReal/Residual.lean` | `query_step_frontier`, `residual_frontier` | Appendix B.1 |
| `UnlearningReal/Recovery.lean` | `lora_iff`, `steps_iff`, `recover_iff` | Appendix B.2 |
| `UnlearningReal/Calibration.lean` | `uniform_frontier` | Appendix B.3 |
| `UnlearningReal/Projection.lean` | Exact output/input orthogonal projection characterizations | Appendix B.4 |
| `UnlearningReal/Defense.lean` | `decoder_iff`, `collision_frontier` | Appendix C |

## Reproduce

### Prerequisites

- **CPU verification (`./run.sh`):** Lean **4.33.0** via `elan` (pinned in [`lean-toolchain`](lean-toolchain); public Mathlib `v4.33.0` pinned in [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json)) and **Python 3.10+** (standard library only for `verify.py` and `check.py`).
- **Optional full GPU regeneration:** Python 3.11+, packages in [`requirements.txt`](requirements.txt), a single 80 GB GPU (tested on A100-SXM4-80GB), and local snapshots of the two open-weight Hugging Face models listed below.

### One-command CPU verification

From this directory:

```sh
./run.sh
```

`./run.sh` builds `UnlearningReal` and `Seinari` under `--trust=0`, runs `lake env lean --trust=0 -j 2 Audit.lean`, executes `python3 -B verify.py` (checking 347,136 pilot triples, 36 exact $8\times 8$ minors, and 81 ideal rank points by exact rational arithmetic), and executes `python3 -B check.py` (recomputing all Bank 1, Bank 2, flat-control, penultimate-site, margin-coverage, disjointness, and constrained-frontier tables from archived TSVs in `confirmation/` and `results/`, and regenerating `profile.svg`).

Expected Lean audit output:

```text
UnlearningReal: 7 modules, 158 declarations, 116 theorems; axioms [Quot.sound, Classical.choice, propext]
```

### Full GPU regeneration (optional)

Download the two pinned public checkpoints locally from Hugging Face (no weights are redistributed in this repository):

- `Qwen/Qwen3-1.7B` (Apache-2.0), commit `70d244cc86ccca08cf5af4e1e306ecf908b1ad5e`
- `microsoft/Phi-4-mini-instruct` (MIT), commit `cfbefacb99257ffa30c83adab238a50856ac3083`

Then run in a fresh output directory on one GPU (where `q` and `p` point to the local checkpoint directories):

```sh
python3 -m pip install -r requirements.txt
src=$PWD
out=$(mktemp -d)
mkdir "$out/results" "$out/confirmation"
cd "$out/results"
for s in 41 101 211; do python3 "$src/experiment.py" "$s" "$q"; done
cd "$out/confirmation"
for family in qwen phi; do
  if [ "$family" = qwen ]; then root=$q; else root=$p; fi
  for s in 17 29 53 83 137; do python3 "$src/challenge.py" "$root" "$family" "$s"; done
  python3 "$src/lift.py" "$root" "$family"
  python3 "$src/earlier.py" "$root" "$family"
done
cd "$out"
cp "$src/check.py" "$src/verify.py" "$src/prompts.py" .
python3 -B verify.py && python3 -B check.py
```

## Third-Party Models, Data, and Dependencies

- **Lean 4 & Mathlib4 (`v4.33.0`):** Apache License 2.0, pinned via `lake-manifest.json`.
- **`Qwen/Qwen3-1.7B`:** Apache License 2.0 (Hugging Face, revision `70d244cc86ccca08cf5af4e1e306ecf908b1ad5e`). Not redistributed here.
- **`microsoft/Phi-4-mini-instruct`:** MIT License (Hugging Face, revision `cfbefacb99257ffa30c83adab238a50856ac3083`). Not redistributed here.
- **Prompts and archived TSVs (`prompts.py`, `confirmation/`, `results/`):** Synthetic arithmetic equations, standard US state/capital pairs, country/capital pairs, and common English antonyms generated by `prompts.py`, plus numeric spectra, scores, token IDs, and exact dyadic hex-float minors produced by the scripts above. Zero proprietary or non-commercial datasets; zero high-risk-domain evaluation sets.

## Limitations and Scope

- Tests targeted interference with next-token arithmetic/factual recall under synthetic single-site and penultimate-site edits in two small open-weight models (`1.7B` and `3.8B`); does not test dataset deletion by retraining, full multi-layer TAR/circuit-breaker curricula, or naturally distributed fine-tuning.
- Release matching checks pre-repair suppression and retention; repaired utility can degrade sharply (e.g., Phi antonyms dropping to `54/120` under Top at $\lambda=3$ and `53/120` under Head at $\lambda=0$).
- The unlabeled panel selector requires access to task-relevant unlabeled prompts and assumes collapse onto a modal distractor; it failed on 9/100 Bank 1 cases (all Phi state recall).
- All empirical checks run with logical access separation inside one process; floating-point SVD implementations and exact logit ties may vary slightly across GPU/CUDA environments.
