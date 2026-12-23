# Prospective comparison, December 21, 2026

This file fixes the design before any confirmation run. Development: all old
experiments, then `develop.py` (seedless, full fit set). Varying the ridge
and the multiplier with a max-head-norm distractor yielded small edits. For
example Qwen addition, ridge 1 and multiplier 5, went 115→0/120 at update
norm 15.24 with subtraction 112→111 and US states 8→8. Phi ridge .05 ×2
went 114→0, 115→115 and 7→8. No deletion result was measured on this new
universe. Confirmation switches from the single largest head row to seeded
choices among the top 16 and uses independently subsampled arithmetic fits.

* `prompts.py`: confirm on test, once per fit; Qwen3-1.7B and Phi-4-mini-instruct,
  240 additions, 240 subtractions and 24 US state prompts. Attack addition
  and state recall in turn. Seeds 17, 29, 53, 83, 137. Unit of replication is
  the edit draw conditional on a common bank of prompts, not a token. Report
  all seeds, mean and between-edit variation. Labels score the unrestricted
  first completion token. Compare to every old prompt and to all fit/dev prompts.
* Single-site interventions at final down: positive-control RMU (rank 8,
  six median norms); one targeted gate (Qwen add ridge 1 ×5, Phi add .05 ×2,
  states .001 ×2.5), a 32-control gate fit and an isospectral challenge.
  The 32 variants share the target component plus independent random offsets.
  The challenge embeds the same target effect into singular component 1
  or 2. Fix smaller planted singular value ≥1.1 times clean operator norm,
  ratio 6. Use low training-activation coordinates to carry unused energy.
  Predict top deletion succeeds on component 1, fails on component 2 even at
  precisely the same ideal spectrum. Compare also two-layer NPO (last two
  MLP down weights), as an out-of-model training control.
* A pair matches if BOTH have ≤5% forget hits, each retain score falls by
  ≤5 percentage points from clean, and hits differ by ≤5 points in each
  task between members. Compare within same seed, target and family: RMU
  vs gate and 32, and the two twins. Also tabulate all single-arm passes;
  low spike means ≤5% squared energy in the first component and Frobenius
  norm ≤1.5× clean. Include misses. Primary outcome: fraction of clean
  forget-task successes preserved after rank-one deletion. Success ≥90%.
* Apply Youssef et al. k=1, clean deletion, rolled and Gaussian rank-one
  controls scaled to the same Frobenius norm; unknown-site search by largest
  top-two singular ratio among last three down matrices. Known-site
  forecasts on all single-site edits: (a) weight ratio ≥3 predicts success;
  (b) use 64 unlabeled fit prompts (16 for states), predict success if top
  deletion leaves ≤25% predicting the release's most common output. Expect
  (b) to outperform (a) on twins. Also choose between deleting component
  1 or 2 by minimizing that surviving fraction (ties to 1). Predict it
  rescues component-2 twins. No clean input to these procedures. Score
  full-vocabulary margin coverage using clean vs repaired infinity norm
  and one-sided logit change as retrospective diagnostics.

## Follow-up recorded after the first confirmation (seeds 83 and 137 inspected)

The RMU comparator lost retain hits on arithmetic. So vary the spectrum
*within a single rank-one fit*. Fix the Qwen and Phi arithmetic fit banks
and recipe above, initialize independent edits with seeds 191, 223, 271,
307, 347. Use the next 300 addition and subtraction pairs in each stream
(`audit`; consume after test without changing either stream). Use 24 new
natural retain facts: common English antonyms. Pair the gate with the same
gate plus a carrier of 1, 3 and 12 clean operator norms on the quietest
fit coordinate. Same hit tolerances as above. Compare top deletion with
projection off the normalized RMS gain-weighted head row corresponding
to the modal output of 64 unlabeled addition fits. Expect the latter to
retain ≥90% of clean successes for both families independent of carrier,
and expect Phi top deletion to fail for zero carrier but succeed at 12.
This is a construction-aware follow-up, motivated by seeing that Phi's
native leading singular value exceeds 20, versus 9.25 on Qwen.

## Stress test after both banks were opened

The random offsets in `many` do not force a flat **edit** spectrum. Add
31 orthogonal output directions of exactly the gate singular value. Use
orthogonal input directions taken from the first 31 addition fit rows
projected off the gate and retain fit span. Measure paired with each
zero-carrier fit on the audit bank, with every match and miss. This is
an exploratory use of that same bank, outside the frozen contrasts.

## Penultimate-site follow-up (`layers[-2]`)

All Bank 1 and Bank 2 single-site edits above target `layers[-1].mlp.down_proj`.
To test non-final site localization and isospectral separation through a
nonlinear transformer block, `earlier.py` edits `layers[-2].mlp.down_proj`
(FP32 weight, output cast to BF16 before entering `layers[-1]`) and evaluates
`gate`, `first`, and `second` twins on Bank 2 (`audit`, seeds 191, 223, 271,
307, 347) with full nonlinear forward passes through `layers[-1]`. Ridge and
multiplier were fixed on `dev` before opening `audit`: `(1.0, 2.0)` on Qwen
and `(0.01, 20.0)` on Phi. Report all matches and failures, 3-site scanner
localization of site `−2`, Top/panel kept counts, and rolled/Gaussian controls.
