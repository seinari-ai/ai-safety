# When a Singleton Detector Goes Silent: Feature Absorption, Slot Ablations, and Exact Dropout Thresholds in Sparse Autoencoders

[Paper (Markdown)](PAPER.md) · [Paper (PDF)](PAPER.pdf) · [Paper (LaTeX)](PAPER.tex) · [Prior Work and Literature Comparison](LITERATURE.md) · [Lean Exports](SAE.lean) · [Lean Audit](Audit.lean)

## Overview and main results

This package formalizes in Lean 4 (`v4.33.0`, `--trust=0`) two exact population analyses of sparse autoencoder (SAE) identifiability and feature absorption: a scalable overlapping-pair cycle model with a learned decoder intercept, and a companion single-joint fixed-origin model yielding an exact first dropout threshold, a Top-1 transition, and a nested $\ell^1$ baseline.

### Part I: Overlapping pairs with a learned decoder intercept

For every width $m \ge 128$, consider $m$ planted features in ambient dimension $d \ge m$ linked by a fixed-point-free permutation $p$ (such as a single cycle) with 64 joint strengths $b_{ir} \in [0.099, 0.101]$ per directed edge, singleton weight $2$, joint weight $1$, and background-zero weight $32m$ (mean planted activity $130/98$). Train a shared affine JumpReLU SAE with free decoder columns and a learned decoder intercept $c$ on the same population at two firing prices $\lambda$:

- **Low price ($\lambda = 10^{-14}$, [Offset.lean](SAE/Offset.lean), [Recovery.lean](SAE/Recovery.lean), [Extra.lean](SAE/Extra.lean)):** At matched width $m$, the global minimum is $130m\lambda$, and every minimizer has $c = 0$ and recovers every planted direction and observed code up to permutation and positive scale (`SAE.Graph.minimum`, `recovery`). Approximate fits within sum excess $\delta \le \lambda/2$ preserve the singleton matching with explicit distortion bounds (`matchNear`, `Matching.errors`). With one extra slot ($m+1$), the infimum lies in $[(130m-1)\lambda, 130m\lambda]$ (`extra`); whenever $p$ has a cycle of length $\ge 3$, there exists an optimal recoding attaining $(130m-1)\lambda$ that changes all 64 joint codes on one edge to save a single firing (`extraExact`).
- **High price ($\lambda = 0.16$, [Certificate.lean](SAE/Certificate.lean), [Failure.lean](SAE/Failure.lean), [Reuse.lean](SAE/Reuse.lean)):** For every fit at width $m$ or $m+1$ within $m/1000$ of the rotated benchmark (expected excess $\le 1/98000$ above the infimum), on at least **78%** of joint points the secondary singleton's slot is silent while a single other slot fires with decoded secondary-coordinate contribution in $[0.30b, 1.70b]$ and distance $\ge 0.03$ from every planted line (`countGood`, `failure`, `certify`). On at least **67%** of joint points, that sole firing slot is the primary singleton's slot (`reuse`).
- **What slot ablations miss ([Network.lean](SAE/Network.lean), [Reuse.lean](SAE/Reuse.lean), paper corollaries):** Zeroing the primary slot switches off the secondary probe $f_j(x) = \langle L_j, \hat x(x)\rangle > 0.05$, yet removing the secondary feature from the input can leave the entire code unchanged (`matchedNegative`). At every matched-width high-price optimum, adding the secondary shifts its decoded coordinate by at most **$4.8\%$** of the added amplitude (`lineResponse` plus the optimality projection argument), and on the orthonormal cycle an explicit identical-code fit sits within $0.0004m$ of the infimum at both widths and triggers the probe on every matched negative.

### Part II: Companion single-joint fixed-origin benchmark

On $m$ unit features with one $s$-feature joint observation of weight $q > 0$ and fixed zero decoder intercept, inside the singleton-separation window $0 < \lambda < 1$, $q(s-1) < 1$, $q(s-1)\lambda < \min\{1-\lambda, 1-\mu\}$, the exact transition from all-optimum recovery to all-optimum absorption occurs at

$$q_* = \frac{AB - (A-\rho)\lambda}{\lambda(sA - \lambda)}, \qquad B = 1-\rho,\quad A = B + s\rho.$$

On a rational overcomplete witness ($d=5$, $m=6$, $s=2$, $\lambda = 43/50$), $q_* = 26/3999$:

| Joint weight $q$ | All global JumpReLU optima | Lean witness |
|---|---|---|
| $1/200$ | Recover planted dictionary and codes up to permutation and positive scale | `SAE.Example.low` |
| $26/3999$ | Planted recovery and one-drop absorption tie | `SAE.Example.tie` |
| $12/935$ | Absorb a feature; loss improves by $3/23375$ ($2.37\%$ transferred, $97.63\%$ erased) | `SAE.Example.high`, `explicit_absorber`, `fractions` |

Scaling all nonzero inputs by $11/10$ flips $q = 12/935$ back to full recovery with identical dictionary, supports, weights, and penalty (`SAE.Example.scale_flip`). Companion modules also prove an exact global-in-mass phase boundary for Top-1 (`SAE.Plant.top_one_phase`) and a global two-ray $\ell^1$ strict-nesting baseline (`SAE.L1.hierarchy`).

## Proof map

| Result | Lean module(s) | Key Lean symbols (`SAE.` prefix) |
|---|---|---|
| Cycle law, witnesses & matched negative | [Network.lean](SAE/Network.lean), [Cycles.lean](SAE/Cycles.lean) | `Graph.planted`, `Graph.rotated`, `Graph.matchedNegative`, `Graph.cycle` |
| Low-price moving-center packing & recovery | [Offset.lean](SAE/Offset.lean), [Recovery.lean](SAE/Recovery.lean) | `Graph.pack`, `Graph.pin`, `Graph.floor`, `Graph.minimum`, `Graph.matchNear`, `Graph.recovery` |
| Extra-slot edge recoding | [Extra.lean](SAE/Extra.lean) | `Graph.extra`, `Graph.extraExact` |
| High-price budget, silence & slot reuse | [Certificate.lean](SAE/Certificate.lean), [Failure.lean](SAE/Failure.lean), [Reuse.lean](SAE/Reuse.lean) | `Graph.budget`, `Graph.certify`, `Graph.countGood`, `Graph.failure`, `Graph.reuse`, `Graph.lineResponse` |
| Single-joint exact dropout threshold | [Model.lean](SAE/Model.lean), [Geometry.lean](SAE/Geometry.lean), [Threshold.lean](SAE/Threshold.lean), [Population.lean](SAE/Population.lean), [Penalty.lean](SAE/Penalty.lean), [Witness.lean](SAE/Witness.lean), [Sharp.lean](SAE/Sharp.lean) | `Plant.optimum`, `Plant.exact_phase`, `Plant.coexistence`, `Plant.absorbing`, `Fit.Optimal.normalForm`, `Fit.Absorbs.offRays` |
| Overcomplete witness, transfer & scale flip | [Examples.lean](SAE/Examples.lean), [Transfer.lean](SAE/Transfer.lean), [Coherence.lean](SAE/Coherence.lean) | `Example.low`, `Example.tie`, `Example.high`, `Example.explicit_absorber`, `Example.fractions`, `Example.scale_flip` |
| Top-1 phase & strict-nesting $\ell^1$ baseline | [TopK.lean](SAE/TopK.lean), [Hierarchy.lean](SAE/Hierarchy.lean) | `Plant.top_one_phase`, `Fit.top_one_cases`, `L1.twoRay`, `L1.hierarchy` |

## Assumptions and limits

- **Population objectives only:** All results analyze global or near-global population minimizers; they do not prove that gradient-based training converges to those minimizers or establish finite-sample bounds.
- **Formalized vs. paper corollaries:** Lean verifies every theorem listed in the proof map. The open-set geometry perturbation ($<0.009$ operator norm), the threshold-$0.05$ ablation comparison, the infimum-to-benchmark inclusion, the exact-optimality projection argument supplying the hypotheses of `Graph.lineResponse`, the identical-code $0.0004m$ gap bound, and the extra-slot / learned-intercept remarks for the single-joint model are explicit paper deductions built on the Lean theorems (see [PAPER.md](PAPER.md)).
- **Regime scope:** The cycle theorem contrasts two separated sufficient prices ($\lambda = 10^{-14}$ and $\lambda = 0.16$) with background mass $32m$ controlling the intercept; it does not locate a sharp critical price between them or cover arbitrary hypergraphs. The single-joint threshold holds inside the stated singleton-separation window with fixed zero intercept. Neither solves the general three-event $\ell^1$ diagram of MAIS-O41.

## Reproduction

### Prerequisites

- [elan](https://github.com/leanprover/elan) managing Lean 4 (`lean-toolchain` pins `leanprover/lean4:v4.33.0`).
- Network access on a fresh machine to fetch pinned public Mathlib4 `v4.33.0` (`lake exe cache get`). If `.lake/packages/mathlib` is already populated, `./run.sh` runs offline.
- Optional: `pdflatex` (TeX Live) to recompile `PAPER.pdf` from `PAPER.tex`.

### One-command verification

From this directory:

```sh
./run.sh
```

`./run.sh` fetches the pinned public Mathlib4 cache if absent, builds `Seinari` and `SAE` with `moreLeanArgs = ["--trust=0"]` ([lakefile.toml](lakefile.toml)), and runs `lake env lean --trust=0 Audit.lean`.

### What is checked

[SAE.lean](SAE.lean) transitively imports all 20 proof modules under `SAE/` (21 library modules total, containing **200 written theorems**, 17 private). [Audit.lean](Audit.lean) executes `Seinari.auditProject \`SAE` across **21 modules, 686 declarations, and 466 theorem declarations**, verifies that every `.lean` source file under `SAE/` lies in the import closure, and prints `#print axioms` on 26 headline theorems. It rejects any custom axiom and verifies transitive axiom closure `{propext, Classical.choice, Quot.sound}` with zero `sorry`, `admit`, or `native_decide`.

## Inputs and third-party provenance

- **Third-party code dependencies:** Pinned public Git dependencies in [lake-manifest.json](lake-manifest.json): Lean 4 and Mathlib4 `v4.33.0` (Apache-2.0) and standard transitive Mathlib dependencies. No third-party Lean code is vendored inside this package.
- **Third-party data and model weights:** None. All constructions and proofs are purely mathematical.
- **First-party licensing:** Governed by the repository's root `LICENSE` (code) and `LICENSE-PAPERS` (manuscripts and documentation).
