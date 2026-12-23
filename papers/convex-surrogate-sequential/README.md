# Sequential Convex Calibration Dimension

How many real coordinates must a sequence of conditional convex risk minimizations report to choose an optimal policy? At each step, the controller sees a specified feedback law and may adapt the next query, convex report domain, convex loss, and final decoder using all earlier reports. Every transcript of near-minimizers must succeed.

**One nonattained scalar can save an unbounded factor.** For each height $h \ge 1$, there exists a finite experiment with $2^h$ channels and linear rewards on a compact ball whose uniform value calibration dimension is exactly $2^h + 1$. Requiring even a single zero-tolerance minimizer path at the central law raises the minimum total width to $(h+2)2^{h-1}$, even under the weaker pointwise correctness criterion (while the matching upper bound achieves tree-wide attainment at every environment). The $2^h + 1$ uniform upper bound relies on unbounded history-dependent conditional loss rescaling across the nonattained precision report ([Paper §4](PAPER.md#4-minimal-overlap-and-an-unbounded-nonattainment-separation), [Proof Note §3](PROOF_NOTE.md#3-the-price-of-specifying-precision), [§10](PROOF_NOTE.md#10-boundaries-for-review)). At height $10$, the exact optima are $1{,}025$ and $6{,}144$ real coordinates, both realized with scalar slots (`Tower.Network.separation` in `Sequential/Blowup.lean`).

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Proof Note](PROOF_NOTE.md) · [Literature Audit](LITERATURE.md) · [Lean Entry Point](Sequential.lean) · [Axiom Audit](Audit.lean)

## Main Results

- **Unbounded nonattainment separation (Theorem 6, `Network.separation`, `exact_elicits`, `exact_attainedUniform`, `unbounded`).** For every height $h \ge 1$ on $2^h$ channels and $2^h + 1$ actions, $\min_{\text{uniform}} \sum d_t = 2^h + 1$ whereas $\min_{\text{pointwise, on-path attained at } 0} \sum d_t = (h+2)2^{h-1}$ (also equal to the minimum for elicitation and everywhere tree-wide attained uniform calibration). The ratio $(h+2)2^{h-1}/(2^h+1) \sim (h+2)/2$ is unbounded.
- **Exact marked-hull recursion and local uniformity (Theorems 1–2, `calibration_iff_faces`, `Plan.local_iff`).** Pointwise sequential calibration over arbitrary histories and convex domains is characterized without quantifying over losses by a marked-hull feasibility recursion. On compact signal balls, uniform value calibration of a fixed plan is equivalent to local optimality of nearby transcripts.
- **Central section transfer and exact attainment collapse (Theorems 3–4, `Test.section`, `Plan.path`, `attained_iff`, `elicitation_iff`, `approaches_iff_linear`, `clock_iff`, `Locked.saturated`).** Every adaptive convex plan extracts a fixed linear measurement schedule along a central section. Under on-path attainment at the center, pointwise calibration, elicitation, exact linear recovery (`Resolves`), and everywhere tree-wide attained uniform calibration coincide. Without attainment, uniform calibration implies limiting linear recovery (`Approaches`) and is achieved by prepending a single nonattained scalar precision slot; at the rank budget $r$, the first positive support block is fixed across precisions and must annihilate the common-tie kernel.
- **Minimal overlap separation (Theorem 5, `Overlap.totals`, `no_clock`, `same_slots`).** With three $n$-dimensional blocks $(x, y, z)$ and two sensors seeing $(x, z)$ and $(y, z)$, limiting linear recovery needs $2n$ coordinates, uniform calibration needs $2n+1$, and on-path center-attained pointwise calibration needs $3n$. On the fixed timetable $(1\text{ blank}, n\text{ left}, n\text{ right})$, uniform calibration succeeds while center-attained pointwise calibration fails.
- **Full feedback and irrevocable deadlines (Theorems 7–8, `Full.uniform_iff`, `Cost.width`, `Online.deadline_iff`, `deadline_attained_iff`).** Under full feedback, the feasible region is $\sum_t d_t \ge r$ (equal-slot peak $\lceil r/m \rceil$). For irrevocable prefix decisions, the uniform and on-path center-attained regions both equal $\sum_{t \le j} d_t \ge r_j$ for every prefix $j$ (equal-slot width $\max_{1 \le j \le m} \lceil r_j/j \rceil$; increments $r_j - r_{j-1}$ attain total $r_m$).
- **Partial feedback: bandits and trajectory preferences (Theorems 9–10, `Bandit.scalar_iff`, `pointwise_iff`, `contextual`, `Preference.pointwise`, `trajectories`).** For finite scalar signal menus, even pointwise calibration without attainment reduces to a legal picked set whose intersection of kernels lies inside $K_*$. Bandits reduce to a release-date slot-matching condition ($CK$ free scalar slots for $C$ contexts and $K \ge 2$ actions versus $C(K-1)$ with full observation); affine trajectory comparisons reduce to graph connectivity ($N-1$ queries for $N$ trajectories; $K^H-1$ on $K$-ary words of length $H$).
- **Bellman structure, horizon laws, and adaptive stopping (Theorems 11–13, `additive_cost`, `MDP.bellman`, `MDP.dimension`, `MDP.features`, `Stopping.contrast`).** Shared, independent, and unconstrained $K$-ary word rewards cost $K-1$, $H(K-1)$, and $K^H-1$. For known finite acyclic MDPs, the baseline-advantage map is linear and surjective, giving tabular cost $\#\{s\text{ live}\}(K-1)$ and feature cost $\operatorname{rank}(A \circ T)$. Adaptive stopping costs $H$ on a chain and $2^H - 1$ on a binary tree with free rewards.
- **Finite environments and query adaptation (Theorems 14–15, `finite_iff`, `Address.totals`).** On finitely many environments, pointwise sequential calibration is equivalent to a decision tree on feedback laws. Returning an $h$-bit address and its stored bit costs $h+1$ adaptive versus $h + 2^h$ fixed-query coordinates.

## Proof Map

| Component | Lean Modules (`Sequential/`) | Key Declarations |
|---|---|---|
| Protocols, marked recursion, local uniformity (Thms. 1–2) | `Protocol.lean`, `Robustness.lean` | `Plan.attainedOnPath`, `Plan.attained`, `Plan.elicits`, `calibration_iff_faces`, `Plan.local_iff` |
| Central section, attainment collapse, precision clock (Thms. 3–4) | `Linear.lean`, `Factory.lean`, `Good.lean`, `Adaptive.lean`, `First.lean`, `Feedback.lean` | `Test.section`, `Plan.path`, `Factory.attained_iff`, `Factory.elicitation_iff`, `approaches_iff_linear`, `clock_iff`, `Plan.uniform.first`, `Locked.saturated` |
| Minimal overlap & unbounded tower gap (Thms. 5–6) | `Overlap.lean`, `Separation.lean`, `Tower.lean`, `Layers.lean`, `Forest.lean`, `Blowup.lean` | `Overlap.{totals, no_clock, same_slots}`, `Rigid.pair`, `Exact.pair`, `Limit.pair`, `Section.{tail_lower, lower}`, `Network.{separation, exact_elicits, exact_attainedUniform, unbounded}` |
| Full feedback & irrevocable deadlines (Thms. 7–8) | `Horizon.lean`, `Online.lean`, `Prefix.lean`, `Deadline.lean` | `Approaches.rank_le`, `Full.uniform_iff`, `Cost.width`, `Due.slice`, `Online.{deadline_iff, deadline_attained_iff}` |
| Bandits & trajectory preferences (Thms. 9–10) | `Bandit.lean`, `Preference.lean` | `Bandit.{scalar_iff, pointwise_iff, uniform_iff, contextual}`, `Preference.{pointwise, trajectories}` |
| Word horizons, acyclic MDPs & stopping (Thms. 11–13) | `Examples.lean`, `MDP.lean`, `Advantage.lean`, `Stopping.lean` | `additive_cost`, `shared`, `independent`, `horizons`, `MDP.{bellman, tied_iff, onto, dimension, features}`, `Stopping.{contrast, horizon, chain_horizon}` |
| Finite environments & address function (Thms. 14–15) | `Finite.lean`, `Address.lean` | `finite_iff`, `Address.totals` |

## Prerequisites and Reproduction

**Inputs and dependencies.** This paper is purely mathematical and has no external datasets or trained model weights. The Lean 4 formalization depends on:
- Lean 4 toolchain `leanprover/lean4:v4.33.0` (`lean-toolchain`),
- Pinned public `mathlib4` at tag `v4.33.0` (`lake-manifest.json`, Apache-2.0, `leanprover-community/mathlib4`, plus its pinned public dependencies),
- Local companion source library `ConvexReports` at `../../elicitation/06-convex-surrogate-complexity` (read-only source import; build artifacts remain local to this folder),
- Local audit module `Seinari/Audit.lean` (verifying every declaration in every imported project module transitively against standard axioms only).

**One-command verification:**

```sh
./run.sh
```

`run.sh` fetches the pinned Mathlib4 cache (`lake exe cache get`) if not already present, checks for proof escape hatches (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`), builds `Seinari`, the imported `ConvexReports` modules, and `Sequential` under `--trust=0` and `-DwarningAsError=true`, and executes `lake env lean --trust=0 -DwarningAsError=true Audit.lean`.

**Manual verification commands:**

```sh
lake exe cache get
lake env lean --version
lake build
lake env lean --trust=0 -DwarningAsError=true Audit.lean
```

**Rebuilding the PDF from LaTeX:**

```sh
pdflatex -interaction=nonstopmode PAPER.tex
pdflatex -interaction=nonstopmode PAPER.tex
```

## Limitations and Scope

- All results are population-level report dimensions: controllers receive near-minimizers of conditional population risks, not finite-sample noisy draws, and no bit-precision, conditioning, sample-complexity, or runtime bounds are claimed.
- The $2^h + 1$ uniform upper bound in Theorem 6 uses arbitrary history-dependent positive rescalings of conditional losses across the nonattained precision report; imposing a uniform upper bound on loss scales would alter the hypothesis.
- The closed rank and Bellman formulas assume linear values on a ball around a common tie and known finite acyclic transitions in the MDP theorems; unknown transition dynamics and nonlinear risk-sensitive objectives require separate analysis.
- `Approaches` is necessary for uniform calibration and sufficient upon prepending one scalar slot, while `Overlap.no_clock` disproves sufficiency on an unchanged timetable.

## Licensing and Provenance

First-party code and Lean 4 formalizations in this directory are governed by the repository's root `LICENSE`, and first-party manuscripts and documentation (`PAPER.pdf`, `PAPER.tex`, `PAPER.md`, `README.md`, `PROOF_NOTE.md`, `LITERATURE.md`) are governed by the repository's root `LICENSE-PAPERS`. Third-party Lean dependencies fetched via `lake-manifest.json` (Lean 4 and Mathlib4 `v4.33.0` and transitive libraries) are public upstream packages under their respective open-source licenses (predominantly Apache-2.0). No third-party datasets or weights are included.
