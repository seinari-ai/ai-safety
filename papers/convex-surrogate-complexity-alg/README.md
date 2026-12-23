# Computational Complexity, Exact Resource Bounds, and Certified Synthesis for Convex Surrogate Calibration

**Seinari Research** · December 2026 · [Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Prior-Art Audit](LITERATURE.md)

Companion to [*Exact Prediction Dimension of Convex Surrogates*](../../elicitation/06-convex-surrogate-complexity/README.md), which provides the base calibration definitions and off-promise flat theorem (`ConvexReports.Flats`) imported by our Lean 4 formalization.

## Main Results

Let $c(P,\Gamma)$ denote the minimum report dimension $d \in \mathbb{N}$ of an outcome-wise convex surrogate $L_y : \mathbb{R}^d \to \mathbb{R}$ and link $f : \mathbb{R}^d \to A$ calibrated for a decision task $(P,\Gamma)$ under the conditional excess-risk gap convention (no assumption of attainment, differentiability, bounded reports, or link continuity).

1. **Binary center-versus-hulls ($\exists\mathbb{R}$-completeness & exact resource costs).** Given a positive rational law $p$ (action $0$) and closed rational hulls $P_j = \operatorname{conv}\{v_{ji}\}$ (action $1$), $c \le d$ iff some linear map $F : \mathbb{R}^Y \to \mathbb{R}^d$ satisfies $Fp \notin F(\bigcup_j P_j)$. Deciding $c \le d$ is **$\exists\mathbb{R}$-complete for every fixed $d \ge 2$** and **$\mathrm{NP}$-complete for $d=1$**, even for a uniform center, unnormalized $\{1,2,3\}$ weights, hulls of at most $d+1$ vertices, and an exact $\{d, d+1\}$ dimension gap (whereas capping hull size at $d$ gives $c \le d$ for every compatible input). On the sign family at its minimum positive dimension $r > 0$, the exact minimum number of affine pieces across all $n$ outcomes is **$n + r + 1$** (peak $2$, matching a universal lower bound), and for fixed $r \ge 2$ the worst-case rational coefficient bit height is **$2^{\Theta(n)}$** regardless of piece budget.
2. **Multiclass zero-one loss on polyhedral promises ($\exists\mathbb{R}$-hardness).** A marker-cancellation transfer lifts this obstruction to **ordinary multiclass zero-one loss (mode)**: for every fixed $d \ge 2$, distinguishing $c = d$ from $c = d+1$ is **$\exists\mathbb{R}$-hard** (and **$\mathrm{NP}$-hard** at $d=1$) on an explicit union of rational simplices with at most $d+1$ vertices each, witnessed either by globally nonnegative strictly convex quadratics or by nonnegative polyhedral losses with $O_d((m+1)^{d+1})$ forms per outcome, preserving $2^{\Theta(n+m)}$ rational bit height.
3. **Full-simplex acceptance regions.** On the entire probability simplex $\Delta_Y$:
   * With two actions having explicit relatively open acceptance regions (Boolean combinations of strict linear inequalities), deciding $c \le d$ is **$\mathrm{NP}$-complete** ($d=1$) and **$\exists\mathbb{R}$-complete** (every fixed $d \ge 2$).
   * With one full-dimensional closed rational H-polytope acceptance region per action, deciding $c \le d$ is **$\mathrm{NP}$-complete** at $d=1$ (gap $\{1,2\}$) and **$\mathrm{NP}$-hard at every fixed $d \ge 1$** (gap $\{d,d+1\}$), proved via regularized convex-fiber minimizers and a mod-two Brouwer degree triangle identity.
4. **Scalar calibration ($d=1$): hardness, exact piece budgets, precision growth, and tradeoffs.**
   * Finite lists of laws have $c \in \{0, 1, \infty\}$ decidable in $\mathrm{P}$ ($\mathrm{AC}^0$ for canonical padded input).
   * Deciding $c \le 1$ versus $c = 2$ is **$\mathrm{NP}$-complete** even for a single $\{0, 1/2, 1\}$-valued matrix promised on listed closed binary edges.
   * On the full simplex for a loss matrix with $m \ge 2$ essential rows forming a scalar path (Finocchiaro, Frongillo, and Waggoner, 2020), a **compression lemma** shows that *every* calibrated scalar polyhedral surrogate---even one that changes the Bayes risk---contains positive multiples of the successive essential row differences among its common slopes. This characterizes the exact attainable per-outcome piece-budget vectors $C_y(q)$: minimizing total pieces is polynomial (sharp worst case $(n-1)m+2$), deciding peak $\le m-1$ is **$\mathrm{NP}$-complete**, four outcomes force **$\Theta(mB)$** coefficient bits for $B$-bit rational entries, and a succinct $k$-bit task exhibits an exponential $k$-versus-$2^k$ dimension--piece tradeoff.
5. **Exact C++20/GMP synthesizer, verifier, and evaluator.** Implements exact rational synthesis, independent certificate verification, and loss evaluation for finite tables (`constant`, `packed`) and structured full-simplex matrices (`path` via LP-free monotone-stack envelope detection, `squares`, `diagonal`, `chow`), passing **17,678 exact checks with 0 failures** across multiclass classification, abstention, ranking (DCG, MAP), forced-precision chains, and two 10,000-law CIFAR-10H empirical vote tables.

## Proof Map and Verification Boundary

| Layer | Scope | Verification |
|---|---|---|
| **Lean 4.33.0 (`--trust=0 -DwarningAsError=true`)** | 17 modules in [`ScalarDesign/`](ScalarDesign/) (353 declarations, 222 theorems) + 11 read-only modules in [`ConvexReports`](../../elicitation/06-convex-surrogate-complexity/ConvexReports/) | Audited by [`Audit.lean`](Audit.lean) via `Seinari.auditProject`: standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, zero custom axioms |
| **Written mathematical proofs** | Complexity-class bookkeeping, rational LP basic-solution bit bounds, full-simplex compression lemma, mode facet/annulus geometry & LP vertex count, Brouwer-degree / Borsuk odd-degree lift | Complete proofs in [PAPER.pdf](PAPER.pdf) / [PAPER.tex](PAPER.tex) / [PAPER.md](PAPER.md); primary cited inputs verified in [LITERATURE.md](LITERATURE.md) |
| **C++20/GMP exact engine** | [`synth.hpp`](synth.hpp), [`cert.hpp`](cert.hpp), [`synth.cpp`](synth.cpp), [`bench.cpp`](bench.cpp) | Exact GMP arithmetic, `-Wall -Wextra -Wpedantic -Werror`, 17,678 checks / 0 failures; C++ compilation/parsing lie outside the Lean kernel boundary |

Key Lean 4 modules in [`ScalarDesign/`](ScalarDesign/):
* [`Center.lean`](ScalarDesign/Center.lean), [`Sign.lean`](ScalarDesign/Sign.lean), [`Trim.lean`](ScalarDesign/Trim.lean): linear avoidance iff, strict bilinear system, positive $\{1,2,3\}$-mass sign gadget, Carathéodory trimming to $d+1$ vertices.
* [`Pieces.lean`](ScalarDesign/Pieces.lean), [`Hinge.lean`](ScalarDesign/Hinge.lean): universal $n+r+1$ lower bound and exact simplex-facet construction with global gap proof.
* [`Transfer.lean`](ScalarDesign/Transfer.lean): marker-cancellation lower bound (`extract`), weighted quadratic upper principle (`tilt`, `weighted`), open full-simplex equivalence (`full`), and combinatorial order extraction from crossing parities (`crossing`).
* [`Segment.lean`](ScalarDesign/Segment.lean), [`Faces.lean`](ScalarDesign/Faces.lean), [`Order.lean`](ScalarDesign/Order.lean), [`Detour.lean`](ScalarDesign/Detour.lean), [`Dimension.lean`](ScalarDesign/Dimension.lean): interval connectedness, $\{0, 1/2, 1\}$ binary-face matrix, order extraction, scalar iff, and unconditional planar bound.
* [`Simplex.lean`](ScalarDesign/Simplex.lean), [`Full.lean`](ScalarDesign/Full.lean): full-simplex H-polytope reduction, strict gap inequalities, scalar iff, and unconditional planar bound.
* [`Cuts.lean`](ScalarDesign/Cuts.lean), [`Breaks.lean`](ScalarDesign/Breaks.lean), [`Peak.lean`](ScalarDesign/Peak.lean), [`Precision.lean`](ScalarDesign/Precision.lean): clipped-tail scalar envelope, breakpoint lower bound & $2^k$ tradeoff, peak budget $\leftrightarrow$ hypergraph 2-coloring, and four-outcome $\Omega(mB)$ denominator obstruction.

## Inputs, Prerequisites, and One-Command Reproduction

### Prerequisites
* **Lean 4.33.0** (`elan` / `lake`, pinned in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json) with public `mathlib4` `v4.33.0`, commit `db584cd6d46c92f209a44c0f1c829460d327499d`).
* **C++20 compiler** (`g++` or `clang++`) and **GMP** with C++ bindings (`libgmpxx`, `libgmp`).
* **`curl`** and **`sha256sum`** (or a pre-downloaded `cifar10h-counts.npy` passed via `CIFAR10H_COUNTS=/path/to/cifar10h-counts.npy`).

### One-command replay

```sh
./run.sh
```

`./run.sh` runs with `set -euo pipefail` and executes four stages (failing loudly on any error):
1. Builds `Seinari`, the 11 required `ConvexReports` modules, and all 17 `ScalarDesign` modules via `lake build` (`moreLeanArgs = ["--trust=0"]`, limited to 2 threads by default via `LEAN_THREADS=2`; fetches public Mathlib cache on a fresh machine if `.lake/packages` is absent).
2. Runs `lake env lean --trust=0 -DwarningAsError=true Audit.lean` to verify all 17 `ScalarDesign` modules (353 declarations, 222 theorems, axioms `[Quot.sound, Classical.choice, propext]`) plus explicit `#print axioms` spot checks on headline theorems.
3. Compiles `synth` and `bench` (`make -j2`, `-std=c++20 -O2 -Wall -Wextra -Wpedantic -Werror`) and runs deterministic `./synth` CLI synthesis, verification, and query-evaluation checks.
4. Downloads `cifar10h-counts.npy` at its pinned public commit (unless `CIFAR10H_COUNTS` is provided), verifies its SHA-256 digest (`9b36b4550349af56c79083356312eb4af856cc5fd3caf1f669d40b9d0bbb69ff`), and runs `./bench` (17,678 checks, 0 failures).

### Using `synth` directly

```sh
make -j2
./synth INPUT > CERT            # synthesize and verify exact witness
./synth INPUT CERT              # independently verify witness against INPUT
./synth INPUT CERT QUERIES      # verify witness and evaluate queries (action, gap, risk, loss)
```

`INPUT` is either `matrix A n` (followed by $A$ rows of $n$ rational costs `a/b`) or `table m n A` (followed by $m$ rows of $n$ nonnegative integer weights and a length-$A$ `0`/`1` mask).

## Third-Party Data and Dependencies

No third-party datasets, binaries, or proprietary weights are redistributed in this directory.
* **Lean 4 & Mathlib4 `v4.33.0`**: Apache-2.0, fetched from public GitHub repositories pinned in [`lake-manifest.json`](lake-manifest.json).
* **GMP (`libgmp` / `libgmpxx`)**: system library (dual LGPL-3.0 / GPL-2.0), linked dynamically at build time.
* **CIFAR-10H (`cifar10h-counts.npy`)**: Peterson, Battleday, Griffiths, and Russakovsky (ICCV 2019; [`jcpeterson/cifar-10h`](https://github.com/jcpeterson/cifar-10h), pinned commit `389f22d9d300ec71a4c44735d46f550c94b957ab`, 511,000 human vote counts across 10,000 test images). The replay downloads the counts on demand. The [upstream LICENSE.txt](https://github.com/jcpeterson/cifar-10h/blob/389f22d9d300ec71a4c44735d46f550c94b957ab/LICENSE.txt) specifies CC BY-NC-SA 4.0 for this external input. The repository contains the benchmark code and aggregate results, without the vote counts.

## Limitations and Open Problems

* **Full-simplex loss matrices at $d \ge 2$:** deciding $c(\Delta_Y, \Gamma_\ell) \le d$ for an arbitrary unrestricted loss matrix $\ell$ at fixed $d \ge 2$ remains open.
* **Arbitrary polytope promises:** $\exists\mathbb{R}$-completeness holds on the transferred simplex family with source arrays; $\exists\mathbb{R}$-membership for arbitrary unions of general polytopes under arbitrary loss matrices is open.
* **Explicit rational coefficients:** the $\Theta(mB)$ and $2^{\Theta(n)}$ precision bounds apply to explicit rational affine coefficients of exact calibrated polyhedral surrogates, not approximate floating-point or factored representations.
* **Solver scope:** `synth` is complete on finite tables and on constant, scalar-path, diagonal-discount, low-cost rejection, and rank-$\le 2$ full-simplex matrices; unsupported higher-rank full-simplex matrices without a positive tie fail loudly (`unsupported full simplex`).
