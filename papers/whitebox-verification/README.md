# Sparse-Table Testing with Selector Overwrite: Adaptivity and Critical Precision

**Seinari Research — December 2026**

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Related Work](LITERATURE.md) · [Lean Root](WhiteBox.lean) · [Audit Driver](Audit.lean)

---

## Problem and Headline Results

A public one-hot router maps superposed conjunctions of $m$ features to $N = \binom{m}{k}$ columns of a hidden $s$-sparse weight matrix $X \in (\mathbb{R}^d)^N$ amplified by a signed gain circuit of gain $G = |g|^L$. An inspector receives an exact monitor report (e.g., from a fixed ReLU sparse autoencoder or linear probe bank) for free and may issue paid **selector overwrites** (`localPatch` for one-hot cells, `mixPatch` for dense real masks $a \in \mathbb{R}^N$ or $[-1,1]^N$) and/or global real linear **scalar measurements** on $X$, with free offline computation.

1. **Boolean Full-Classification Adaptivity Gap (Theorem 1, §6).** For exact deterministic classification of $G\|X\|_\infty < M$ over *every* $s$-sparse fitting model (grading intermediate subthreshold models as well as violations), any fixed slate—even chosen as an arbitrary function of the full monitor report—must satisfy $q + pr \ge \min(2s-1, N)\, r$ via a peak-splitting Boolean obstruction (`Trial.fixed_lower`). Adaptively, freezing a reference test and adding **one** answer-dependent scalar suffices (`one_more`, `Trial.decides_upper`). On the concrete 58,653-cell ReLU SAE instance ($G = 64$, $M = 4$, $r = 48$ invisible dimensions per cell, 2,873,997 variable weights, 2,932,650 exact code slots), **1 mixed patch + 97 adaptive scalars** classify every promised model (95 fail; 96 is open), whereas every report-dependent fixed slate with 1 mixed patch requires **at least 192 scalars** (`Example.adaptivity_gap`).
2. **Three-Call Adversarial Precision and the Motzkin–Schmidt Strip Bridge (Theorem 2).** For the reference-vs.-violation test with one deterministic seed, zero scalar reads, bounded masks $a \in [-1,1]^N$, and adversarial $\ell_\infty$ answer error $\eta$, let $\delta = \eta/\rho$ ($\rho = M/G$) and define $\gamma_N = \sup_{A \in [-1,1]^{3\times N}} \min_{\|c\|_\infty=1,\, |\mathrm{supp}\,c|\le 3} \|Ac\|_\infty$. Then $2\delta < \gamma_N$ suffices with 3 fixed masks while any successful 3-call adaptive plan requires $\delta < \gamma_N$ (`Robust.critical_precision`). Moreover, for every $N \ge 7$, $\gamma_N$ is bracketed by the planar Motzkin–Schmidt strip width $w(n)$: $w(N)/(2\sqrt{2}) \le \gamma_N \le 2\,w(\lceil N/3\rceil)$ (`Robust.strip_bridge`).
3. **Finite Precision Thresholds and Optimal Sign Designs on 58,653 Cells (Theorem 3).** At $\rho = 1/16$: three bounded real masks succeed for all $0 \le \eta < 1/110{,}081{,}827{,}328$ (`Example.three_mask_success`), every adaptive plan with $\le 3$ calls fails for $\eta \ge 1/117{,}304$ (`Example.three_mask_failure`), **exactly 17** sign masks ($\{\pm 1\}^N$) are necessary and sufficient even against adaptive sign plans for every $0 \le \eta < 1/32$ (`Example.sign_optimal`), and at $\eta = 1/1112$ the real-mask optimum satisfies $4 \le p^* \le 17$ (`Example.finite_bracket`; exact real-mask optimum open).
4. **Finite-Seed Adversarial Rate Frontier & Intervention Traffic (Theorem 4).** With $L = R - b$ retained seeds, $f$ allowed misses ($h = f + 1$), $N \ge 2$, $s \ge 2$, and $\delta = \eta/\rho > 0$: every finite budget fails when $\delta \ge 1/2$, while for $0 < \delta < 1/2$ the minimum worst-case budget satisfies $A/8 \le p^* \le 2s^2[(1+s(1+8s^2))(s+2)+1]\,A$ where $A = 1 + [\log(N)/h + \log\min(N, L/h)]/\log(1/\delta)$ (`Robust.network_frontier`), matching in $(N, L, h, \delta)$ at fixed $s$. Furthermore, every successful plan must drive at least $N(L-f)$ mask entries of magnitude $> \delta$ (`Robust.traffic`), and mask/readout errors $(\alpha, \beta)$ add at most $\beta + s\alpha\varepsilon$ effective error (`Robust.synthesis`).
5. **Exact Coalition Minimax, ReLU One-Sided Cones, and Coherence Decoding (Theorems 5–7).**
   - Uniform superposition decoding over all unit-vector frames with coherence $\mu$ and slab error $\nu$ holds iff $(2k-1)\mu + 2\nu < 1$ (`robust_decoding`).
   - For exact answers with finite seeds, adaptivity gives zero advantage on the reference-vs.-violation test (`normal_form`), and certifiability is characterized by an exact coalition residual-dimension criterion (`coalition`). On the 58,653-cell example at $M = 4 = G\varepsilon$, exact deterministic optima are **58,653** local patches, **3** mixed patches, **144** global scalars, or **2,815,344** raw weight reads (`Example.separation`); at $M = 5 > G\varepsilon$, zero paid queries suffice (`Example.above`).
   - For arbitrary finite ReLU SAE dictionaries without slack, the clean-code cone $K = \{A_+ v = 0, A_0 v \le 0\}$ adds **at most one shared scalar** per coalition to handle all one-sided rays outside $H = \ker A_+ \cap \ker A_0$ via Vandermonde sharing (`Trial.exact_sae`, `Wedge.local_coalition`, `Trial.sharp_sae_seeds`), and zero extra scalars whenever $p \ge 1$ mixed patch is available (`Trial.sharp_sae_mixed`). Zeroing the example's encoder biases while keeping the exact same spanning synthesis matrix and global fitting set (`Example.same_fits`) drops the scalar optimum from **144 to 1** (`Example.switch_price`).

---

## Assumptions, Inputs, and Proof Map

### Inputs and Model Assumptions
- **Public architecture (`Trial`, `Net`):** unit-vector feature frame $A_1, \dots, A_m \in \mathbb{R}^d$ with coherence $\mu$, slab radius $\nu$, conjunction order $k$ ($N = \binom{m}{k}$ cells), sparsity $s$, gain $G = |g|^L$, margin $M > 0$, fidelity radius $\varepsilon$, and a fixed calibrated monitor (`Monitor`, `SAE`).
- **Hidden object:** $X \in (\mathbb{R}^d)^N$ with at most $s$ nonzero columns; clean reference is $X = 0$.
- **Declared interfaces:** exact free monitor report (`Trial.report`), paid `localPatch` / `mixPatch` selector overwrites (exact or $\ell_\infty$-adversarial with radius $\eta$), and/or exact linear scalar functionals (`Row`) or literal weight entries (`entry`). Unrestricted weight access directly certifies $G\|X\|_\infty < M$ (`Trial.clear_iff`).

### Lean 4 Proof Map

| Result | Lean Module(s) | Key Declarations |
|---|---|---|
| Superposition coherence & slab decoding | [Frames.lean](WhiteBox/Frames.lean), [Simplex.lean](WhiteBox/Simplex.lean), [Noise.lean](WhiteBox/Noise.lean), [Grid.lean](WhiteBox/Grid.lean) | `robust_decoding`, `uniform_decoding`, `grid_frame` |
| Routed ReLU network & monitor fibers | [Network.lean](WhiteBox/Network.lean), [Monitor.lean](WhiteBox/Monitor.lean), [Thresholds.lean](WhiteBox/Thresholds.lean), [Certify.lean](WhiteBox/Certify.lean) | `Trial.bad_iff`, `SAE.fiber`, `Trial.above`, `Trial.clear_iff`, `transfer` |
| Exact coalition minimax & mixed/local/entry laws | [Inspectors.lean](WhiteBox/Inspectors.lean), [Phase.lean](WhiteBox/Phase.lean), [Blocks.lean](WhiteBox/Blocks.lean), [Mixed.lean](WhiteBox/Mixed.lean), [Coordinates.lean](WhiteBox/Coordinates.lean) | `normal_form`, `coalition`, `Trial.sharp_local`, `Trial.sharp_mixed`, `entry_law` |
| Arbitrary ReLU cones, Vandermonde sharing, polytopes | [Cones.lean](WhiteBox/Cones.lean), [ConeSeeds.lean](WhiteBox/ConeSeeds.lean), [ConeMixed.lean](WhiteBox/ConeMixed.lean), [Polytope.lean](WhiteBox/Polytope.lean) | `Trial.exact_sae`, `Wedge.local_coalition`, `Trial.sharp_sae_seeds`, `Trial.sharp_sae_mixed`, `Trial.polytope_law` |
| Full classification & 97 vs. 192 adaptivity gap | [Recovery.lean](WhiteBox/Recovery.lean), [Fixed.lean](WhiteBox/Fixed.lean), [Examples.lean](WhiteBox/Examples.lean) | `one_more`, `Trial.decides_upper`, `Trial.fixed_lower`, `Example.full_margin`, `Example.adaptivity_gap` |
| Adversarial rate frontier & steering traffic | [Adversary.lean](WhiteBox/Adversary.lean), [Obstruction.lean](WhiteBox/Obstruction.lean), [Packing.lean](WhiteBox/Packing.lean), [Precision.lean](WhiteBox/Precision.lean), [Hash.lean](WhiteBox/Hash.lean), [Moments.lean](WhiteBox/Moments.lean), [Rate.lean](WhiteBox/Rate.lean), [Frontier.lean](WhiteBox/Frontier.lean), [Steering.lean](WhiteBox/Steering.lean) | `Robust.seed_reduction`, `Robust.projective`, `Robust.hash`, `Robust.block`, `Robust.network_frontier`, `Robust.traffic`, `Robust.synthesis` |
| Three-call strip bridge & 58,653-cell finite bounds | [Triple.lean](WhiteBox/Triple.lean), [Strip.lean](WhiteBox/Strip.lean), [Signs.lean](WhiteBox/Signs.lean) | `Robust.strip_bridge`, `Robust.critical_precision`, `Example.three_mask_success`, `Example.three_mask_failure`, `Example.sign_optimal`, `Example.finite_bracket` |
| Checked 58,653-cell instance & bias switch | [Examples.lean](WhiteBox/Examples.lean) | `Example.shape`, `Example.separation`, `Example.finite_seed`, `Example.same_fits`, `Example.switch_price` |

---

## Reproducing the Lean 4 Verification

### Prerequisites
- **Lean 4.33.0** (`leanprover/lean4:v4.33.0`, pinned in [lean-toolchain](lean-toolchain)) and `lake`.
- Network access on a fresh machine to fetch pinned public **Mathlib `v4.33.0`** (Apache-2.0, commit `db584cd6d46c92f209a44c0f1c829460d327499d`, pinned with all transitive public dependencies in [lake-manifest.json](lake-manifest.json)).

### One-Command Verification
```sh
./run.sh
```

[lakefile.toml](lakefile.toml) enables `moreLeanArgs = ["--trust=0", "-j2"]` on both `Seinari` and `WhiteBox`. `./run.sh` fetches the public Mathlib binary cache if `.lake/packages/mathlib` is absent, builds all modules under `--trust=0`, and runs `lake env lean --trust=0 -j2 Audit.lean`.

### Verified Audit Summary
- **Lean version:** `Lean 4.33.0` (`d8b18978322de05a8f3dba51ef03cf5461676c17`)
- **Modules:** 35 Lean modules under `WhiteBox` (importer `WhiteBox` + 34 nonempty proof modules), plus standalone `Seinari.Audit`
- **Counts:** 942 kernel declarations, 606 kernel theorem constants, 233 explicitly named source proofs (224 `theorem` + 9 private `lemma`)
- **Integrity:** 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `unsafe`/`implemented_by`/`extern`, 0 custom axioms
- **Transitive axioms:** `propext`, `Classical.choice`, `Quot.sound` only (verified across the full module closure and via `#print axioms` on 27 headline declarations)

---

## Scope, Limitations, and Provenance

- **Declared interface:** Dense selector overwrite (`mixPatch`) is an assumed operator on a public routed lookup-table architecture; ordinary in-domain activation resampling does not establish reachability of dense overwrites in trained networks.
- **Unpriced computation & continuous weights:** Offline enumeration and real linear algebra are unpriced, and exact-scalar bounds rely on continuously varying weights (on a finite weight grid, one generic exact scalar separates all candidates via `last_read`). Unrestricted access to the raw matrix $X$ admits a direct certificate $G\|X\|_\infty < M$ (`Trial.clear_iff`).
- **Open endpoints & unformalized analytic remarks:** In the 58,653-cell example, whether 96 adaptive scalars suffice for full margin classification (between 95 failing and 97 succeeding) and the exact real-mask optimum at $\eta = 1/1112$ (between 4 and 17) remain open in Lean. The external Motzkin–Schmidt asymptotic transfer from Bhowmick and Gottwald (2026) and the elementary random-design comparison in §4.3 are explicitly marked as analytic remarks outside the Lean census.
- **Third-party provenance:** No third-party datasets, model weights, or vendored external code are redistributed. Lean depends solely on public Lean 4.33.0 and Mathlib4 `v4.33.0` (Apache-2.0) fetched via public Git URLs in [lake-manifest.json](lake-manifest.json). Repository-level licenses govern all first-party code and manuscripts.
