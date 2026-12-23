# Sparse-Table Testing with Selector Overwrite: Adaptivity and Critical Precision

**Seinari Research**  
**December 2026**

---

## Abstract

A public one-hot router maps superposed conjunctions of $m$ features to $N = \binom{m}{k}$ columns of a hidden $s$-sparse weight matrix $X \in (\mathbb{R}^d)^N$, amplified by a signed ReLU gain circuit of gain $G = |g|^L$. An inspector receives an exact monitor report (such as a fixed ReLU sparse autoencoder or linear probe bank) for free and may issue paid selector overwrites—either one-hot local patches or dense real masks outside the router's natural range—and/or global linear scalar measurements, with unlimited offline computation.

We establish seven machine-checked theorems in Lean 4.33.0 (`--trust=0`, standard axioms only): (1) for exact deterministic *full margin classification* ($G\|X\|_\infty < M$ on every $s$-sparse fitting model), a peak-splitting Boolean obstruction forces any report-dependent fixed slate to satisfy $q + pr \ge \min(2s-1, N)\, r$, whereas freezing a reference test and adding one answer-dependent scalar suffices adaptively—separating 1 mixed patch + 97 adaptive scalars (95 fail; 96 open) from $\ge 192$ fixed scalars on a concrete 58,653-cell ReLU SAE instance; (2) for the reference-vs.-violation test with bounded masks $a \in [-1,1]^N$, adversarial $\ell_\infty$ answer error $\eta$, and zero scalar reads, we bracket the supremal three-call relative tolerance $\delta = \eta/\rho$ ($\rho = M/G$) between $\gamma_N/2$ and $\gamma_N$ and prove a two-way geometric bridge $w(N)/(2\sqrt{2}) \le \gamma_N \le 2w(\lceil N/3\rceil)$ to the planar Motzkin–Schmidt strip width $w(n)$ for $N \ge 7$; (3) on the 58,653-cell instance ($\rho = 1/16$), three real masks succeed for $0 \le \eta < 1/110{,}081{,}827{,}328$, every $\le 3$-call adaptive plan fails for $\eta \ge 1/117{,}304$, exactly 17 sign masks ($\{\pm 1\}^N$) are optimal against adaptive sign plans for $0 \le \eta < 1/32$, and $4 \le p^* \le 17$ at $\eta = 1/1112$; (4) for general finite seeds ($L$ retained seeds, $h = f+1$ misses) and sparsity $s \ge 2$, every finite budget fails at $\delta \ge 1/2$ while for $0 < \delta < 1/2$ the worst-case budget satisfies $p^* = \Theta_s(1 + [\log(N)/h + \log\min(N, L/h)]/\log(1/\delta))$, paired with a mandatory intervention-traffic lower bound of $N(L-f)$ entries exceeding $\delta$; (5) uniform superposition decoding over all unit-vector frames with coherence $\mu$ and slab error $\nu$ holds iff $(2k-1)\mu + 2\nu < 1$; (6) for exact answers on the reference test, adaptivity yields zero gain and certifiability is governed by an exact coalition residual-dimension criterion (yielding exact optima of 58,653 local patches, 3 mixed patches, 144 scalars, or 2,815,344 raw weight reads at $M = 4 = G\varepsilon$, versus 0 queries at $M = 5$); and (7) for arbitrary finite ReLU dictionaries without slack, all one-sided clean-code rays outside the flat fiber cost at most one shared Vandermonde scalar per coalition (and zero extra scalars with $\ge 1$ mixed patch), while zeroing the example's encoder biases collapses the scalar optimum from 144 to 1 with the same synthesis matrix and global fitting set.

---

## 1. Introduction

Suppose a neural network contains a dormant conditional mechanism supported on a small number $s$ of rare feature conjunctions, and an auditor is given an exact report from a fixed activation monitor together with bounded access to internal interventions and linear weight probes. How many observations are required to rule out—or exactly classify—a violation across all $N = \binom{m}{k}$ conjunctions when offline computation is free?

We formalize and solve this question on a concrete routed sparse-table architecture realized by a layered threshold/ReLU network of depth $3 + 2L$ and gain $G = |g|^L$ (2,873,997 variable weights and 2,932,650 exact SAE code slots in the worked 58,653-cell instance). Three distinct auditing decisions arise:
1. **Reference vs. violation (`CanAudit`):** with $R$ equally likely seeds, reject the reference $X = 0$ on at most $b$ seeds and accept each fixed bad model on at most $f$ seeds, leaving intermediate subthreshold models ungraded.
2. **Exact agreement (`Trial.Exact`):** accept a rare, fitting network iff its residual vanishes identically on the entire domain.
3. **Full margin classification (`Trial.Decides`):** accept a rare, fitting network iff $G\|X\|_\infty < M$ everywhere, grading every intermediate subthreshold model as well as violations.

| Result | Main characterization | Lean module(s) |
|---|---|---|
| Theorem 1 | Full-margin Boolean adaptivity gap: $q + pr \ge \min(2s-1, N)\, r$ fixed vs. $+1$ adaptive (97 vs. $\ge 192$ on 58,653 cells) | `Fixed.lean`, `Recovery.lean` |
| Theorem 2 | Three-call adversarial precision $\gamma_N$ and two-way Motzkin–Schmidt strip bridge $w(N)/(2\sqrt{2}) \le \gamma_N \le 2w(\lceil N/3\rceil)$ | `Strip.lean`, `Triple.lean` |
| Theorem 3 | Finite budgets on 58,653 cells: 3-mask success/failure, exact 17 sign masks, $4 \le p^* \le 17$ bracket | `Triple.lean`, `Signs.lean` |
| Theorem 4 | Finite-seed adversarial rate frontier $p^* = \Theta_s(A)$, $\delta \ge 1/2$ barrier, projective bound, traffic $\ge N(L-f)$ | `Frontier.lean`, `Precision.lean`, `Steering.lean` |
| Theorem 5 | Sharp uniform superposition decoding $(2k-1)\mu + 2\nu < 1$ and routed ReLU realization | `Noise.lean`, `Grid.lean`, `Network.lean` |
| Theorem 6 | Exact coalition minimax (zero adaptivity gain on Decision 1) and exact local/mixed/entry budgets | `Inspectors.lean`, `Phase.lean`, `Mixed.lean` |
| Theorem 7 | Arbitrary ReLU cones: one Vandermonde scalar per coalition, polytope law, $144 \to 1$ bias switch | `Cones.lean`, `ConeSeeds.lean`, `ConeMixed.lean` |

**Scope disclosures.** Dense selector overwrite (`mixPatch`) is a *declared operator* writing arbitrary real masks outside the router's one-hot range; ordinary activation resampling on natural inputs does not establish reachability in trained models. Offline computation and arithmetic precision are unpriced, and unrestricted access to $X$ directly certifies $G\|X\|_\infty < M$ (`Trial.clear_iff`).

---

## 2. Architecture, Superposition Decoding, and Observation Model

### 2.1 Superposition Decoding and DeVore Frames

A unit-vector family $A_1, \dots, A_m \in \mathbb{R}^d$ is **$\mu$-coherent** (`Coherent`) if $\|A_i\|_2 = 1$ and $|\langle A_i, A_j\rangle| \le \mu$ ($i \neq j$). For $|t| \le k$, set $c(t) = \sum_{i \in t} A_i$ and $\mathrm{Cell}(t) = \{x \in \mathbb{R}^d : |\langle A_i, x - c(t)\rangle| \le \nu\ \forall i\}$. Throughout the error and output analysis, norms are $\ell_\infty$ norms.

**Theorem 5 (Sharp uniform superposition decoding; `Noise.lean`, `Simplex.lean`).** For every $k > 0$ and $\mu, \nu \ge 0$, every finite $\mu$-coherent unit-vector family admits a decoder recovering every $t$ of size $|t| \le k$ throughout $\mathrm{Cell}(t)$ **iff** $(2k - 1)\mu + 2\nu < 1$ (`robust_decoding`).

*Proof outline.* Absent scores are at most $k\mu + \nu$ and present scores are at least $1 - (k-1)\mu - \nu$, separated by a strict threshold when $(2k-1)\mu + 2\nu < 1$ (`interference`, `recover`, `disjoint_cells`). For necessity, at $\nu = 0$ a signed regular simplex of $2k$ vectors in $\mathbb{R}^{2k-1}$ gives identical sums for two disjoint $k$-sets (`boundary_collision`); for $\nu > 0$, `liftFrame` mixes the simplex Gram matrix with the identity at weight $a = \min(1, (2k-1)\mu)$, placing the same physical midpoint in both cells whenever $1 - a \le 2\nu$ (`noisy_collision`). $\square$

`Grid.lean` constructs normalized polynomial graphs over $\mathbb{F}_Q$ (DeVore, 2007, §3): $m = Q^h$ vectors in $d = Q^2$ dimensions with coherence at most $(h-1)/Q$.

### 2.2 Routed Sparse-Table Network and Worked 58,653-Cell Instance

Given $N = \binom{m}{k}$ $k$-way conjunctions and varying matrix $X \in (\mathbb{R}^d)^N$, `Network.lean` constructs `deployed` of depth $3 + 2L$ and widths $d \to m \to N \to d \to (2d \to d)^{\times L}$, achieving exact gain $G = |g|^L$ (`boost_eval`, `depth_exact`), outputting $0$ on cells of size $< k$ and $g^L X_i$ on $k$-cell $i$. Under `Trial.Regular`, `Trial.bad_iff` equates a violation (`Trial.Bad`) to $|\mathrm{supp}(X)| \le s$, every column satisfying fidelity radius $\varepsilon$, and $M \le G\|X\|_\infty$.

Before paid queries, the inspector receives the exact free monitor report (`Trial.report`). Paid operations are `localPatch` (one-hot selector returning $X_i$), `mixPatch` (mask $a$ returning $\sum_i a_i X_i$), and `Row` (linear functional $f(X)$) or `entry` (literal entry $X_{i,j}$).

**Worked 58,653-cell instance (`Examples.lean`).** Quadratic graphs over $\mathbb{F}_7$ ($Q=7, h=3$) give $m = 343$, $d = 49$, $k = 2$, $\mu = 2/7$, $\nu = 1/28$ (separation $13/14 < 1$), $N = \binom{343}{2} = 58{,}653$, $s = 3$. A 50-unit ReLU SAE whose dictionary spans $\mathbb{R}^{49}$ has one positive-bias row leaving a 48-dimensional invisible flat fiber $H$ at $\varepsilon = 1/16$. With $L = 3, g = 4$, we obtain $G = 64$, $M = 4 = G\varepsilon$, $\rho = 1/16$, 2,873,997 variable weights, and 2,932,650 exact SAE code slots.

---

## 3. Boolean Full-Classification Adaptivity Gap

**Theorem 1 (Boolean full-classification adaptivity gap; `Fixed.lean`, `Recovery.lean`).** Assume `Trial.Regular`, flat clean-code fiber $H$ ($r = \dim H$) on the $\varepsilon$-box, and $0 < M \le G\varepsilon$.
1. *Fixed-slate Boolean obstruction* (`Trial.fixed_lower`): every report-dependent fixed slate with $p$ mixed patches and $q$ linear scalars correctly classifying $G\|X\|_\infty < M$ on all $s$-sparse fitting models must satisfy $q + pr \ge \min(2s - 1, N)\, r$.
2. *Adaptive one-extra-scalar upper bound* (`one_more`, `Trial.decides_upper`): whenever equal-code differences of fitting vectors lie in $H$ (`probe_secants`, `Example.secants`), any exact reference-test design of budget $(p, q)$ upgrades to an adaptive full-margin classifier of budget $(p, q + 1)$, using only one answer-dependent scalar.
3. *Concrete 97 vs. 192 separation* (`Example.full_margin`, `Example.adaptivity_gap`): on the 58,653-cell instance ($s = 3, r = 48, G = 64, M = 4$), 1 mixed patch + 97 adaptive scalars classify every promised model (95 fail; 96 is open), whereas every report-dependent fixed slate with 1 mixed patch requires $q \ge 192$ scalars.

*Proof.* For (1), if $q + pr < Tr$ ($T = \min(2s-1, N)$), restrict to the clean report and take a nonzero kernel matrix $Z$ supported on $T$ invisible cells normalized to $\|Z\|_\infty = \rho = M/G$ with peak cell $i$. Partition the other $\le 2s - 2$ cells into $U, V$ of size $\le s - 1$; set $X_i = Z_i$, $X_j = Z_j/2$ on $U$, $0$ elsewhere, and $Y = X - Z/2$. Both $X$ and $Y$ are $s$-sparse, fit, give the clean report, and agree on all paid queries, yet $G\|X\|_\infty = M$ while $G\|Y\|_\infty \le M/2 < M$. For (2), freezing a reference-test slate makes every transcript consistent with at most one fitting model per support, leaving a finite candidate list separated by one generic answer-dependent functional (`last_read`). $\square$

---

## 4. Three-Call Adversarial Precision and the Strip Bridge

Consider Decision 1 with zero scalar reads, bounded masks $a \in [-1,1]^N$, and adversarial $\ell_\infty$ error $\eta$ on each vector answer ($\delta = \eta/\rho$, $\rho = M/G$). For one deterministic seed ($R=1, b=f=0$), $s = 3$, and $N \ge 3$, define

$$\gamma_N = \sup_{A \in [-1,1]^{3 \times N}}\; \min_{\|c\|_\infty = 1,\; |\mathrm{supp}(c)| \le 3} \|Ac\|_\infty,$$

and let $w(n)$ be the supremum over $n$ points in $[0,1]^2$ of the least Euclidean width of a closed strip containing three distinct points.

**Theorem 2 (Three-call critical precision and strip bridge; `Strip.lean`, `Triple.lean`).** Assume `Trial.Regular`, $s = 3$, $\dim H \ge 1$, and $0 < \rho \le \varepsilon$.
1. *Testing bridge* (`Robust.critical_precision`): for $N \ge 3$ and $\eta \ge 0$, $2\delta < \gamma_N$ implies 3 fixed masks in $[-1,1]^N$ succeed; conversely, any successful adaptive 3-call plan requires $\delta < \gamma_N$.
2. *Geometric bridge* (`Robust.strip_bridge`): for every $N \ge 7$, $w(N)/(2\sqrt{2}) \le \gamma_N \le 2\,w(\lceil N/3\rceil)$.

*Proof outline.* Compactness on $[-1,1]^2$ attains the minimum (`Tests.lt_gamma`). At $2\delta < \gamma_N$, evaluating at a global peak output coordinate gives exact response $> 2\eta$ (`Tests.detect`). Conversely, freezing the all-zero reply path and realizing every $3$-sparse ray via `network_ray` forces $\delta < \gamma_N$ (`frozen_tests`). For the lift (`lift_width`), forming columns $(1, X_i, Y_i)$ and projecting normal to the two nonpeak points gives strip width $\le 2\sqrt{2}\, t$. For the projection (`project_gain`), keeping $\lceil N/3\rceil$ columns sharing a maximal row, canceling the major row and weighted strip tangent via `cancel_two`, and using the three-term zero-sum mass bound $\le 1$ (`spread`) gives $\|Ac\|_\infty \le 2d$. $\square$

*Asymptotic remark (external geometry):* Plugging the Bhowmick–Gottwald (2026) estimates for $w(n)$ into Theorem 2 yields $10^{-13} N^{-194/103}/(2\sqrt{2}) \le \gamma_N \le (9/2 + o(1))/N$.

### 4.1 Finite Budgets on 58,653 Cells

**Theorem 3 (Finite budgets on 58,653 cells; `Triple.lean`, `Signs.lean`).** At $\rho = 1/16$ with one deterministic seed, zero scalar reads, and bounded adversarial vector answers:
1. Three fixed real masks succeed for every $0 \le \eta < 1/110{,}081{,}827{,}328$ (`Example.three_mask_success`, via equally spaced nodes $(1, x_i, x_i^2)$ in $[-1,1]$).
2. Every adaptive plan with $p \le 3$ calls fails for every $\eta \ge 1/117{,}304$ (`Example.three_mask_failure`, via ordering the first two rows and binning their ratio into $B = 14{,}663$ bins since $58{,}653 > 4B$, improving the pair-only threshold $1/1112$ by $105.49\times$).
3. Restricting masks to $\{\pm 1\}^N$, **exactly 17** sign masks are necessary and sufficient even against adaptive sign plans for every $0 \le \eta < 1/32$ (`Example.sign_optimal`: prefix 16-bit labels with $+1$ for sufficiency; $2N = 117{,}306 \le 2^p$ for necessity).
4. At $\eta = 1/1112$, real cube masks satisfy $4 \le p^* \le 17$ (`Example.finite_bracket`; exact real-mask optimum open).

---

## 5. Finite-Seed Adversarial Rate Frontier and Steering Traffic

By `Robust.seed_reduction`, $R$ seeds with $b$ allowed reference alarms and $f$ allowed misses are equivalent to $L = R - b$ retained reference-safe seeds with $f$ misses. Put $h = f + 1$ and $\delta = \eta/\rho > 0$.

**Theorem 4 (Adversarial rate frontier and traffic; `Frontier.lean`, `Precision.lean`, `Steering.lean`).** Assume `Trial.Regular`, $N \ge 2$, $s \ge 2$, $L \ge h$, $\dim H \ge 1$, and $0 < \rho \le \varepsilon$.
1. *Barrier and rate* (`Robust.network_frontier`): if $\delta \ge 1/2$, every finite budget fails (via midpoint transcripts on singletons). If $0 < \delta < 1/2$, the minimum worst-case budget satisfies $A/8 \le p^* \le 2s^2[(1 + s(1 + 8s^2))(s + 2) + 1]\, A$, where $A = 1 + [\log(N)/h + \log\min(N, L/h)]/\log(1/\delta)$ (natural logs).
2. *Projective pair bound* (`Robust.projective`): at $L = 1, f = 0$, $N \le p\lceil 2/\delta\rceil^{p-1}$ ($57{,}963 < 58{,}653$ at $p = 3, \eta = 1/1112$).
3. *Steering traffic and synthesis error* (`Robust.traffic`, `Robust.synthesis`): every successful plan drives at least $N(L - f)$ mask coefficients $> \delta$ across the $L$ frozen all-zero paths (forcing $LpK \ge N(L-f)$ if each call drives $\le K$ entries); mask error $\alpha$ and readout error $\beta$ yield effective error at most $\beta + s\alpha\varepsilon$.

*Proof outline.* Binning frozen all-zero masks into $Q = \lceil 2/\delta\rceil^p$ colors per seed yields Singleton ($N \le Q^h$) and Plotkin ($LN \le Q[L + f(N-1)]$) bounds (`Packing.lean`). For the upper bound, finite counting (`Robust.hash`) produces coalition-injective hash tables (`q = 2s^2` bucket indicators in the coarse regime, Vandermonde power moments $z_i^m$ on $q > 2s^2$ with $2\delta(2q)^s < 1$ in the fine regime, `Robust.block`), giving a uniform $\Theta(s^6)$ multiplier across both regimes. An elementary random-design comparison outside Lean (uniform cube rows via a $\delta/s$-face net for $\delta \le 1/16$, sign rows for $1/16 < \delta < 1/2$) gives the same fixed-$s$ order $O_s(A)$. $\square$

---

## 6. Exact Coalition Minimax and One-Sided ReLU Cones

**Theorem 6 (Exact coalition minimax; `Inspectors.lean`, `Phase.lean`, `Mixed.lean`).** Under exact answers ($\eta = 0$), freezing clean reply paths proves adaptivity yields zero advantage on Decision 1 (`normal_form`). Under `Hidden`, an inspector of budget $(p, q, b, f)$ exists iff there exist accepting seeds $L_0$ ($|L_0| + b \ge R$) and patch sets $|S_i| \le p$ such that $\dim V(J, t) \le (f+1)q$ for every $(f+1)$-coalition $J \subseteq L_0$ and every support $t$ (`coalition`, proved via simultaneous hyperplane avoidance `simultaneous` and Cauchy matrices `mixed_design`). On a `Trial.Regular` network with flat fiber $H$ ($r = \dim H$):
- If $G\varepsilon < M$, zero paid queries suffice for Decision 1 (`Trial.above`; e.g., $M = 5$ on the 58,653-cell example).
- If $M \le G\varepsilon$ (and for Decision 2 whenever $g^L \neq 0$), exact deterministic budgets are:

| Paid interface (deterministic, $M \le G\varepsilon$) | Exact condition | 58,653-cell optimum | Lean declaration |
|---|---|---|---|
| $p$ local patches + $q$ global scalars | $q \ge r \min(s, \max(0, N - p))$ | 58,653 patches ($q=0$) | `Trial.sharp_local` |
| $p$ mixed patches + $q$ global scalars | $q + pr \ge \min(s, N)\, r$ | 3 patches / 144 scalars | `Trial.sharp_mixed` |
| $p$ literal weight entries ($s > 0$) | $p \ge Nr$ | 2,815,344 entries | `Trial.exact_entries` |

With $R = 16$ seeds, $b = 0, f = 1$, and $p = 1$ mixed patch per seed, the exact scalar threshold is $q = 24$ (`Example.finite_seed`).

**Theorem 7 (Arbitrary ReLU cones and bias switch; `Cones.lean`, `ConeSeeds.lean`, `ConeMixed.lean`, `Polytope.lean`).** For any finite ReLU SAE without slack, let $K = \{A_+ v = 0, A_0 v \le 0\}$ and $H = \ker A_+ \cap \ker A_0$.
1. With local patches and finite seeds, for Decision 2 (and Decision 1 under `StrictSlack`), the exact coalition scalar cost is $n \dim H + \mathbf{1}\{n > 0 \wedge K \neq H\}$ ($n = \min(s, N - |\bigcup_{i \in J} S_i|)$): summing all zero-bias preactivations yields one shared scalar recovered across any $(f+1)$-coalition by Vandermonde sharing (`Wedge.shared_score`).
2. With $p \ge 1$ mixed patch, a positive Cauchy mask forces every column into $H$ (`Wedge.flat_of_mix`), eliminating the extra scalar (`Trial.sharp_sae_mixed`).
3. Without `StrictSlack`, `Trial.polytope_law` gives an exact finite family of linear feasibility tests per fixed design.
4. Zeroing the encoder biases of the 58,653-cell SAE while keeping the exact same spanning synthesis dictionary and shifting the zero-code decoder offset from $-e_0$ to $0$ preserves the global fitting set (`Example.same_fits`) yet drops the zero-patch scalar optimum from **144 to 1** (`Example.switch_price`).

---

## 7. Limitations, Related Work, and Formal Verification

### Limitations
- Dense selector overwrite (`mixPatch`) is a declared operator; empirical reachability on trained networks requires separate verification.
- Offline computation and precision are unpriced; finite weight grids collapse exact scalar costs to 1 (`last_read`), and raw weight access directly certifies $G\|X\|_\infty < M$ (`Trial.clear_iff`).
- On the 58,653-cell instance, adaptive $q = 96$ for full margin classification and the exact real-mask optimum in $[4, 17]$ at $\eta = 1/1112$ remain open in Lean.
- No empirical claims are made about prevalence of hidden behavior or deceptive intent.

### Related Work and Lean 4.33.0 Verification
Full verified public URLs and detailed comparisons appear in [LITERATURE.md](LITERATURE.md), covering Kadu et al. (2026), He et al. (2026), Hadad et al. (2026), Ladner & Althoff (2026), Adolfi et al. (2025), Wurm (2026), Casper et al. (2024), Goldwasser et al. (2022), Choudhary et al. (2026), Srivastava (2026), Bshouty (2014), Aldridge et al. (2019), Li & Wang (2021), Bhowmick & Gottwald (2026), DeVore (2007), Cai et al. (2010), Koetter & Médard (2003), and our companion paper (`../circuit-verifiability/`).

Running `./run.sh` builds all 35 `WhiteBox` modules (34 nonempty proof modules + root importer) and `Seinari.Audit` in Lean 4.33.0 with `moreLeanArgs = ["--trust=0", "-j2"]` against pinned public Mathlib `v4.33.0` (`db584cd6d46c92f209a44c0f1c829460d327499d`), and verifies **942 kernel declarations**, **606 kernel theorem constants** (**233 explicitly named source proofs**), **0 proof holes**, **0 `native_decide`**, **0 FFI/unsafe escapes**, **0 custom axioms**, and transitive axioms restricted exclusively to `propext`, `Classical.choice`, and `Quot.sound` (confirmed over the entire module closure and via `#print axioms` on 27 headline theorems).
