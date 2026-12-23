# Bounded Linear-Observation Certification of Switched Readouts

**Seinari Research — December 2026**

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Related Work](LITERATURE.md) · [Lean Root](CircuitAudit.lean) · [Audit Driver](Audit.lean)

---

## Problem and Headline Results

How many observations of a hidden weight file $(r, w_1, w_2) \in \mathbb{R} \times \mathbb{R}^L \times \mathbb{R}^R$ suffice to certify that a switched two-bank safety score $F_x(r, w) = 0$ at every legal input $x \in X$? An unknown **global, input-independent** bias $r$ selects between two public linear-readout specifications ($d^+_x(w) \le m^+_x$ when $r > 0$, $d^-_x(w) \le m^-_x$ when $r < 0$; every file is safe at $r = 0$). The inspector pays for up to $p$ exact forward traces $(r, a_x(w), b_x(w))$ at legal inputs $x \in X$ and up to $q$ adaptive scalar linear functionals $f(r, w)$, with free offline computation and arbitrary branching.

1. **Exact First-Disclosure Dichotomy (Theorem 1).** Exact certification over unbounded real files with budget $(p,q)$ is possible **iff** either (i) both branch gap ranks vanish ($R_+ = R_- = 0$), (ii) $q \ge 1$ and the finite nuisance-flat cut test $\mathrm{Cut}_s(\emptyset, p, q-1)$ holds for both polarities $s \in \{+,-\}$, or (iii) $p \ge 1$ and there exists a **single shared input** $x_0 \in X$ such that $\mathrm{Cut}_s(\{x_0\}, p-1, q)$ holds for both polarities. Whenever all three fail, every adaptive decision tree admits a safe file and a defective file producing identical answers at every query, with the offending input uninspected on both paths.
2. **Paired-Observation Capacity & Slack-Bounded Synthesis (Lemmas 2–3, Proposition 1).** On any nuisance flat $F \supseteq H$, the maximum sum of contracted bank ranks attainable by $\le p$ traces is $\min\bigl(2p,\, a^H(F)+b^H(F),\, p + \min_{U \subseteq F}[a^H(U)+b^H(F\setminus U)]\bigr)$. Searching only nuisance closures of seeds of size at most $d = \min(p,\, N(X)-N(H),\, 2p+q-\mathrm{risk}(L(H)))$ yields polynomial-time synthesis on explicit rational tables at fixed paired-capacity slack, even when the full flat lattice has exponential size.
3. **Minimax Simultaneous Unseen Coordinates (Theorem 2).** On a single branch with budget $(p,q)$, every adaptive tree and every base file $w$ admit $\max(0, \rho(p)-q)$ uninspected inputs on which any joint real assignment of signed gaps is realized with the exact same transcript; a fixed slate with Gaussian elimination attains this bound uniformly.
4. **Sharp Polynomial-Size ReLU Key Family & Adaptivity Boundaries (Theorem 3, Propositions 2–3).** For two $n$-key ReLU banks with overlap $J \subseteq \{1,\dots,n\}$ ($2n^2+6n+7$ scalar slots over $2^{n+1}$ Boolean inputs), adaptive mixed certification holds iff $p+q \ge n+1$ or ($p>0$, $J \neq \emptyset$, $p+q \ge n$), whereas fixed-slate trace certification and adaptive score-only oracles both cost $2n-|J|$ (e.g., at $n=64$ with $|J|=1$: 64 adaptive traces vs. 127 fixed traces or score queries). For general unbounded exact-trace trees with $q=0$, any $p$-trace adaptive certifier converts to a fixed slate of at most $2p-1$ traces, sharply; support dominance collapses adaptive and fixed trace budgets, and perturbing the positive head from $(1,0)$ to $(1,\varepsilon)$ collapses the unbounded trace gap for every $\varepsilon > 0$.
5. **Bounded Files & Finite-Message Key Monitor (Theorem 4).** Restricting files to the box $|r| \le 1$, $\|w_1\|_\infty, \|w_2\|_\infty \le 2$ with a unit violation gap ($F = 0$ vs. $\max_x F_x \ge 1$) preserves the exact threshold of Theorem 3: a finite-message monitor exporting a ternary sign, 1-bit coordinate comparators, and 12-symbol trace packets attains the lower bound proved against arbitrary exact adaptive real linear probes. On disjoint keys, perturbing the positive head to $(1,\varepsilon)$ for $0 \le \varepsilon \le 1/2$ preserves every bounded score.
6. **Dense ReLU Family: Proper Flat Forced at the Bounded Finite-Message Optimum (Theorem 5, Proposition 4).** On a dense ReLU family over $\{0,1\} \times \{0,1\}^k \times \{0,1\}^k$ with doubled gap gains and the same box and unit-gap promise, exact feasibility for $p > 0$ is $2p+q \ge 2k+1$. A finite-message protocol using ternary sign plus grid indices of at most $10 + 2\lceil\log_2(k+2)\rceil$ bits per reading attains this threshold, while at equality ($2p+q = 2k+1$) **every** trace on the clean $(1,0)$ path of **any** robust exact adaptive tree must lie on the proper nuisance flat $b=0$ (and in the unbounded model at $(k,1)$, every trace on every safe transcript with a live router lies on $b=0$).

---

## Assumptions, Inputs, and Proof Map

### Inputs and Model Assumptions
- **Public architecture (`CircuitClass`):** finite legal input set $X$, finite weight dimensions $L, R$, public linear readout maps $A_x : \mathbb{R}^L \to \mathbb{R}$ and $B_x : \mathbb{R}^R \to \mathbb{R}$, and query budgets $(p,q) \in \mathbb{N}^2$.
- **Public safety test (`Gated.DefectFamily`):** polarity-indexed linear gap combinations $d^s_x(w) = u^s_x A_x w_1 + v^s_x B_x w_2$ and margins $m^s_x \ge 1$ ($m^s_x \ge 0$ in Theorem 2).
- **Hidden file (`Gated.File`):** $(r, (w_1, w_2)) \in \mathbb{R} \times (\mathbb{R}^L \times \mathbb{R}^R)$ (unbounded in Theorems 1–3; bounded to $|r|\le 1$, $|w_i|\le 2$ in Theorems 4–5).
- **Oracle model:** deterministic adaptive decision trees (`Gated.Plan`) with free computation, exact real linear probes in lower bounds, and explicit finite-alphabet factorizations (`Keys.Small`, `Dense.Small`) in bounded upper bounds.

### Lean 4 Proof Map

| Result | Lean Module | Key Declarations |
|---|---|---|
| Subspace loss, rank accounting, row matroids | [Linear.lean](CircuitAudit/Linear.lean), [Model.lean](CircuitAudit/Model.lean) | `loss_chain`, `trace_rank`, `DefectFamily.accounting` |
| Edmonds' matroid intersection & paired sampling (Lemma 2) | [Cut.lean](CircuitAudit/Cut.lean) | `Rank.intersection`, `Rank.paired_sampling` |
| Nuisance flats & cut equivalence (Lemma 3) | [Geometry.lean](CircuitAudit/Geometry.lean) | `DefectFamily.close`, `DefectFamily.cuts_iff`, `DefectFamily.residual` |
| Slack-bounded synthesis (§3.1) | [Flats.lean](CircuitAudit/Flats.lean) | `DefectFamily.closure_flat`, `DefectFamily.generators`, `DefectFamily.slack_synthesis` |
| Transcript fibers, elimination decoder, Theorem 2 | [Transcript.lean](CircuitAudit/Transcript.lean), [Decoder.lean](CircuitAudit/Decoder.lean), [Dichotomy.lean](CircuitAudit/Dichotomy.lean) | `Plan.same_iff`, `Plan.budget`, `Slate.optimal`, `Slate.decode_spec`, `minimax_unseen`, `unseen_defects` |
| Switched score, construction, tilted-prefix converse (Theorem 1) | [Gate.lean](CircuitAudit/Gate.lean), [Construct.lean](CircuitAudit/Construct.lean), [Prefix.lean](CircuitAudit/Prefix.lean), [Converse.lean](CircuitAudit/Converse.lean) | `Gated.DefectFamily.safe_iff`, `Gated.construct`, `Gated.tilt`, `Gated.first_disclosure`, `Gated.indistinguishable`, `Gated.whiteBox_dichotomy` |
| Physical ReLU network & key family (Theorem 3) | [Network.lean](CircuitAudit/Network.lean), [Keys.lean](CircuitAudit/Keys.lean), [Adaptivity.lean](CircuitAudit/Adaptivity.lean) | `Network.Net.forward_eq`, `Network.Net.network_dichotomy`, `Keys.polynomial`, `Keys.adaptive`, `Keys.fixed` |
| Support dominance, $\varepsilon$-collapse, reverse pullback (Prop. 2, §9) | [Dominance.lean](CircuitAudit/Dominance.lean) | `Network.Net.support_dominance`, `Network.Net.trace_collapse`, `Network.Net.reverse_disclosure`, `Keys.epsilon_collapse` |
| $2p-1$ conversion & score-only oracle (Prop. 3, Thm. 3) | [Comparison.lean](CircuitAudit/Comparison.lean) | `Gated.two_paths`, `Keys.score_oracle`, `Keys.singleton_tight` |
| Unbounded dense ReLU family & forced flat (Prop. 4) | [Dense.lean](CircuitAudit/Dense.lean) | `Dense.rank`, `Dense.forced_flat`, `Dense.live_flat`, `Dense.strict_flat`, `Dense.mixed` |
| Bounded key box & finite-message monitor (Theorem 4) | [Bounded.lean](CircuitAudit/Bounded.lean), [Words.lean](CircuitAudit/Words.lean) | `Keys.erase_first`, `Keys.box_lower`, `Keys.word_upper`, `Keys.bounded_words`, `Keys.bounded_cross` |
| Bounded dense box, quantization & forced flat (Theorem 5) | [DenseBox.lean](CircuitAudit/DenseBox.lean), [Quantized.lean](CircuitAudit/Quantized.lean), [DenseWords.lean](CircuitAudit/DenseWords.lean) | `Dense.empty_flat`, `Dense.box_lower`, `Dense.box_flat`, `Dense.word_bits`, `Dense.accurate`, `Dense.bounded_words` |

---

## Reproducing the Lean 4 Verification

### Prerequisites
- **Lean 4.33.0** (`leanprover/lean4:v4.33.0`, pinned in [lean-toolchain](lean-toolchain)) and `lake`.
- Network access on a fresh machine to fetch pinned public **Mathlib `v4.33.0`** (Apache-2.0, commit `db584cd6d46c92f209a44c0f1c829460d327499d`, pinned with all transitive public dependencies in [lake-manifest.json](lake-manifest.json)).

### One-Command Verification
```sh
./run.sh
```

[lakefile.toml](lakefile.toml) enables `moreLeanArgs = ["--trust=0", "-j2"]` on both `Seinari` and `CircuitAudit`. `./run.sh` fetches the public Mathlib binary cache if `.lake/packages/mathlib` is absent, builds all modules under `--trust=0`, and runs `lake env lean --trust=0 -j2 Audit.lean`.

### Verified Audit Summary
- **Lean version:** `Lean 4.33.0` (`d8b18978322de05a8f3dba51ef03cf5461676c17`)
- **Modules:** 24 Lean modules under `CircuitAudit` (root `CircuitAudit` + 23 proof modules), plus standalone `Seinari.Audit`
- **Counts:** 1,036 kernel declarations, 615 kernel theorem constants, 213 named source theorems
- **Integrity:** 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `unsafe`/`implemented_by`/`extern`, 0 custom axioms
- **Transitive axioms:** `propext`, `Classical.choice`, `Quot.sound` only (verified across the full module closure and via `#print axioms` on 25 headline declarations)

---

## Scope, Limitations, and Provenance

- **Restricted model:** The theorems govern deterministic worst-case certification of two unknown linear readouts gated by one global input-independent scalar switch, with public feature maps, public wire semantics, and a supplied margin test over a finite legal input set. They do not certify arbitrary learned deep routing, noisy or randomized comparators, or training-time intent.
- **Unformalized prose items:** The polynomial-time complexity corollary in §3.1 invokes the classical rational matroid-intersection algorithm of Chakrabarty et al. (2019) on top of the Lean-verified finite reduction `DefectFamily.slack_synthesis`; the signed-row bounded counterexample showing $4 > 2\cdot 2 - 1$ outside nonnegative ReLUs in §8 is an elementary prose proof.
- **Third-party provenance:** No third-party datasets, model weights, or vendored external source files are redistributed. The Lean formalization depends solely on Lean 4 and Mathlib4 `v4.33.0` (Apache-2.0) fetched via public Git URLs in [lake-manifest.json](lake-manifest.json). Repository-level licenses govern all first-party code and manuscripts.
