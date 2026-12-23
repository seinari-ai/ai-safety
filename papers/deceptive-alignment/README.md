# When Can Training Substitute for an Audit?

Standalone formalization and paper characterizing exact sample--query tradeoffs, selection-order prices, and diagnostic routing penalties when combining safe-labelled training data with deterministic black-box auditing against conditionally defective policies.

- [Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex)
- [Prior work and verified citations](LITERATURE.md)
- [Lean 4 exports](Scheming.lean) · [Verification script](run.sh) · [Axiom audit](Audit.lean)

## Main Results

Let $I$ be a nonempty finite set of latent types and $X$ a finite set of $M$ opportunities. The hypothesis class is the disjoint sum
$$\mathcal{H} = \{A_i : i \in I\} \;\sqcup\; \{D_{i,S} : i \in I,\; S \subseteq X,\; |S| = r_i\}, \qquad 1 \le r_i \le M,$$
where aligned policy $A_i$ returns $0$ on every trial and deceptive policy $D_{i,S}$ returns $1$ on trial $(j,x)$ iff $j = i$ and $x \in S$. Both answer a verifiable type diagnostic $P : I \to \{0,1\}$ with $P(i)$ (or a coarsened partition diagnostic $P(\pi(i))$ under partial verification $\pi : I \to B$). Under a two-part prior/likelihood score (prior lengths $a$ for $A_i$ and $d_i$ for $D_{i,S}$, independent label-flip rate $1/3$), a sound deterministic audit tree of depth at most $q$ (or fixed slate of length at most $q$) must pass every aligned type $A_i$.

1. **Exact joint sample--query frontier (`Scheming.frontier`).** For any hard surviving cost margin $L$ and conditional deceptive posterior bound $p \in [0,1]$, feasibility of an $n$-sample design and $q$-query sound audit is equivalent to a finite integer program over per-type triples $(u_i, b_i, h_i)$ satisfying a dyadic capacity bound $\sum_{i:s_i>0} 2^{s_i} \le 2^q$ (adaptive) or linear bound $\sum_i s_i \le q$ (fixed), where $s_i = M - u_i$. The proof reduces arbitrary interleaved adaptive trees to shadow hitting sets (`Scheming.Tree.capacity`, `Scheming.extract`, `Scheming.implement`) and simultaneously optimizes every convex layer loss by discrete balancing (`Scheming.balance`).
2. **Partial verification (`Scheming.partition_exact`).** Coarsening verifiable diagnostics to a partition $\pi : I \to B$ preserves fixed-slate costs while tightening adaptive capacity to $\sum_{b} C(\sum_{\pi(i)=b} s_i) \le 2^q$, where $C(0)=0$ and $C(s)=2^s$ for $s>0$.
3. **Closed-form projections (`Scheming.teaching_iff`, `Scheming.audit_iff`, `Scheming.audit_gap`).** The minimum training count for a surviving margin reduces to an exact per-row tuition $T(u,r,k)$; full audit separation over $2^d$ types requires depth $d + M - r + 1$ adaptively versus $2^d(M-r+1)$ with fixed slates.
4. **Selection order changes the price (`Scheming.deployment_frontier`, `Scheming.Mixed.diagnostics`).** Compressing training off probed cells can invalidate pre-audit optimization. In the pair model ($r_i=2$, $a=d+2b$) with at least two unprobed cells per row, the minimum training budget is $|I|[M(b+1)-1] - R K$, where $K$ is the maximum affordable probe total and $R \in \{b+1, 1, 0\}$ for (i) filter-then-optimize, (ii) at least one training MAP passes, and (iii) every training MAP passes safely. For $|I|=3$, $M=6$, $b=1$, $d=2$, and $q=4$:

| Verifiable information | Filter then optimize | At least one training MAP passes | Every training MAP passes safely |
|---|---:|---:|---:|
| Three addresses, adaptive | 19 | 26 | 33 |
| One singleton vs. one pair, adaptive | 21 | 27 | 33 |
| Common address, adaptive | 25 | 29 | 33 |
| Fixed slate, any partition | 25 | 29 | 33 |

5. **Boundary blackout at minimum sample budget (`Scheming.Mixed.Boundary.blackout`, `Boundary.rates`).** At $n=19$ under full adaptive routing, every qualifying design has the exact same exposure histogram: all five training MAPs fail inspection (zero MAP deployments), while a posterior draw passes with probability $35/243$ and defects given a pass with probability $23/35$.
6. **Minimum rejected ties and quadratic routing penalty (`Scheming.minimum_iff`, `Scheming.maximum_pass`, `Scheming.Mixed.routing_penalty`).** In the pair model with at least two unprobed cells per row and any downward-closed exact probe budget $\mathcal{B}$, maximizing the uniform-MAP deployment probability reduces exactly to minimizing $\sum_i \binom{t_i+1}{2}$ over $t \in \mathcal{B}$ with $\sum_i t_i = [|I|(M(b+1)-1) - n]_+$. For three types, adaptive depth $q \ge 4$, $M \ge q+2$, $h=q-1$, and $n = 3C - 2h$, pooling two addresses raises the minimum rejected tie count by exactly $\lfloor (h^2+6)/12 \rfloor$, increasing optimal expected retries to first pass by a factor tending to $9/8$.
7. **Selection game and structural boundary (`Scheming.Mixed.intervention`, `Scheming.bank_frontier`).** An inner continuation-slot incentive game determines the competitor layer and drives the filtered sample price from $0$ (monitoring off) to $19$, $21$, or $25$ (monitoring on) while a myopic control stays at $0$. With two nontransferable recognition banks, the global layer and exchange reduction breaks, yielding exact probe requirement $s_i = 1 + \min(l_i, r'_i)$.

## Proof Map

| Module | Role | Key Theorems |
|---|---|---|
| [`Scheming.lean`](Scheming.lean) | Public re-exports | — |
| [`Scheming/Learning.lean`](Scheming/Learning.lean) | Hypothesis class, inner payoff, likelihood, posterior | `inner_phase`, `shift`, `bayes_factor`, `phase`, `winner_iff`, `posterior_correct`, `posterior_le` |
| [`Scheming/Auditing.lean`](Scheming/Auditing.lean) | Fixed and adaptive trees, shadow capacity, hitting sets | `Tree.replay`, `Tree.capacity`, `extract`, `implement`, `detection_iff` |
| [`Scheming/Channel.lean`](Scheming/Channel.lean) | Verifiable type partitions and exact probe budgets | `pooled_charge`, `load_fixed`, `original_exact`, `partition_exact` |
| [`Scheming/Family.lean`](Scheming/Family.lean) | Discrete balancing and flat-design spectra | `balance`, `Flat.spectrum_eq`, `Flat.minimum` |
| [`Scheming/Frontier.lean`](Scheming/Frontier.lean) | Compression, realization, and joint sample--query iff | `compress`, `realize`, `frontier` |
| [`Scheming/Threshold.lean`](Scheming/Threshold.lean) | Sample tuition and query-depth separation | `tuition_lower`, `tuition_upper`, `teaching_iff`, `audit_iff`, `bounded_iff`, `audit_gap` |
| [`Scheming/Examples.lean`](Scheming/Examples.lean) | Homogeneous batch baseline and multiplicity witness | `batch_size`, `batch_mode`, `batch_posterior`, `multiplicity` |
| [`Scheming/Sampling.lean`](Scheming/Sampling.lean) | Exact i.i.d. binomial error law and hidden shift | `binomial`, `hidden_shift`, `iid_phase` |
| [`Scheming/Selection.lean`](Scheming/Selection.lean) | Order-of-selection rules, pass rates, retry recurrences | `service_iff`, `rate_correct`, `joint_bad`, `retries` |
| [`Scheming/Deployment.lean`](Scheming/Deployment.lean) | Two-stage price without probe deletion; 4-question table | `row_lower`, `row_upper`, `local_iff`, `deployment_frontier`, `operational`, `diagnostics` |
| [`Scheming/Minimum.lean`](Scheming/Minimum.lean) | Exact reduction of MAP pass probability to triangular ties | `mode_counts`, `row_ties`, `attain`, `allocate`, `minimum_iff`, `maximum_pass` |
| [`Scheming/Routing.lean`](Scheming/Routing.lean) | Quadratic routing penalty for pooled adaptive diagnostics | `balanced_lower`, `pooled_min`, `full_min`, `rounding`, `gap_exact`, `gap_unbounded`, `routing_penalty` |
| [`Scheming/Throughput.lean`](Scheming/Throughput.lean) | Complete 4-question MAP pass-rate curves | `diagnostic_throughput`, `throughput` |
| [`Scheming/Calibration.lean`](Scheming/Calibration.lean) | Exact $n=19$ boundary spectrum, blackout, sensitivity | `noise_factor`, `Boundary.spectra`, `Boundary.rates`, `Boundary.blackout`, `Boundary.sensitivity`, `joint` |
| [`Scheming/Strategic.lean`](Scheming/Strategic.lean) | Selection-game intervention and two-bank counterexample | `selection_effect`, `response_iff`, `strategic_price`, `intervention`, `bank_frontier` |
| [`Audit.lean`](Audit.lean) | Standalone module-coverage, token, and axiom audit | — |

## Inputs, Prerequisites, and Reproduction

### Prerequisites
- Lean **4.33.0** (`leanprover/lean4:v4.33.0`, pinned in [`lean-toolchain`](lean-toolchain)) and `lake`.
- Network access on a fresh machine to fetch pinned public dependencies (`lake exe cache get`), or a warm `.lake/packages` matching [`lake-manifest.json`](lake-manifest.json).

### Third-Party Code and Data Provenance
This paper is purely formal and mathematical; it distributes no third-party datasets, corpora, or model weights. All external dependencies are open-source Lean 4 libraries pinned by Git revision in [`lake-manifest.json`](lake-manifest.json) and fetched on demand at build time (not vendored):
- `mathlib` (`leanprover-community/mathlib4`, `v4.33.0`, rev `db584cd6d46c92f209a44c0f1c829460d327499d`, Apache-2.0) and its eight transitive Lean packages (`batteries`, `aesop`, `Qq`, `proofwidgets`, `importGraph`, `LeanSearchClient`, `plausible`, `Cli`).

### One-Command Verification
From this directory:
```sh
./run.sh
```
`run.sh` fetches the pinned public Mathlib cache if `.lake/packages/mathlib` is absent, builds `Scheming` with `moreLeanArgs = ["--trust=0"]` (declared in [`lakefile.toml`](lakefile.toml)), and runs `lake env lean --trust=0 Audit.lean`.

Verified output under Lean 4.33.0 (`--trust=0`):
- **16 modules** (`Scheming.lean` plus 15 proof modules under `Scheming/`)
- **957 serialized constant entries** (660 theorem entries), **955 distinct constants** (658 theorems), including **149 explicit theorem statements** (112 public, 37 private)
- **0** forbidden proof shortcuts (`sorry`, `admit`, `native_decide`), **0** custom axioms, **0** `unsafe`/`implemented_by`/`extern` declarations
- Transitive axioms: `propext`, `Classical.choice`, `Quot.sound` only

## Scope and Limitations

- **Behavioural model, not intent inference.** The framework studies a finite behavioural hypothesis class with an explicit inner-incentive layer; it does not infer internal motives from transcripts or predict when neural-network training produces scheming.
- **Trusted diagnostic channel.** Type diagnostics (or their partition coarsenings) are assumed noise-free and verifiable by construction. Without verifiable type information, all aligned paths coincide and adaptive auditing collapses to fixed slates.
- **Stipulated prior and channel.** Prior description lengths, opportunity structure, capacity limits, and the learner's label-flip likelihood model are stipulated inputs, not inferred from stochastic gradient descent.
- **Full-layer assumption.** Exact sample balancing and the pair-model tie reduction rely on closure under cell exchange within each type's layer; the two-bank result (`Scheming.bank_frontier`) shows that both global balancing and total-cardinality pricing fail when capacity splits across nontransferable banks.
- **Deterministic worst-case audits.** Query bounds govern deterministic sound audits (zero false alarms on aligned policies) and worst-case depth, rather than bounded-error randomized query complexity.
- **Formalization boundary.** Lean verifies all rational payoffs, probabilities, mode counts, attainable minima, finite pass thresholds, integer rounding identities, unbounded gaps, and rational retry recurrences. The probabilistic interpretation of independent retries, limiting $9/8$ retry ratio, sorted-scan bounds, observable-function quotient comparison, and per-leaf diagnostic risks are elementary derivations in [`PAPER.md`](PAPER.md) / [`PAPER.pdf`](PAPER.pdf).
