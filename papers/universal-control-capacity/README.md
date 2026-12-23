# When to Retry a Suspicious Action: Exact Frontiers for Shared-Stock AI Control, Adaptive Composition, and Finite Verification Games

**Author:** Seinari Research · **Date:** December 2026

A monitor flags suspicious actions across a sequence of deployments. When an alarm fires, a controller may pass the action or spend from a shared pathwise intervention stock to resample twice and fall back to a trusted action if both candidates remain suspicious. An adaptive attacker observes every past alarm and intervention before deciding when to submit a single harmful payload. How much worst-case safety can the controller guarantee for a given stock and expected honest performance loss allowance?

- [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Paper (PDF)](PAPER.pdf)
- [Literature & Priority](LITERATURE.md) · [Lean Entry Point](Control.lean) · [Audit Script](Audit.lean) · [Solver Benchmark](Bench.lean)

---

## Main Theorems

1. **Exact robust safety–usefulness frontier (`Control.Resample.Retry.robust_frontier`, `Control.Resample.frontier`, `Control.Resample.Retry.deployment_frontier`).**
   For an ordered schedule $s$ of jobs with honest alarm probabilities $f_i \in [0,1]$, payload neutralization floors $d_i \in (0,1]$, conditional replacement loss bounds $w_i \in [0,1]$, and integer stock debits $b_i \in \mathbb{N}$, define the backward stock ceiling $C_s(k)$ from $C_{\emptyset}(k)=1$ via
   $$C_{i::s}(k) = \begin{cases} 0 & k < b_i, \\ \min\!\left\{d_i,\; \dfrac{d_i C_s(k)}{d_i + f_i\big(C_s(k)-C_s(k-b_i)\big)}\right\} & k \ge b_i, \end{cases}
   \qquad H_s = \sum_{i \in s} \frac{f_i w_i}{d_i}.$$
   For any safety target $t \ge 0$, stock $k \in \mathbb{N}$, and expected honest loss allowance $B \in \mathbb{R}$, there exists a **single** randomized policy achieving expected honest loss $\le B$ and worst-case safety $\ge t$ against all mixed adaptive stopping strategies simultaneously across **every** scored two-retry batch source in the conditional envelope if and only if
   $$t \le C_s(k) \qquad\text{and}\qquad H_s t \le B.$$
   Below the stock ceiling, minimum expected honest loss is linear in required safety with slope $H_s$, independent of stock and job order. An explicit scored batch source (`realizable`) witnesses sharpness over the entire envelope.

2. **Single-unit optimal job scheduling (`Control.Resample.single`, `Control.Resample.order`).**
   For unit debits ($b_i = 1$) and a single shared reservation ($k = 1$) on a nonempty schedule, $C_s(1)^{-1} = \max_j \left(\sum_{i < j} f_i/d_i + 1/d_j\right)$. Sorting independent jobs in descending order of $(1 - f_i)/d_i$ (a reduction to Jackson's earliest-due-date rule) simultaneously dominates every other permutation at every honest loss allowance $B$. In the verified two-job example (`order_effect`), ordering job A before job B raises attainable safety from $3/8$ to $1/2$ at the same loss allowance $7/120$.

3. **Calibration transfer (`Control.Resample.Retry.transfer`, `run_error`, `cost_error`).**
   Under uniform conditional error ceilings $(c_i, h_i, p_i, l_i)$ on cover alarm rates, honest alarm rates, payload rescue, and honest replacement loss, any certified policy transfers bidirectionally between nominal and deployment models with explicit shifts $(R_s, D_s)$ independent of policy size and history count:
   $$R_{i::s} = \max(p_i,\, R_s + c_i), \qquad D_{i::s} = l_i + D_s + h_i \sum_{j \in s} w_j.$$

4. **Adaptive composition and cost-bounded plan extraction (`Control.Joint.extraction`, `extraction_weight`, `extraction_size`, `scalar_law`, `unique_decoder`).**
   For two local binary-observation devices with nontransferable query budgets $(n, m)$ and a single controller allowed arbitrary cross-device adaptive interleaving, a function $g$ of the two individual capacities computes the joint capacity across all finite two-device experiments and all budget pairs if and only if the two-bit readout rule $F$ is coordinatewise nondecreasing, in which case $g$ is uniquely forced to be the bilinear extension $\bar{F}$ on $[0,1]^2$. For any product prior and any given interleaved tree $T$, the constructive recursive extractor `Joint.extract` outputs one pair of local trees $(L, R)$ that dominates $T$ simultaneously for every increasing readout $F$ and satisfies $W(L) \le W(T)$, $W(R) \le W(T)$, and $W(L) + W(R) \le W(T) + c$ for arbitrary nonnegative integer instruction prices (in particular $\mathrm{nodes}(L) + \mathrm{nodes}(R) \le \mathrm{nodes}(T) + 1$).

5. **Ordered-field finite-game solver (`Control.Master.master`, `saddle`, `minimax`, `identify`, `Control.Projection.recover_spec`).**
   For any finite game with exact behavioral covers over an arbitrary ordered field $K$, a finite crossing-envelope sweep and back-substitution algorithm constructs both optimal mixed samplers and proves exact minimax equality without compactness or external linear programming. Over $\mathbb{Q}$, the algorithm executes directly inside Lean (`Control.Example.exact_output` and `Bench.lean`).

6. **Four operational reductions and behavioral equivalence (`Control.lean`, `Control/Behavior.lean`).**
   - *Inspection and finite-memory attackers* (`weak_verifier`, `finite_memory`): $k$ of $N$ inspections at detection $d$ achieve $dk/N$ against full-history attackers and $d\min(k,L)/L$ with $L=\min(N,M+1)$ against clockless $M$-state deterministic machines drawn from a private law.
   - *Debate with a fallible judge* (`fallible_debate`, `Debate.amplification`, `Debate.behavior_value`): exact likelihood recursion $B_n(1,1)/2$ on separated disputes ($1/2$ otherwise), with realization equivalence (`Behavior.toStrategy`, `Behavior.ofStrategy`) between full-history behavioral response kernels and contingent tape laws.
   - *Off-switch control* (`off_switch`, `Shutdown.bayes`, `defer_iff`, `rational_premium`): expected-utility Bayesian premium and adversarial unit-stakes value $\mathbf{1}_{l+h \le 1}\cdot\tfrac12 + \mathbf{1}_{l+h > 1}\cdot\tfrac{h}{1+h-l}$.
   - *Deception auditing* (`deception_audit`, `Deception.service_iff`): exact benign-service vs. worst-case-detection frontier $1 - (1-v)a$ and balanced value $(1 + \binom{N-n}{d}/\binom{N}{d})^{-1}$ for $n$ adaptive probes against a hidden $d$-site trigger in $N$ sites.

7. **Model-sensitivity comparisons (`Control/Sensitivity.lean`).**
   Exact two-sided certificates quantifying four structural perturbations: redrawing a one-state attacker's strike bit each step ($v=(1-v)^n \to 0$, dropping from $1/2$ to $(3-\sqrt{5})/2$ at $N=3$); requiring shared hidden bits across devices ($1/2 \to 1$); replacing conditional debate reliability by marginal reliability or a hidden persistent mode ($B_n \to p$ and $V_n = rp + (1-r)B_n$); and permitting command inversion in the off-switch menu ($\max(h,1-l)/(1+h-l)$).

---

## Proof Map

| Module | Contents |
|---|---|
| `Control/Lottery.lean` | Finite binary-coin sampler monad `Law K X`, expectation algebra, and Fubini interchange (`swap`) |
| `Control/Projection.lean` | Ordered-field crossing-envelope sweep, chord invariant, and back-substitution (`share_spec`, `recover_spec`) |
| `Control/Master.lean` | `ControlEnv`, `PrincipalBudget`, `ProtocolClass`, behavioral covers, `master`, `saddle`, `minimax`, `identify` |
| `Control/Session.lean` | Adaptive binary-observation decision trees `Plan`, work accounting (`fits`), local `Device` semantics |
| `Control/Readout.lean` | Bilinear two-bit readout `Rule`, unnormalized `Mass` transport, branching identities |
| `Control/Interleave.lean` | Interleaved `Joint` trees, `extract`, simultaneous dominance (`extraction`), arbitrary-price bounds (`extraction_weight`, `extraction_size`) |
| `Control/Composition.lean` | `composition`, `unique_decoder`, and exact characterization `scalar_law` |
| `Control/Resample.lean` | Reduced shared-stock game, `push`/`cap`/`compose`, `price`, `Hazard`, `solve`, `frontier` |
| `Control/Order.lean` | Unit-debit single-stock closed form `single` and Jackson EDD ordering `order` |
| `Control/Retry.lean` | Scored two-retry interpreter (`Batch`, `Source`, `run`, `cost`), `Within`, `transfer`, `deployment_frontier`, `Envelope`, `uniform_policy` |
| `Control/Illustration.lean` | Realizable worst-case scored source (`realizable`), two-job `order_effect`, and `robust_frontier` |
| `Control/Oversight.lean` | Patient-strike inspection equalizer (`equalizer`), uniform ambush (`ambush_score`), `capacity` |
| `Control/Memory.lean` | Clockless $M$-state attacker reachability (`reachable_iff`) and finite-horizon capacity |
| `Control/Sampling.lean` | Uniform sampling helper on nonempty finite sets |
| `Control/Panel.lean` | Likelihood recursion `best`, tie pairing, monotonicity, and exponential error bound `error_sq` |
| `Control/Debate.lean` | Reactive fallible-judge debate, `installed_fits`, `clear`, `blind`, `amplification` |
| `Control/Behavior.lean` | Realization equivalence between probability vectors, behavioral response kernels, and tape laws (`behavior_value`) |
| `Control/Shutdown.lean` | Bayesian off-switch (`bayes`, `defer_iff`, `rational_premium`) and adversarial `robust` value |
| `Control/Deception.lean` | All-negative slate reduction (`no_hit`), `service_iff`, hypergeometric `planted_coverage` and `planted_capacity` |
| `Control/Sensitivity.lean` | Exact two-sided certificates for fresh coins, shared bits, persistent/hybrid judge error, and command inversion |
| `Control/Examples.lean` | Kernel-checked rational execution (`exact_output : output = (1/3, 1/3, 1/3)`) |
| `Control.lean` | Top-level operational corollaries (`weak_verifier`, `finite_memory`, `fallible_debate`, `off_switch`, `deception_audit`) |
| `Audit.lean` | Exhaustive module-closure, axiom, and forbidden-marker audit plus `#eval` and `#print axioms` |
| `Bench.lean` | Executable comparison of the verified rational sweep against an independent rational simplex tableau on 9 games |

---

## Assumptions and Limits

- **Single strategic payload and fixed interface.** The shared-stock frontier assumes at most one harmful payload, harmless cover and honest actions by contract, trusted fallback safety, public visibility of `(clear, passed alarm, replaced)` without leaking inner retry scores or unused coins, and a pathwise hard reservation stock $k$. Multi-step cumulative harm, trajectory rollback, human auditing, or covertly inflated cover alarm rates ($g_i > f_i$) fall outside the envelope and alter both ceiling and price.
- **Conditional calibration.** The envelope and calibration-transfer bounds hold conditionally after every public history, not merely on pooled marginal validation statistics. Over long horizons, worst-case transfer shifts $(R_s, D_s)$ can become vacuous.
- **Scheduling scope.** The descending $(1-f_i)/d_i$ rule is proved for $k = 1$ with unit debits $b_i = 1$ under reorderings that preserve the conditional envelope; it does not prescribe an optimal order for general $k > 1$, variable debits, or dependent sequential trajectories.
- **Finite behavioral covers and solver scaling.** `Master.master` requires explicit finite behavioral covers; continuous action/sensor families without finite covers are handled directly via two-sided certificates (as in `Resample` and `Sensitivity`). The crossing-envelope sweep is a concise formal proof tool whose candidate list grows up to $2^N - 1$ on $N$-site diagonal games; practical LP solvers such as simplex are orders of magnitude faster (`Bench.lean`).
- **Local device independence in composition.** `Joint.scalar_law` requires local device transitions and nontransferable budgets $(n, m)$. Shared state transitions, shared hidden-state constraints, or transferable query pools break scalar factorization.

---

## Reproduce

**Prerequisites:** Lean **4.33.0** (`leanprover/lean4:v4.33.0`, managed via `elan`) and internet access on a cold machine to fetch the pinned public Mathlib **v4.33.0** cache (`lake-manifest.json`, commit `db584cd6d46c92f209a44c0f1c829460d327499d`).

Run the entire build, `--trust=0` module/axiom/marker audit, kernel-checked rational example, and 9-game exact rational solver benchmark with a single command from this directory:

```sh
./run.sh
```

To run individual steps manually:

```sh
lake exe cache get                        # cold machine only: fetch pinned public Mathlib cache
lake build Control                        # builds all 22 modules with --trust=0 (from lakefile.toml)
lake env lean --trust=0 Audit.lean        # full import-closure & axiom audit + #print axioms
lake env lean --run Bench.lean            # 9 exact rational sweep vs. simplex verifications
```

**Verification summary:** `lake build Control` compiles 22 Lean modules (`Control` and 21 submodules) under `--trust=0`. `Audit.lean` verifies all **1,548 declarations** and **783 theorem constants** (source: **90 theorems + 114 lemmas**), with **0 custom axioms**, **0 forbidden markers** (`sorry`, `admit`, `native_decide`), and transitive axiom set `{propext, Classical.choice, Quot.sound}`. `Bench.lean` verifies exact rational primal/dual feasibility and value agreement across all 9 benchmark games.

---

## Provenance and Third-Party Dependencies

- **First-party content:** All Lean proof modules, benchmark code, and manuscript files in this directory are original Seinari Research work governed by the repository's root licenses (`LICENSE` and `LICENSE-PAPERS`).
- **Third-party dependencies:** Only the public Lean 4.33.0 toolchain and pinned public packages listed in `lake-manifest.json` (`mathlib`, `batteries`, `aesop`, `Qq`, `importGraph`, `plausible`, `proofwidgets`, `Cli`, `LeanSearchClient` — all fetched from public GitHub repositories under their respective open-source licenses). No third-party datasets, model weights, or vendored external source files are included.
