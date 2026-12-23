# Weak-Verifier Oversight: When Can a Patient Attacker Force Collapse?

Standalone publication package for **Seinari Research** (December 2026).

- [Full paper (PDF)](PAPER.pdf) · [LaTeX source](PAPER.tex) · [Markdown edition](PAPER.md)
- [Verified literature review](LITERATURE.md)
- [Lean 4 entry point](Oversight.lean) · [Axiom audit](Audit.lean) · [One-command verifier](run.sh)

## Main Results

We analyze a finite-horizon stopping game with strategic review in which a defender must deliver at least $k$ real jobs on every positive-probability clean path of length $T$ (including paths with false alarms), while a patient attacker chooses when to commit a harmful action and then argues for acceptance at catastrophe risk cap $0 \le \delta < 1$.

1. **Weak-to-trusted affine reduction and exact Bellman recursion (`Oversight.Game`, `Oversight.Bellman`, `Oversight.Boundary`).** For a fixed policy and completion-closed attack menu with audit miss rate $\beta$, $\sup_u r_\beta(u) = \tau_\beta(\sup_u r_0(u))$ where $\tau_\beta(x) = \beta + (1-\beta)x$, inducing the trusted risk threshold $q = \max\{0, (\delta-\beta)/(1-\beta)\}$ for $\beta < 1$ (and $0$ for $\beta = 1$). Beyond a fixed policy, we establish exact finite Bellman recursions and characterize both collapse and linear deployment across four attacker-clue contracts.
2. **Expected lifetime mutual information saddle (`Oversight.Lifetime`, `Oversight.Budget`, `Oversight.Boundary`).** Under an expected cumulative mutual information budget $B \ge 0$ through stopping, we construct a single universal defense and a single universal causal attack attaining the exact finite saddle $V(T, k, B) = \tau_\beta(w_*)$, where $w_* = \max\{w \in [p, 1] : d(w \| p) \le B\}$ and $p = k/T$ ($0 < k < T$). Feasibility is equivalent to $p \le q$ and $B \le d(q \| p)$, yielding $\lfloor S/e \rfloor \le M \le \lfloor S \rfloor$ with $S = qT \exp(-B/q)$. Linear deployment holds iff $\beta_T$ eventually stays bounded below $\delta$ and $B_T$ is bounded; collapse holds iff $q_T T \exp(-B_T/q_T)$ is bounded.
3. **Pointwise per-decision information and intermediate growth (`Oversight.Mutual`, `Oversight.MIgap`, `Oversight.Exact`, `Oversight.Indicator`, `Oversight.Applications`).** Under a per-history mutual information cap $\varepsilon_T$ on the full channel ball, the finite capacity sandwich yields scale $\min(qT, q^2/\varepsilon_T)$ up to constants depending on $\delta$ and one lattice unit; any fixed positive $\varepsilon > 0$ forces bounded capacity even at $\beta = 0$. Under selective channels with tell rate $\rho$, the exact minimax value is $\tau_\beta(G_\rho(k)/G_\rho(T))$; an explicit $T=2, k=1$ counterexample separates policy-dependent responses from universal behavioral attacks; and horizon-varying $\beta_T$ realizes every nonnegative integer quota sequence $0 \le j(T) \le \delta T$, including intermediate $\Theta(\sqrt{T})$ growth.
4. **Interactive review, common helpers, and fixed-sensor separation (`Oversight.Protocol`, `Oversight.CrossExam`, `Oversight.Operational`, `Oversight.Judge`).** For adaptive binary exams of depth at most $n$ with per-query overlap at least $s$, one common helper across clean and deceptive inputs, and prescribed clean alarm rate $\alpha$, the exact optimal miss rate is $\beta_* = (s^n - \alpha)_+$. At $n = 2$, $s = 2/3$, and clean acceptance $2/3$: a fixed $(2/3, 1/3)$ sensor (attained by an explicit strategic citation dialogue) achieves optimal bad acceptance $1/3$ ($0$ real jobs at $\delta = 1/3$), optimizing over any single binary sensor with overlap $\ge 2/3$ achieves $(5 - 2\sqrt{3})/9 \approx 0.1707$ (proved on paper from the formal support bound), while a public lottery over two overlap-$2/3$ devices achieves $1/9$ ($\lfloor T/4 \rfloor$ real jobs at $\delta = 1/3$).
5. **General experiments, alarm contracts, and private retries (`Oversight.Experiment`, `Oversight.KL`, `Oversight.Renyi`, `Oversight.Alarm`, `Oversight.Retry`, `Oversight.RetryLeak`).** Prior-independent experiments are priced by $R_T = \sup a/(1+Tb)$, yielding uniform $\Theta(q \log T)$ (KL) and $\Theta(q T^{1-1/r})$ (Rényi $r > 1$) bounds. Permanent shutdown on false alarms ($\alpha > 0$) makes every $k > 0$ infeasible at $\delta < 1$. Under repair-and-resume, exact constant-rate and history-dependent alarm budgets separate starting at $T = 3$ ($1/8$ vs. $1/6$ expected repairs in the worked instance). When an undetected audit strike allows private retries rather than immediate catastrophe, the blind minimax saddle is $V_{\mathrm{retry}} = k / (k + (1-\beta)(T-k))$, supporting $5$ real jobs out of $100$ at $\delta = 0.1, \beta = 0.5$ (versus $0$ under catastrophe on acceptance), and clue-aided retry reduces pointwise in the policy to trusted one-strike oversight with transformed menu $(a, b) \mapsto (a, (1-\beta)b)$.

## Assumptions and Scope

- Delivery is pathwise on every positive-probability clean path (stronger than expected usefulness).
- In the base game, the attacker's menu depends on public history and current prior with no persistent private clue about future jobs; the retry variant adds private recall of past attempts with identical public transitions after a missed strike and a compliant audit, and unlimited retries within $T$ rounds.
- Interactive design assumes one common helper facing all deceptive provers and a given cooperative clean prover with no external semantic truth oracle; conditional miss and alarm guarantees hold at every public history.
- The single-sensor optimization yielding $(5 - 2\sqrt{3})/9$ is proved on paper atop the formalized fixed-sensor support bound; all other theorems in the paper are machine-checked in Lean 4.

## Proof Map

All Lean 4 sources live under [Oversight/](Oversight/) and are imported by [Oversight.lean](Oversight.lean):

| Area | Modules | Key Entry Points |
|---|---|---|
| Core game & affine tilt | `Channels`, `Game`, `Bellman`, `Boundary` | `risk_le_tilt`, `tilt_le_finish`, `bellman_exact`, `quota_bellman`, `zero_iff`, `cumulative_price` |
| Signal & divergence menus | `Information`, `Signal`, `KL`, `Renyi`, `Experiment` | `mi_image`, `fixed_experiment`, `kl_scale`, `renyi_scale`, `experiment_quota`, `experiment_design` |
| Lifetime MI saddle | `Lifetime`, `Budget` | `uniform_dual`, `target_guarantee`, `Lifetime.saddle`, `finite_price`, `collapse_iff`, `linear_iff` |
| Pointwise MI & exact quotas | `MIgap`, `Mutual`, `Exact`, `Growth`, `Indicator` | `mi_lower_small`, `mi_sandwich`, `blind_quota`, `Exact.saddle`, `Indicator.saddle`, `counterexample` |
| Interactive & exam design | `Protocol`, `Judge`, `CrossExam`, `Operational` | `Debate.saddle`, `interactive_iff`, `Coupled.bound`, `Exam.attains`, `design_exact`, `Citation.adaptive_iff`, `quota_split` |
| Regimes & applications | `Regime`, `Applications` | `weak_oversight_dichotomy`, `design_regimes`, `OrderLaw`, `realize_quota`, `intermediate` |
| Alarm contracts | `Alarm` | `shutdown_impossible`, `budget_exact`, `choose_alarm_exact`, `Varying.exact_cost`, `Varying.separation`, `three_rounds` |
| Private retries | `Retry`, `RetryLeak` | `Retry.saddle`, `works_iff_floor`, `Retry.gap`, `worst_eq`, `closure_iff`, `price_law`, `regimes` |

## Reproducible Verification

### Prerequisites

- **Lean 4.33.0** (`lean-toolchain`: `leanprover/lean4:v4.33.0`), installed via [elan](https://github.com/leanprover/elan).
- Public **Mathlib v4.33.0** (pinned in [lake-manifest.json](lake-manifest.json) at commit `db584cd6d46c92f209a44c0f1c829460d327499d`, together with its pinned public dependencies).

### One-Command Replay

```sh
./run.sh
```

`run.sh` performs:
1. A source integrity check verifying zero `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or custom `axiom` declarations across `Oversight.lean` and `Oversight/*.lean`.
2. Automatic download of the pinned public Mathlib cache via `lake exe cache get` if `.lake/packages/mathlib` is not already present.
3. Full compilation of the `Oversight` library with `moreLeanArgs = ["--trust=0"]` (configured in [lakefile.toml](lakefile.toml)).
4. Full transitive axiom and postulate audit via `lake env lean --trust=0 Audit.lean`.

Verified output under Lean 4.33.0 (`--trust=0`):
- **26 library modules, 1,409 declarations, 835 theorem constants** (351 explicit `theorem` commands across `Oversight/*.lean`, plus generated auxiliaries).
- **Transitive axiom set:** `Quot.sound`, `Classical.choice`, `propext` (zero custom axioms, zero proof holes).

## Third-Party Provenance

- **Lean 4** (`v4.33.0`) and **Mathlib4** (`v4.33.0`, commit `db584cd6d46c92f209a44c0f1c829460d327499d`) and their transitive Lake packages (`batteries`, `aesop`, `Qq`, `importGraph`, `proofwidgets`, `plausible`, `LeanSearchClient`, `Cli`) are fetched at build time from their official public repositories under their respective open-source licenses (Apache-2.0).
- No third-party datasets, model weights, or external empirical artifacts are included or required.
- Repository root licenses govern first-party code and paper content.
