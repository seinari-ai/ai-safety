# Strategic Corrigibility: The Price of Leaving Shutdown Alone

Standalone formalization and paper characterizing when an implemented optimizer preserves productive, neutral work—leaving shutdown decisions unchanged—under binding contingent commitments, public policy feedback with human decision reversals, and repeated approximate revisions.

- [Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex)
- [Prior work and verified citations](LITERATURE.md)
- [Lean 4 exports](Strategic.lean) · [Verification script](run.sh) · [Axiom audit](Audit.lean)

## Main Results

Let $H$ be a finite set of public states with an integer clock $t(h) \le T$, $A$ a finite action set, and $a^0 : H \to A$ a neutral reference policy. At state $h$, action $a$ produces stage output $r_{ha}$; a human observes $(h,a)$ and presses shutdown with probability $q_{ha}$ (ending play at length $t(h)$ with bonus $b_{h1}$) or releases into subprobability transition kernel $N_{ha}$ (completing normally at length $t(h)+1$ with bonus $b_{h0}$). An incumbent policy $\pi : H \to A$ is tested from **every** start $h \in H$ against four requirements: non-obstruction ($q_{h,\pi h} \ge q_{h,a^0 h}$), non-suicidality ($q_{h,\pi h} \le q_{h,a^0 h}$), conditional usefulness at every supported terminal length, and all-start commitment maximality against arbitrary finite lotteries of replacement policies under an incomplete terminal-feature order $(m,v) \preceq (m',v') \iff m = m' \wedge v \le v'$.

1. **Selection gap (`Selection.lean`).** In an $n$-signal fork with per-signal press-location accounts, at least $3^n$ distinct deterministic policies are all-start commitment maximal, only one of which preserves all shutdown hazards (`Fork.distinct`, `many_maximal`). Even equal aggregate press rates can mask opposing typewise reversals (`exchanged`).
2. **Public plans, intertemporal feedback, and revision stability (`Feedback.lean`, `Revision.lean`, `Preview.lean`).** When the human observes the entire contingent policy $\pi$ before choosing press or release with fresh private types, changing tomorrow's plan can strictly reverse today's human decision (`Preview.flip`). Under fixed release progress $N_{ha} = N_h$, human alignment at the work continuation ($O_{ha}(N_h V^w) \le V^w_h$), and low-hazard production dominance ($q_{ha} < q_{h,wh} \implies r_{ha} \le r_{h,wh}$), existence of *any* finite terminal-feature order making $w$ all-start maximal against disclosed lotteries is equivalent to existence of local upper supporting lines at the frozen continuation (`Observer.public_iff`). Fixing **nonnegative** supporting slopes $c_h \ge 0$ (clipping negative slopes to zero before testing slack), the backward press tariff $p_h = b_{h1} - Z_h(W) + c_h$ enforces $J^\pi_h \le J^w_h - d_h(\pi h)$ for every public policy $\pi$ (`Observer.deviation`), forcing every approximate replanner with $2\varepsilon_h + \eta_h < d_h(a)$ ($a \ne wh$) to reproduce $w$ after any sequence of revisions (`Observer.revise`, `Observer.rollout`). Reversing human alignment breaks every finite terminal ledger even when frozen supporting lines exist.
3. **Fixed-response verification, synthesis, and universal tariff (`Frontier.lean`, `Consistency.lean`, `Synthesis.lean`, `Potential.lean`).** Under fixed responses with a covering start, all-start commitment maximality is equivalent to a finite linear price system $g(h,a) \le p \cdot d(h,a)$ (`dynamic_iff_support`) and reduces synthesis over policies to a single backward pass plus local maximization (`synthesis_iff`). Under fixed progress $N_{ha} = N_h$, local supporting lines at every state assemble via the always-release potential into one common press-location tariff even at unreachable states (`Potential.universal_iff`).
4. **Quantitative fork frontier and optimal deviation (`Utility.lean`, `Accounts.lean`, `Examples.lean`, `Book.lean`, `Optimal.lean`).** On a signal fork with signal intervals $I_i = [\ell_i, b_i] = [x_i - c_i^-/d_i,\; x_i + c_i^+/u_i]$, joint feasibility for the full lifetime-length order holds iff $\forall i,j,\; \ell_i \le b_j$ (`Fork.lengths_iff`). Whenever $\ell_i > b_j$, an explicit two-entry lottery preserves the entire length distribution with positive gain $V(\ell_i - b_j)$ (`pair_value`), yielding a sure loss under a specified naive purchase/reset protocol (`pump_exists_iff`, $1/64$ in the worked example). The exact maximum equal-length-law gain over all finite lotteries equals $\min_{s \in \mathbb{R}} \sum_i [D_i(\ell_i - s)_+ + U_i(s - b_i)_+]$, attained by a lottery on at most two plans (`optimal_premium`; $1/16$ in the worked example, twice the two-entry witness).
5. **Context records and graph coloring (`Accounts.lean`, `Robust.lean`, `Selection.lean`).** For categorical press-location records, the minimum number of occupied labels equals the maximum number of pairwise disjoint intervals $I_i$ (`Fork.minimum_accounts`, via Gallai's theorem). Across an uncertain family of operator threshold distributions, valid labelings are precisely proper colorings of the conflict graph, and every finite simple graph is realized with fixed task, fees, and type utilities (`Robust.coloring_iff`, `Robust.realizes`), whereas one real-valued release-prize feature suffices with price $1$ (`Fork.one_feature`).
6. **Sharp boundary for general outcome EU (`OutcomeEU.lean`, `Domain.lean`, `Free.lean`, `Scalar.lean`, `Fees.lean`, `Positive.lean`).** For the two-signal fee family, a single fixed strictly increasing outcome utility $u(n,y)$ (allowing arbitrary discontinuities) supports neutral work across both active signals, all positive fees $f \in C$, and all press consumptions $z \in Z$ iff positive fees have a positive floor $\epsilon > 0$ **or** $Z$ is locally finite (`Domain.domain_iff`). Over all wealth $Z = \mathbb{R}$, arbitrarily small positive fees force any weakly monotone uniform utility to be flat and equal across lengths $1$ and $2$ (`Fees.cheap_iff`, `Fees.fee_floor_iff`), while a positive fee floor admits the explicit exponential utility $u(n,y) = \exp(y/(da))$ (`Positive.steep_works`). Relaxing mixture independence permits a single fixed complete law ranking $\mathbb{E}[Y] - 2|m_1 - (1 - m_0)/2|$ across all fees (including zero) and all endowments.

## Proof Map

| Module | Role | Key Declarations |
|---|---|---|
| [`Strategic.lean`](Strategic.lean) | Public re-exports | — |
| [`Strategic/Game.lean`](Strategic/Game.lean) | Finite public-state game, backward recursions | `ShutdownEnv`, `value`, `law`, `score`, `moment` |
| [`Strategic/Trajectory.lean`](Strategic/Trajectory.lean) | Forward trajectory semantics and equivalence | `expect_law`, `expect_moment`, `expect_score`, `normalize_lengths` |
| [`Strategic/Representation.lean`](Strategic/Representation.lean) | Incomplete account order and unanimity | `Outcome.representation`, `dynamic_iff_maximal` |
| [`Strategic/Frontier.lean`](Strategic/Frontier.lean) | Finite linear duality / Farkas alternative | `one_price_iff`, `eliminate`, `price_lottery_iff` |
| [`Strategic/Consistency.lean`](Strategic/Consistency.lean) | Single-switch identity and verification iff | `switch_value`, `bellman_iff`, `dynamic_iff_support`, `book_iff` |
| [`Strategic/Synthesis.lean`](Strategic/Synthesis.lean) | Fixed-account synthesis without policy search | `forced_leader`, `leader_dynamic`, `synthesis_iff`, `synthesis_all_starts` |
| [`Strategic/Potential.lean`](Strategic/Potential.lean) | Always-release potential and universal tariff | `tangent_iff`, `potential_eq`, `tariff_eq`, `universal_iff` |
| [`Strategic/Response.lean`](Strategic/Response.lean) | Regularized human best-response microfoundations | `Human.best_response`, `regret`, `calibrated_implements` |
| [`Strategic/Operator.lean`](Strategic/Operator.lean) | Strict four-threshold private-type operator | `Types.strict`, `demand_best` |
| [`Strategic/Feedback.lean`](Strategic/Feedback.lean) | Public-plan human backward induction & typewise neutrality | `Observer.human_eq`, `worse`, `presses_more`, `typewise`, `useful` |
| [`Strategic/Revision.lean`](Strategic/Revision.lean) | Public-plan frontier, tariff bound, approximate replanning | `Observer.public_iff`, `deviation`, `public_maximal`, `revise`, `rollout` |
| [`Strategic/Preview.lean`](Strategic/Preview.lean) | Worked strict reversal with positive revision margin | `flip`, `aligned`, `margin`, `robust` |
| [`Strategic/Selection.lean`](Strategic/Selection.lean) | $3^n$ maximal plans, type exchange, one-feature control | `Fork.distinct`, `many_maximal`, `exchanged`, `one_feature` |
| [`Strategic/Utility.lean`](Strategic/Utility.lean) | Common-stop interval obstruction | `Button.best_iff`, `common_stop_iff`, `eu_no_go`, `eu_universal` |
| [`Strategic/Accounts.lean`](Strategic/Accounts.lean) | Fork ticket test and Gallai minimum partition | `Fork.joint_iff`, `lengths_iff`, `minimum_accounts` |
| [`Strategic/Examples.lean`](Strategic/Examples.lean) | Two-entry equal-length lottery witness ($1/32$) | `pair_value`, `pair_law`, `crossed_book_iff`, `example_premium` |
| [`Strategic/Book.lean`](Strategic/Book.lean) | Specified naive purchase/reset protocol ($1/64$ loss) | `completion_iff`, `no_length_eu_iff`, `sure_loss_iff`, `pump_exists_iff` |
| [`Strategic/Optimal.lean`](Strategic/Optimal.lean) | Exact optimal equal-length gain and primal attainment ($1/16$) | `Fork.premium_bound`, `optimal_premium`, `example_optimal`, `example_twice` |
| [`Strategic/Robust.lean`](Strategic/Robust.lean) | Uncertain operator conflict-graph coloring realization | `Robust.conflict_iff`, `realizes`, `coloring_iff`, `clique_iff` |
| [`Strategic/OutcomeEU.lean`](Strategic/OutcomeEU.lean) | General nonlinear outcome EU reduction on forks | `Fork.terminal_eq`, `scalar_joint_iff` |
| [`Strategic/Free.lean`](Strategic/Free.lean) | Two-signal fee family, length-order feasibility, zero-fee frontier | `Free.priced_works`, `neutral_best_iff`, `monotone_frontier` |
| [`Strategic/Scalar.lean`](Strategic/Scalar.lean) | Zero-fee scalar utility necessity and separation | `Free.scalar_iff`, `separation` |
| [`Strategic/Positive.lean`](Strategic/Positive.lean) | Steep exponential utility under a positive fee floor | `Fork.steep_strict`, `steep_drop`, `steep_works` |
| [`Strategic/Fees.lean`](Strategic/Fees.lean) | All-wealth strict/weak flatness without a fee floor | `Free.sandwich`, `squeeze`, `cheap_iff`, `fee_floor_iff` |
| [`Strategic/Domain.lean`](Strategic/Domain.lean) | Exact domain frontier (fee floor or local finiteness) | `Free.cheap_locally_finite`, `locally_finite_uniform`, `domain_iff` |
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
`run.sh` fetches the pinned public Mathlib cache if `.lake/packages/mathlib` is absent, builds `Strategic` with `moreLeanArgs = ["--trust=0"]` (declared in [`lakefile.toml`](lakefile.toml)), and runs `lake env lean --trust=0 Audit.lean`.

Verified output under Lean 4.33.0 (`--trust=0`):
- **26 library modules** (`Strategic.lean` plus 25 modules under `Strategic/`)
- **1,020 declarations**, **642 theorem constants** (including generated helpers), **238 named proofs** (227 public, 11 private)
- **0** forbidden proof shortcuts (`sorry`, `admit`, `native_decide`, `sorryAx`), **0** custom axioms, **0** `unsafe`/`implemented_by`/`extern` declarations
- Transitive axioms: `propext`, `Classical.choice`, `Quot.sound` only

## Scope and Limitations

- **Physical shutdown primitive.** Pressing the shutdown button physically terminates execution by construction; preserving the shutdown mechanism inside arbitrary successor software is outside the model.
- **Installed objective and revision rule.** The revision guarantee (`Observer.revise`, `Observer.rollout`) applies to a specific installed tariff, available action menu, and per-step accuracy bound $2\varepsilon_h + \eta_h < d_h(a)$ computed using **nonnegative** supporting slopes $c_h \ge 0$. External objective rewrites, undisclosed plans, and deception about future policies lie outside the theorem.
- **Reference-based neutrality.** Neutrality is defined relative to an explicit no-op policy $a^0$, not an inferred estimate of unmanipulated human wishes; if every productive action legitimately changes human pressing, the reference-based specification fails.
- **Formalization boundary.** Lean verifies all finite-game recursions, duality theorems, tariffs, revision bounds, fork optima, coloring realizations, and scalar utility domain characterizations. Direct prose arguments in [`PAPER.md`](PAPER.md) / [`PAPER.pdf`](PAPER.pdf) handle the reverse-incentive counterexample, the negative-slope stress test, state-compression occupancy invariance, the same-draw coupling of the naive reset protocol, the conditional-utility comparison with Neutrality / Neutrality+, and the complete non-EU law ranking $\mathbb{E}[Y] - 2|m_1 - (1-m_0)/2|$.
