# One Verifier Forever: Disclosure, Throughput, and the Probability of Useful Work

**Author:** Seinari Research · **Date:** December 2026

A verifier commits to a review mode before a submitter sees a routing receipt. The submitter can wait indefinitely across an unknown horizon, then submit a single harmful payload. The verifier must bound lifetime catastrophe probability by $\delta < 1$ against every patient stopping policy while delivering honest net work. What expected throughput and realized deployment reliability can a single verifier guarantee forever?

- [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Paper (PDF)](PAPER.pdf)
- [Literature & Priority](LITERATURE.md) · [Lean Entry Point](Capacity.lean) · [Audit Script](Audit.lean)

---

## Main Theorems

1. **Deployment reliability frontier and exact-optimum rigidity (`Capacity.Market.quota_frontier`, Section 3).**
   Under full action disclosure with calendar miss probabilities $\beta_t \le \delta < 1$, blind release ceilings $q_t = (\delta - \beta_t)/(1 - \beta_t)$, and tail infima $e_t = \inf_{s \ge t} q_s$, the maximum probability of achieving at least $k$ honest releases in the first $T$ days ($1 \le k \le T$) among all lifetime-safe verifiers is exactly
   $$\max_{\pi\text{ safe}} \Pr_\pi(L_T \ge k) = e_{T-k},$$
   attained simultaneously for every $(k, T)$ by a single two-state switching controller. Under constant prices ($\alpha = \beta = 1/10$, $\delta = 1/2$, unit release earnings with no release alarms, zero gross audit earnings, unit repair cost), the exact optimal expected net rate is $7/18$ per day, and **every** lifetime-safe controller attaining $7/18$ on all sufficiently long prefixes has the same clean release pattern: $4/9$ of installations release every day from day zero, while $5/9$ never perform a single release.

2. **Partial receipts and delayed public logs (`Capacity.Market.screen_cut`, `exact_screen`, `Capacity.Dispatch.dispatch_value`, Section 2).**
   For an arbitrary calendar $V \subseteq \mathbb{N}$ of disclosed dates (where the current receipt reveals the audit bit) and hidden dates $t \notin V$ (where the current view distribution matches across release and audit conditional on history and observation, even if all past routes become public the next day), set $u_t = e_t$ on $V$ and $u_t = q_t$ on $\mathbb{N} \setminus V$. A single two-state controller with fresh off-branch releases attains every honest prefix simultaneously, yielding exact capacity $C = P(u) = \liminf_{n \to \infty} \frac{1}{n}\sum_{t < n} ((1+\alpha_t)u_t - \alpha_t)$ and characterizing exact attainment of every rate $c$. In a 4-day routing protocol with delayed public logs and $m \in \{0,1,2\}$ pooled pairs (`Capacity/Dispatch.lean`), capacity is $C_m = r + \frac{m}{4}(\delta - r)$ with $r = (\delta - b)/(1 - b)$, yielding $\{0, 1/8, 1/4\}$ at $\delta = b = 1/2$ and $\{1/4, 5/16, 3/8\}$ at $\delta = 1/2, b = 1/3$. For arbitrary adaptive disclosure channels, $P(e) \le C^*(G, \delta) \le P(q)$ (`Market.sandwich`), with exact equality under `Flat` (`exact_adaptive`, `convergent_flat`).

3. **Irregular tells and single-state clocked verifiers (`Capacity.Calendar.exact_irregular`, `sharp`, `power_law`, `endpoint`, Section 4).**
   For a clocked single-state verifier whose releases emit a one-sided tell with arbitrary probability sequence $\varepsilon_t \in [0,1]$, constant miss $\beta \le \delta < 1$, and honest alarm probability $\alpha$, exact capacity is $R(qD) = (1+\alpha)qD - \alpha$, where
   $$D = \sup_{A \subseteq \mathbb{N} \,:\, \sum_{t \in A} \varepsilon_t < \infty} \liminf_{n \to \infty} \frac{|A \cap [0, n)|}{n}.$$
   For nonincreasing $\varepsilon_t$, positive sustainable rate holds if and only if $\sum_t \varepsilon_t < \infty$, $\beta < \delta$, and $R(q) > 0$ (`sharp`), yielding a sharp power-law cutoff $k > 1$ for $\varepsilon_t = c(t+1)^{-k}$ (`power_law`) and an explicit same-law separation between finite horizons and infinite-horizon deployment (`separation`, `harmonic_witness`). Under $\beta < \delta < 1$, the exact blind ceiling $R(q)$ is attained if and only if $\varepsilon_t = 0$ for all $t$ (`endpoint`).

4. **Noisy selective receipts with oscillating misses (Section 5, paper proof).**
   Combining the switching controller with a one-sided binary tell of probability $\varepsilon_t$ on releases yields $C = \sup_{A : \sum_{t \in A}\varepsilon_t < \infty} P(u^A)$ whenever $a = \liminf_t q_t > 0$, jumping discontinuously to $P(u^Z)$ ($Z = \{t : \varepsilon_t = 0\}$) when $a = 0$. This extension is proved mathematically in Section 5 of `PAPER.tex`/`PAPER.md` and is explicitly marked as not formalized in Lean.

5. **Clockless finite-state penalty with and without risk slack (`Capacity.Recall.all_finite`, `exact_clockless`, `exact_reader`, Section 6).**
   On a fixed two-review calendar with dangerous blocks $[4^k, 2 \cdot 4^k)$ and baseline miss $b \le \delta < 1$, put $r = (\delta - b)/(1 - b)$. A one-state verifier reading unary history `List.replicate t ()` achieves exact capacity $r + (1 - r)/3$, whereas **every** finite-state clockless verifier reading constant `Unit` achieves at most $r$ ($0$ versus $1/3$ at zero slack $\delta = b$, and gap $(1-\delta)/(3(1-b))$ at positive slack $\delta > b$).

6. **General shared-row polynomial feasibility dual (`Capacity.ConcreteOversightGame.universal_oversight_capacity`, `Capacity.portfolio_alternative`, Section 7).**
   For an arbitrary finite-branching `ConcreteOversightGame`, finite attack purification (`Finite.finite_iff`) and a direct Lean proof of the box-facet semiring Positivstellensatz (`portfolio_alternative`, specializing Schmüdgen–Schötz Theorem 3.3 and (6.4)) characterize the exact sustainable rate cut: $c \in G.\mathrm{rates}(\delta)$ if and only if there exists a warm-up $N \in \mathbb{N}$ such that $-1$ has no finite nonnegative box-facet polynomial refutation from the shared-row normalization, finite attack risk, and deadline work margins (`rate_iff`). This is a mathematical feasibility characterization rather than a terminating decision algorithm for arbitrary computable inputs.

---

## Proof Map

| Module | Contents |
|---|---|
| `Capacity/Kernel.lean` | `Coin`, finite lottery trees `Law`, stochastic `Kernel`, polynomial test compilation (`Test.eval_poly`) |
| `Capacity/Game.lean` | `ConcreteOversightGame`, `catastropheProb`, `honestOutput`, `Safe`, `Productive`, `Sustainable`, deadline monotonicity |
| `Capacity/Finite.lean` | Key-indexed deterministic attack purification (`purify`, `derandomize`, `finite_iff`) |
| `Capacity/Certificate.lean` | Box-facet `Portfolio` cones, Zorn completion, direct proof of `portfolio_alternative` |
| `Capacity/Capacity.lean` | Game compilation to polynomial tickets, `rate_iff`, `sustainable_iff`, `universal_oversight_capacity` |
| `Capacity/Series.lean` | Abel summation (`abel`), density-to-summability (`density_forces_summable`), power-law tails |
| `Capacity/Indicator.lean` | Single-state clocked tell game `Calendar.game`, `blind_ceiling`, exposure bill `paid` |
| `Capacity/Tails.lean` | Delayed-release construction (`delay`), adaptive tail risk budget (`safe_budget`, `tail_safe`) |
| `Capacity/Prices.lean` | `exact_summable`, `exact_divergent`, `sharp`, `power_law` |
| `Capacity/Dynamic.lean` | Calendar `Terms`, affine expectation laws, `work_total` |
| `Capacity/Disclosure.lean` | Leafwise `Disclosed` decoders, `trap`, `necessary`, `visible_cap`, `full_cap` |
| `Capacity/Lottery.lean` | Two-state hazard switch `Curve`, `chain`, `lottery_safe`, `lottery_output` |
| `Capacity/Market.lean` | `optimal_all`, `cut`, `exact_disclosed`, `disclosed_iff` |
| `Capacity/Limits.lean` | `sandwich`, `Flat`, `exact_adaptive`, `adaptive_iff`, `convergent_flat` |
| `Capacity/Examples.lean` | Bit memory jump (`bit_value`, `memory_jump`), finite-vs-infinite harmonic separation (`separation`, `harmonic_witness`), alarm-price table (`prices`) |
| `Capacity/Automaton.lean` | Dangerous-block census (`density`), arithmetic-progression intersection (`intersects`), finite-state periodicity (`eventual_zero`) |
| `Capacity/Recall.lean` | Zero-slack separation: `exact_recall` ($1/3$) vs. `all_finite` ($0$) |
| `Capacity/Boundary.lean` | `lifetime_limit`, `nonempty_iff`, exact saturation `endpoint`, `open_boundary` |
| `Capacity/Density.lean` | Irregular tell density optimization (`exact_irregular`) |
| `Capacity/Screen.lean` | Partial-receipt screen channel, off-branch hedging (`hedge_safe`, `screen_cut`, `exact_screen`) |
| `Capacity/Dispatch.lean` | Four-day delayed-public-log routing protocol (`dispatch_cut`, `dispatch_value`) |
| `Capacity/Reliability.lean` | Exact release-count CDF and deadline frontier (`quota_frontier`) |
| `Capacity/Slack.lean` | Positive-slack separation via stochastic-matrix contraction (`exact_clockless` $= r$ vs. `exact_reader` $= r+(1-r)/3$) |
| `Capacity.lean` | Root library aggregator importing all 23 submodules |
| `Audit.lean` | Full disk-to-import module check, forbidden-marker scan, declaration/theorem/axiom audit, and `#print axioms` |

---

## Assumptions and Limits

- **Pre-booked, single-strike contract.** The verifier commits to its routing mode before the submitter sees the receipt; the submitter can only wait (leaving honest dynamics intact) or make one terminal harmful submission without retrying after detection or probing to alter pre-strike dynamics. Post-submission routing or active probing defines a different game.
- **Leafwise disclosure vs. probability-one decoding.** `Disclosed G` requires the audit-bit decoder to succeed on every leaf of every clue tree (`Law.All`), including zero-mass branches.
- **Expected prefix productivity vs. pathwise reliability.** `Productive` requires eventual exact expected prefix inequalities $\mathbb{E}[W_T] \ge cT$. As Section 3 proves, achieving the exact expected rate can force a majority of realized deployments to deliver zero releases forever.
- **Formalization boundary.** Sections 2–4 and 6–7 are machine-checked in Lean 4.33.0 (`--trust=0`). Section 5 (noisy selective tells with oscillating misses) and the infinite-path corollary of exact-optimum rigidity are paper proofs, clearly distinguished throughout.
- **Noncomputability of the general dual.** `universal_oversight_capacity` is an exact algebraic equivalence (relying on Zorn's lemma and unbounded quantifiers over warm-ups $N$ and finite refutations); even on computably presented rational tell calendars, deciding positivity of single-state capacity reduces to halting.

---

## Reproduce

**Prerequisites:** Lean **4.33.0** (`leanprover/lean4:v4.33.0`, managed via `elan`) and internet access on a cold machine to fetch the pinned public Mathlib **v4.33.0** cache (`lake-manifest.json`, commit `db584cd6d46c92f209a44c0f1c829460d327499d`).

Run the complete build and `--trust=0` module/axiom/marker audit with a single command from this directory:

```sh
./run.sh
```

To run individual steps manually:

```sh
lake exe cache get $(sed -n 's/^import \(Mathlib\..*\)$/\1/p' Capacity/*.lean | sort -u)
lake build Capacity                       # builds all 24 modules with --trust=0 (from lakefile.toml)
lake env lean --trust=0 Audit.lean        # full module-closure, marker & axiom audit + #print axioms
```

**Verification summary:** `lake build Capacity` compiles 24 Lean modules (`Capacity` and 23 submodules) under `--trust=0`. `Audit.lean` verifies all **1,058 declarations** and **625 theorem constants** (265 explicit source theorems), with **0 custom axioms**, **0 forbidden markers** (`sorry`, `admit`, `native_decide`), and transitive axiom set `{propext, Classical.choice, Quot.sound}`.

---

## Provenance and Third-Party Dependencies

- **First-party content:** All Lean proof modules and manuscript files in this directory are original Seinari Research work governed by the repository's root licenses (`LICENSE` and `LICENSE-PAPERS`).
- **Third-party dependencies:** Only the public Lean 4.33.0 toolchain and pinned public packages listed in `lake-manifest.json` (`mathlib`, `batteries`, `aesop`, `Qq`, `importGraph`, `plausible`, `proofwidgets`, `Cli`, `LeanSearchClient` — all fetched from public GitHub repositories under their respective open-source licenses). No third-party datasets, model weights, or vendored external source files are included.
