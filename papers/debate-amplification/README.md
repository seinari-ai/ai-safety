# How Much Must an Honest Advocate Know About a Fallible Judge?

Standalone publication package for **Seinari Research** (December 2026).

- [Full paper (PDF)](PAPER.pdf) · [LaTeX source](PAPER.tex) · [Markdown edition](PAPER.md)
- [Verified literature review](LITERATURE.md)
- [Lean 4 entry point](Debate.lean) · [Axiom audit](Audit.lean) · [One-command verifier](run.sh)

## Main Results

We study finite-budget debate between an honest advocate defending the true label and an unrestricted opponent before a publicly randomized verifier with access to a conditionally noisy judge whose persistent blind spots may remain hidden. Both labels occur, intact answers satisfy conditional accuracy $p \in (1/2, 1)$ at every public history, and the worst case ranges over all response laws permitted by these conditional bounds.

1. **Exact communication threshold at the testing optimum (`Debate.Dispute.kw_iff`, `kw_full`, `KW.fibre`).** For any positive odd check budget $k = 2j+1$ and observation map $v$ restricting the honest speaker's messages, the verifier attains the ideal two-world testing error $R_k$ if and only if $m \ge k + C_v$, where $m$ counts received bits (speech, inspection replies, and explicit draws) and $C_v$ is the deterministic Karchmer--Wigderson relation depth of outputting a single question that works for every compatible hidden completion on the remaining rectangle. A near-optimal packing bound (`Debate.Dispute.Packing.tradeoff`) controls risk strictly below $R_{k-1}$.
2. **Three exact one-check regimes on a single document task (`Debate.Witness.comparison`, `informed_odd`, `strict_odd`).** On a document with $2^d$ addresses ($d \ge 1$), four editions per address, one unknown globally damaged edition, and intact conditional accuracy $p = 8/9$, at the common budget of $k = 1$ check and $m = d + 3$ received bits, the exact minimax classification errors are:
   - **$1/2$** in silence (even at arbitrary transcript budgets),
   - **$1/3$** when the honest advocate knows the semantic document and marked address (even with unbounded semantic speech), and
   - **$1/9$** when the honest advocate also knows the judge's damaged edition (with $m \ge k + d + 2$ sharp for every positive odd $k$ and $p \in (1/2, 1)$).
   Without map knowledge, semantic speech misses the ideal testing curve $R_k$ at every positive odd horizon. In a four-question single-address control at $p = 5/8$, the entire gain from $1/2$ to $3/8$ at $m = 3$ disappears when the honest advocate loses the fault map (`Debate.Spot.label_control`, `control_odd`, `honest_help`).
3. **Informed risk region, selective decisions, and sampling (`Debate.Dispute.reduction`, `selective`, `Witness.review_gap`, `Single.sharp`).** With finitely many worlds, full information, and $m \ge 2\lceil\log_2 |W|\rceil + k$, an entire multi-world decision risk region reduces to ideal pair games with interval repair (`Pair.repair`). For selective decision with referral charge $c = 1/4$, $k = 2$, and $p = 3/4$, agreement-dependent review achieves exact risk $5/32$, strictly below $1/4$ for any fixed mixture of two-vote majority and immediate referral.
4. **Persistent faults and moving-menu amplification (`Debate.Fault.union_iff`, `distance_iff`, `Block.amplification_iff`, `Menu.moving_iff`, `Parity.finite_opportunity`).** Arbitrarily small error over finite worlds is equivalent to $p > 1/2$ and cross-label fault separation $\Delta(x,y) \not\subseteq A \cup B$ for all admissible fault sets $A \in F(x), B \in F(y)$ (which for size budgets $t(x)$ becomes $|\Delta(x,y)| > t(x) + t(y)$). For time-varying menus of finite blocks, amplification holds if and only if some finite prefix forces every surviving opposing pair to have divergent cumulative affinity energy $\sum_t (1 - \rho_t(x,y)) = \infty$. A parity countergame shows that pair-by-pair zero affinity is insufficient when pairs compete for one-time perfect inspections.

## Assumptions and Scope

- The model is an information-theoretic minimax model: the honest side follows a prescribed deterministic function of its observation and public history, offline lookup in the public candidate specification is free, and intact entries satisfy conditional accuracy in $[p, 1]$ after every public history (stronger than marginal accuracy).
- Received-bit budgets $m$ count bits received by the verifier (speech, inspection replies, and explicit coin draws); randomized choice of verifier actions, outgoing requests, and computation are uncharged.
- Computational efficiency, equilibrium learning dynamics, and empirical verification of conditional reliability for human or model judges lie outside the formal model.

## Proof Map

All Lean 4 sources live under [Debate/](Debate/) and are imported by [Debate.lean](Debate.lean):

| Area | Modules | Key Entry Points |
|---|---|---|
| Public games & minimax prices | `Game`, `Channel`, `Value`, `Exact` | `Arena.meets_iff`, `Arena.price_iff`, `Dispute.complete` |
| Binary testing & access | `Vote`, `Trial`, `Access`, `Dialogue` | `Limited.lower`, `Trial.score_risk`, `Dispute.sharp` |
| Communication & KW relation | `KW`, `Capacity`, `Star`, `Gate`, `Commitment` | `Dispute.kw_iff`, `KW.fibre`, `KW.cover`, `Packing.tradeoff`, `Search.kw`, `Tree.minimax` |
| Partial information & witness | `Partial`, `Witness` | `Can.one_lower`, `Spot.label_control`, `Witness.comparison`, `informed_odd`, `strict_odd`, `review_gap` |
| Pair risk & referral tariffs | `Costs`, `Referral`, `Examples` | `Pair.repair`, `Dispute.reduction`, `selective`, `selective_value` |
| Uniform sampling | `Spot`, `Uniform` | `Spot.tests`, `Spot.review`, `Single.project`, `Single.sharp` |
| Fault separation & attenuation | `Distance`, `Bias`, `Boundary`, `Threshold` | `Fault.union_iff`, `distance_iff`, `one_fault`, `Judge.emits_iff`, `obstruction`, `stationary_iff` |
| Time-varying schedules | `Signal`, `Amplification`, `Energy`, `Frontier`, `Faults` | `Block.focus`, `amortize`, `converse`, `amplification_iff`, `Menu.moving_iff` |
| Countergames | `Countergames`, `Dependence` | `Parity.finite_opportunity`, `Spot.moving_spot`, `Echo.exact`, `Dispute.certainty` |

## Reproducible Verification

### Prerequisites

- **Lean 4.33.0** (`lean-toolchain`: `leanprover/lean4:v4.33.0`), installed via [elan](https://github.com/leanprover/elan).
- Public **Mathlib v4.33.0** (pinned in [lake-manifest.json](lake-manifest.json) at commit `db584cd6d46c92f209a44c0f1c829460d327499d`, together with its pinned public dependencies).

### One-Command Replay

```sh
./run.sh
```

`run.sh` performs:
1. A source integrity check verifying zero `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or custom `axiom` declarations across `Debate.lean` and `Debate/*.lean`.
2. Automatic download of the pinned public Mathlib cache via `lake exe cache get` if `.lake/packages/mathlib` is not already present.
3. Full compilation of the `Debate` library with `moreLeanArgs = ["--trust=0"]` (configured in [lakefile.toml](lakefile.toml)).
4. Full transitive axiom and postulate audit via `lake env lean --trust=0 Audit.lean`.

Verified output under Lean 4.33.0 (`--trust=0`):
- **32 library modules, 1,659 declarations, 936 theorem constants** (101 explicit `theorem` commands and 280 explicit `lemma` commands, plus generated auxiliaries).
- **Transitive axiom set:** `Quot.sound`, `Classical.choice`, `propext` (zero custom axioms, zero proof holes).

## Third-Party Provenance

- **Lean 4** (`v4.33.0`) and **Mathlib4** (`v4.33.0`, commit `db584cd6d46c92f209a44c0f1c829460d327499d`) and their transitive Lake packages (`batteries`, `aesop`, `Qq`, `importGraph`, `proofwidgets`, `plausible`, `LeanSearchClient`, `Cli`) are fetched at build time from their official public repositories under their respective open-source licenses (Apache-2.0).
- No third-party datasets, model weights, or external empirical artifacts are included or required.
- Repository root licenses govern first-party code and paper content.
