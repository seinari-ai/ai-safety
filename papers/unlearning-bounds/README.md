# Recovering an Edited Task: Adaptive Observations and Certified Neural Fine-Tuning

**Seinari Research · December 2026**

[Paper (PDF)](PAPER.pdf) · [Paper (Markdown)](PAPER.md) · [Paper (LaTeX)](PAPER.tex) · [Proof map](PROOF_NOTE.md) · [Related work](LITERATURE.md) · [Digits experiment](RESULTS.md) · [Lean root](Unlearning.lean) · [Axiom audit](Audit.lean)

## Main Theorems and Results

1. **Linear-release and arbitrary-message baselines (§§1, 3).** For uniform linear tasks $Hx=(C,A)$ and $Ux=(C,B)$ over $\mathbb F_q$ with $s=\dim C$, $d=\dim A$, $c=\min(s,e)$, $F=d+c$, and release constraint $|U(S)|\le q^e$ per fiber, arbitrary transcripts of total support $q^n$ and per-utility support $q^m$ achieve minimax conditional success $q^{-\max(0,F-n,d-m)}$, attained simultaneously for all budgets by a deterministic idempotent projection. For linear releases $R$, exact recovery requires and suffices at $n\ge \dim H(\ker R)$ and $m\ge \dim H(\ker R\cap\ker U)$.
2. **Theorem A — Private-coordinate elimination (§2).** Under arbitrary (possibly nonlinear) releases and adaptive linear queries ($n$ total, $m$ premium outside the row space of $U$), with $r=\min(n,m,d)$, the worst-cell minimax conditional success is exactly $q^{r-d}G(n-r,m-r)$. On each product cell $D\times\mathbb F_q^d$, the exact optimal count of joint successes is $q^r W(D,n-r,m-r)$, eliminating all $d$ private dimensions from cell search and $r$ levels from the residual query tree even when protocols adaptively mix private and residual forms.
3. **Theorem B and binary adaptive separation (§§2.1–2.2).** For $q=5,e=1$, the residual envelope $G(n-r,m-r)$ equals $1$ ($s=0$ or $n-r\ge 2$), $1/5$ ($s\ge 1, n-r=0$), and $3/4$ ($s\ge 2, n-r=1$), attained on four points exhausting the projective line over $\mathbb F_5$ while five equal-mass distinct points guarantee at least $4/5$. Over $\mathbb F_2$, adaptive queries always achieve $G(k,p)=1$ at $k\ge \min(s,e+2)$, whereas fixed query banks can fail with $2e-3$ questions ($e\ge 5$) and at $e=3$ three adaptive questions suffice where three fixed questions fail for $s\ge 4$.
4. **Theorems C–D — Certified neural fine-tuning and posterior reachable score (§4).** For two-layer ReLU SGD on squared loss with a shared step size, projecting first-layer updates into preactivation/Gram space commutes exactly with weight updates; propagating closed rate intervals encloses every legal logit trajectory and upper/lower bounds top-1 target and retain hit counts (Theorem C), and couples surviving boxes with posterior world counts (Theorem D).
5. **Hidden-checkpoint imitation on UCI Digits (§5).** After a common relabeling edit on a 2,400-parameter two-layer ReLU Digits classifier (target hits $45/46 \to 0/46$, retain $383/404 \to 362/404$) and four labeled minibatches, we certify a nested chain of 25 reference behaviors. Under a retention constraint of $378/404$ across all 23 alternative batch orders and all constant rates in $[0,1/16]$, directed integer interval covers (2,320 boxes) prove no admissible student exceeds 41 target hits while explicit witnesses match the first 20 masks. With $(n,m)=(2,1)$ adaptive linear metadata queries:
   - Whole-mask recovery: unrestricted decoding recovers **20/25** and world-informed training recovers **20/25**, while the sharp joint optimum is **15/25**.
   - Bitwise agreement: adapting the second question raises the sharp trained optimum from **1,109 to 1,122 of 1,150** (compared to 1,137 free adaptive and 1,135 world-informed trained).

## Proof Map

| Component | Formalized in Lean 4 | Paper / Python |
|---|---|---|
| Linear-release rank region & baselines (§§1, 3) | `Unlearning/{Identification,Mixed,Information,Entropy,Frontier,TwoPrice}.lean` | Cell-mass averaging, early-stop padding |
| Theorem A: mixed adaptive protocols & elimination (§2) | `Unlearning/{Protocols,Envelope}.lean` (`Mixed.ask`, `Mixed.run`, `Mixed.eliminate`, `Mixed.product`, `Tree.compress`, `Tree.expand`) | Basis recoding, nonproduct slicing, minimax assembly |
| Theorem B & binary separation (§§2.1–2.2) | `Unlearning/Envelope.lean` (`collision`, `anchored`), `Unlearning/Checks.lean` (planar maxima) | Weighted decoding, 8-state tie, binary second-moment proof |
| Theorems C–D & diagonal gates (§4, Appendix) | `Unlearning/Recovery.lean` (commutation, interval arithmetic, trajectory induction, `joint`), `Unlearning/{Dynamics,Checks}.lean` | Squared-loss gradient derivation, schedule covers, polynomial root partition |
| UCI Digits certificate & imitation game (§§4.3, 5) | — | `experiment.py` (directed int64 enclosures, witnesses, 23-order cover, finite DP) |

See [`PROOF_NOTE.md`](PROOF_NOTE.md) for full details.

## Reproduce

### Prerequisites

- **Lean 4.33.0** via `elan` (pinned in [`lean-toolchain`](lean-toolchain); public Mathlib `v4.33.0` and transitive dependencies pinned in [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json)).
- **Python 3.10+** with `numpy` and `scikit-learn` (see [`requirements.txt`](requirements.txt)). Reference run: CPython 3.14.4, NumPy 2.5.4, scikit-learn 1.7.2.

### One-command verification

From this directory:

```sh
./run.sh
```

`./run.sh` fetches public Mathlib `.olean` cache entries for imported modules if absent, builds `Unlearning` and `Seinari` under `--trust=0` (configured in `lakefile.toml`), runs `lake env lean --trust=0 -j 2 Audit.lean`, and executes `OPENBLAS_NUM_THREADS=1 python3 -B experiment.py`.

Expected Lean audit output (verified with zero `sorry`, `admit`, `native_decide`, or custom axioms):

```text
Unlearning: 12 modules, 398 declarations, 216 theorems; axioms [Quot.sound, Classical.choice, propext]
```

## Third-Party Data and Dependencies

- **Lean 4 & Mathlib4 (`v4.33.0`):** Apache License 2.0, fetched at pinned Git commits via `lake-manifest.json` from `leanprover-community`.
- **UCI Optical Recognition of Handwritten Digits (`sklearn.datasets.load_digits`):** 1,797 $8\times 8$ grayscale images bundled with `scikit-learn` (BSD-3-Clause; original NIST/UCI Digits dataset by E. Alpaydin and C. Kaynak, CC BY 4.0 at the UCI ML Repository). Loaded at runtime from `scikit-learn`; no raw dataset files are redistributed in this directory.
- **NumPy / scikit-learn:** BSD-3-Clause.

## Limitations and Scope

- §§1–3 assume uniform finite-field linear tasks and specified linear or bounded-support observation alphabets; they do not establish distributional dataset deletion or population excess risk.
- Theorem C and the Digits calibration cover a two-layer ReLU network with squared loss, a specific relabeling edit, four fixed minibatches, and shared constant rates in $[0,1/16]$ (plus narrow local time-varying sensitivity bands and single time-varying/reversed-order witnesses); extrapolating to deep transformers, Adam/momentum, RMU, or TAR requires modeling and enclosing those actual update maps.
- In §5, the 25-world prior, linear metadata interface, and index ordering are constructed rather than empirically sampled: the indexing deliberately aligns the five neurally infeasible masks with the fifth common point $(0,4)$ so the feasible subproduct exposes the four-point obstruction, making $15/25$ an extremal separation rather than a typical-case estimate for arbitrary experiment logs.
- Directed integer interval arithmetic, bisection covers, and finite decision-tree evaluation in `experiment.py` run outside the Lean kernel (with explicit overflow and grid-exhaustion assertions).
