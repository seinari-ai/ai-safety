# Can a Random Label Explain Three Bits Better Than Any Label Recoverable From Two?

Standalone paper, Lean 4.33.0 formalization (`--trust=0`), and exact numerical verification for zero-redundancy obstructions and support-geometry prices separating stochastic and deterministic natural latents.

- **Manuscript:** [PAPER.pdf](PAPER.pdf) · [PAPER.tex](PAPER.tex) · [PAPER.md](PAPER.md)
- **Prior art and primary citations:** [LITERATURE.md](LITERATURE.md)
- **Lean entry point and audit:** [LatentWitness.lean](LatentWitness.lean) · [Audit.lean](Audit.lean) · [run.sh](run.sh)

## Overview and main results

Given a finite joint distribution $P$ on $X = (X_1, \dots, X_n)$ and a deletion budget $1 \le m < n$, write $X_{-D}$ for the coordinates surviving deletion of a subset $D$ of size $m$. For any finite auxiliary label $W$ jointly distributed with $X$, its conditional total correlation (separation error) is
$$\mathrm{TC}(X \mid W) = \sum_{i=1}^n H(X_i \mid W) - H(X \mid W).$$
Two notions of sharing cost govern how well observers seeing $X_{-D}$ agree on $W$:
- **Stochastic redundancy:** $r^m_{\mathrm{sto}}(Y) = \max_{|D|=m} I(Y; X_D \mid X_{-D})$, measuring how much extra information about $Y$ the missing coordinates provide.
- **Deterministic (reproduction) redundancy:** $r^m_{\mathrm{det}}(Z) = \max_{|D|=m} H(Z \mid X_{-D})$, measuring how much uncertainty about $Z$ remains given the surviving coordinates.

Let $R^m_{\mathrm{sto}}(\varepsilon) = \inf \{ r^m_{\mathrm{sto}}(Y) : \mathrm{TC}(X \mid Y) \le \varepsilon \}$ and $R^m_{\mathrm{det}}(\varepsilon) = \inf \{ r^m_{\mathrm{det}}(Z) : \mathrm{TC}(X \mid Z) \le \varepsilon \}$, where both infima range over all finite output alphabets and arbitrary randomized couplings. The conjecture posed in [MAIS #18](https://github.com/Math-for-AI-Safety/MAIS/issues/18) asks whether a constant $C = C(n,m) < \infty$, independent of the law and alphabet sizes, satisfies $R^m_{\mathrm{det}}(\varepsilon + C R^m_{\mathrm{sto}}(\varepsilon)) \le C R^m_{\mathrm{sto}}(\varepsilon)$ for all $\varepsilon \ge 0$. We prove:

1. **Five-state refutation at zero stochastic redundancy (Theorem A, Lean-mechanized).** For $n = 3, m = 1$, the five-string distribution $P(000) = 1/2$, $P(111) = 1/4$, $P(011) = P(101) = P(110) = 1/12$ admits a binary randomized label $W^*$ (reporting the component label $K$ except flipping $000 \mapsto B$ with probability $1/256$) with $r^1_{\mathrm{sto}}(W^*) = 0$, $\varepsilon^* = \mathrm{TC}(X \mid W^*) \approx 0.052270\text{ nats} < \mathrm{TC}(X \mid K) \approx 0.054615\text{ nats}$, and strictly positive deterministic infimum $R^1_{\mathrm{det}}(\varepsilon^*) > 0$ (quantitatively $R^1_{\mathrm{det}}(\varepsilon^*) > 10^{-5}\text{ nats}$). Every finite multiplier $C$ — even law-dependent — fails at $\varepsilon = \varepsilon^*$.
2. **Minimality, general deletion budgets, and equal zero-cost optima (Proposition 1).** Every finite law on at most four support atoms has visible connected components and a finite law-dependent price, making five atoms minimal. For every $1 \le m < n - 1$, an explicit $(m+3)$-atom binary law exhibits the same zero-redundancy refutation. Moreover, an eight-atom law shows that even equality of zero-cost optima ($\inf_{r_{\mathrm{sto}}=0} \mathrm{TC} = \inf_{r_{\mathrm{det}}=0} \mathrm{TC}$) does not imply a finite price.
3. **Exact law-dependent price via dilution, tensorization, and KL-convexity (Theorem B).** On any finite law $P$, the infimal multiplier $C(P)$ equals $\sup_Y (F - \mathrm{TC}(X \mid Y)) / r^m_{\mathrm{sto}}(Y)$, where $F = \min_{L=f(K)} \mathrm{TC}(X \mid L)$ over partitions of the Gács–Körner component label $K$. The price is invariant under independent repetition ($C(P^s) = C(P)$) and admits an auxiliary-free relative-entropy convexity characterization over probability laws on $\mathrm{supp}(P)$.
4. **Visible components, entropy expansion, and two-variable hypercontractivity ribbon (Theorem C).** When connected components are visible from single-site readouts, $C(P)$ is finite and governed by relative-entropy factorization $\alpha$: $C(P) \le (n-1)/\alpha$, and for $m = n-1$ with a nonsingleton component, $(n-1)/(n\alpha) - 1 \le C(P) \le (n-1)/\alpha - n$. For two variables ($n=2, m=1$), $C(P) = 1/(M-1) - 1$ exactly, where $M = \max\{\lambda+\mu : (\lambda,\mu) \in \bigcap_k R_k\}$ over component hypercontractivity ribbons; on the balanced binary bit-flip channel $B = A \oplus \mathrm{Bern}(p)$, $C = (1-2p)/p$.
5. **Quantitative cycle and small-noise asymptotics (Proposition 2).** On the $2N$-edge alternating cycle at fixed limiting gain $0 < d < \log 2$, $R_{\mathrm{det}}(d_N) = (\log 2)/N$ while $R_{\mathrm{sto}}(d_N) \sim A(d)/(8N^2)$, yielding a linear ratio $\sim (8\log 2 / A(d)) N$ ($\approx 4.29758 N$ at the cosine-witness gain $d \approx 0.064638$) and simultaneous price $C_N = 4N^2/\pi^2 + O(\log N)$. On the binary bit-flip source as $p \downarrow 0$ with $d_p \sim a p$, $R_{\mathrm{sto}}(d_p) \sim a p^2$ whereas $R_{\mathrm{det}}(d_p) \sim \min(a/\log 2, 1/2)\, p \log(1/p)$.

## Assumptions and limits

- **Finite discrete laws and finite auxiliaries:** All results concern finite discrete random variables $X = (X_1, \dots, X_n)$ and finite auxiliary labels $W$, with natural logarithms (nats). Continuous or infinite-alphabet extensions are outside scope.
- **Proportional slack versus combined error:** Our refutation governs the proportional-slack formulation of MAIS #18, where extra separation error is paid strictly in multiples of $R^m_{\mathrm{sto}}(\varepsilon)$. It does not contradict Benson's positive theorem bounding $\inf_Z[\mathrm{TC}(X\mid Z) + r^m_{\mathrm{det}}(Z)] \le C(n,m)\inf_Y[\mathrm{TC}(X\mid Y) + r^m_{\mathrm{sto}}(Y)]$, which allows paying with the baseline separation error $\varepsilon$ itself.
- **Formalization boundary:** Theorem A (the five-state counterexample, uniform positive deterministic lower bound over arbitrary finite couplings, and refutation for every constant $C \in \mathbb{R}$) is completely mechanized in Lean 4.33.0 under `--trust=0`. Propositions 1–2 and Theorems B–C are proved in the manuscript, with numerical checks reproduced by [verify_numbers.py](verify_numbers.py).

## Proof map

| Result | Source | Lean symbols | Status |
| :--- | :--- | :--- | :--- |
| Basic entropy & convexity lemmas | [LatentWitness.lean](LatentWitness.lean) | `k_nonneg`, `endpoints`, `merge`, `bin_merge`, `tc_nonneg`, `soft_nonneg` | Mechanized (`--trust=0`) |
| Five-state witness & exact integer gaps | [LatentWitness.lean](LatentWitness.lean) | `witness`, `witness_soft`, `budget`, `split_gap`, `const_gap` | Mechanized (`--trust=0`) |
| Single-column compactness & uniform bound | [LatentWitness.lean](LatentWitness.lean) | `heavy_pos`, `heavy_min`, `light_lb`, `uniform` | Mechanized (`--trust=0`) |
| Theorem A (zero-cost refutation for all $C$) | [LatentWitness.lean](LatentWitness.lean) | `five_state`, `refute` | Mechanized (`--trust=0`) |
| Quantitative lower bound $R_d(\varepsilon^*) > 10^{-5}$ | [PAPER.md](PAPER.md) §3.4 · [verify_numbers.py](verify_numbers.py) | — | Paper proof + exact high-precision check |
| Proposition 1 (minimality, general $m < n-1$, 8-atom law) | [PAPER.md](PAPER.md) §4 · [verify_numbers.py](verify_numbers.py) | — | Paper proof + check for $m=1\dots 5$ |
| Theorem B (dilution, tensorization, KL test) | [PAPER.md](PAPER.md) §5 | — | Paper proof |
| Theorem C (visible components, entropy expansion, ribbon) | [PAPER.md](PAPER.md) §6 | — | Paper proof |
| Proposition 2 (cycle quadrature & binary small-noise laws) | [PAPER.md](PAPER.md) §7 · [verify_numbers.py](verify_numbers.py) | — | Paper proof + quadrature check |

## Inputs and third-party provenance

- **Inputs:** No external datasets, pretrained model weights, or proprietary artifacts are required. All theorems are purely mathematical; all numerical checks in [verify_numbers.py](verify_numbers.py) use only the Python 3 standard library (`fractions`, `decimal`, `math`).
- **Software dependencies:** Lean 4 (`v4.33.0`, Apache-2.0) and Mathlib4 (`v4.33.0`, Apache-2.0) with public upstream transitive dependencies pinned by commit SHA in [lake-manifest.json](lake-manifest.json).

## Reproducing all checks

Prerequisites: [Elan](https://lean-lang.org/install/) (which installs the pinned toolchain `leanprover/lean4:v4.33.0`), Git, and Python 3. From this directory:

```sh
./run.sh
```

`run.sh` fetches the pinned Mathlib cache if `.lake/packages` is absent, builds `Seinari.Audit` and `LatentWitness` with `moreLeanArgs = ["--trust=0"]`, runs `Audit.lean` under `--trust=0` verifying that every declaration in `LatentWitness` uses only `[propext, Classical.choice, Quot.sound]`, and executes `python3 verify_numbers.py`.
