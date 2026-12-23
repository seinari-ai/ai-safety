# Convex report dimension at additive Bayes regret ε

How many real coordinates must a convex loss learn if every limiting decision may lose up to ε in expected reward? The decoder is unrestricted. We require a strict conditional surrogate gap to every decision outside the budget, for each law on the full finite simplex.

[Proofs and formulas](PROOF_NOTE.md) · [Prior work](LITERATURE.md) · [Lean imports](Approx.lean)

- **General law.** Marked convex hulls and forbidden choices characterize the minimum exactly. A pair of finite polyhedral tests locates the first drop from contrast rank within a factor of two. [Law](Approx/Law.lean) · [Projection](Approx/Projection.lean)
- **Mean reciprocal rank.** Fixed positive regret gives polynomial dimension. Inverse-polynomial regret gives superpolynomial, subexponential dimension. At $\epsilon=1/n$, the upper bound is $2^{O(\sqrt n)}$. The first coordinate disappears at $\Theta(3^{-n}n^{-5/2})$. [Growth](Approx/Rates.lean) · [Sketch](Approx/PrefixSketch.lean) · [Persistence](Approx/ChainPeak.lean) · [Deletion](Approx/ChainCut.lean)
- **Mean average precision.** Fixed $0<\epsilon<1/8$ gives linear dimension, down from quadratic. The first drop occurs at $\Theta((1+\log n)/n^{3/2})$. [Growth](Approx/APUpper.lean) · [Persistence](Approx/APRadius.lean) · [Deletion](Approx/MAPDrop.lean)
- **Classification and ranking.** We give the full multiclass staircase, the first top-$k$ breakpoint $1/(n-1)$ for every $1\le k<n$, every open step for rejection and first-drop bounds for raw discounted gain. [Classification](Approx/Small.lean) · [Slates](Approx/Tilt.lean) · [Rejection](Approx/Shift.lean) · [Discounts](Approx/Discount.lean)

## Replay

Use Lean 4.33.0 with the [convex report](../06-convex-surrogate-complexity/README.md) and [target](../04-convex-surrogate-targets/README.md) source trees alongside this project from the repository root (after `lake exe cache get`). From this directory:

```sh
lake build Approx && lake env lean --trust=0 05-convex-surrogate-approx/Audit.lean
```

[Lake](../lakefile.toml) builds each project library with `--trust=0`. The [audit](Audit.lean) checks the transitive axioms of every declaration in all three local import roots. [Replay and scope](PROOF_NOTE.md#replay-and-scope) records the counts.

