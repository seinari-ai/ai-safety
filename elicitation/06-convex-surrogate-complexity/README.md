# Minimum dimension of convex surrogates

How many real numbers must a convex loss predict to recover the right decision? We give exact geometric tests for any set of laws over a finite alphabet, including experiments that omit all hard ties. [Proofs and formulas](PROOF_NOTE.md) · [Prior work](LITERATURE.md) · [Lean imports](ConvexReports.lean)

## Results

- **General characterization.** For arbitrary convex report domains, mark one point with one height per outcome at each law. Lower faces of the resulting convex hulls give necessary and sufficient conditions for attained indirect elicitation and for calibration ([Marking](ConvexReports/Marking.lean)). For finite-valued losses on the entire report space, a dual test uses at most $d+1$ halfspaces per forbidden family per ball ([Atlas](ConvexReports/Atlas.lean)).
- **A maximal gap.** On a disconnected finite union of open boxes of strictly positive $K$-class laws with a uniform mode margin, identifiable elicitation costs one real via a Borel-measurable (discontinuous, non-oriented) identification function and a continuous nonnegative score. Both convex dimensions cost $K-1$. Every finite subexperiment admits a one-dimensional convex surrogate. The lower bound uses a law outside the promise ([Flats](ConvexReports/Flats.lean), [Patches](ConvexReports/Patches.lean), [scalar score](ConvexReports/Scalar.lean)).
- **Ranking.** With arbitrary joint binary relevance, both convex dimensions are $n-1$ for binary NDCG, $n+\binom n2-2$ for mean average precision and $2^n-n-1$ for mean reciprocal rank. At 10 items these are 9, 53 and 1,013 real coordinates. [Prefix theorem](ConvexReports/Ranking.lean) · [AP and DCG](ConvexReports/Precision.lean) · [first hit](ConvexReports/Hit.lean) · [excluding empty outcomes](ConvexReports/Erase.lean)
- **Structured prediction.** Reward exact agreement on overlapping groups of bits. For positive weights the exact cost is the count of distinct nonempty subsets of bits contained in at least one group, $\left|\left(\bigcup_{T\in\mathcal H} 2^T\right)\setminus\{\varnothing\}\right|$ ([Agreement](ConvexReports/Agreement.lean)).
- **Preference feedback.** On a fixed question graph with $n$ candidates and $c$ components, predicting the net-wins winner costs $n-c$, while Kemeny ranking costs one coordinate per edge. The difference holds even for arbitrarily small permitted biases ([Feedback](ConvexReports/Feedback.lean), [Borda](ConvexReports/Borda.lean), [Kemeny](ConvexReports/Kemeny.lean)).
- **Rejection.** At cost $1/2$, three coordinates suffice for every finite alphabet, improving the 2026 upper bound of four. At least two coordinates are necessary for three or more labels ([Half](ConvexReports/Half.lean)). The formula gives a nonnegative polyhedral loss, an explicit link and a linear conditional regret bound with constant one ([Reject](ConvexReports/Reject.lean), [Gap](ConvexReports/Gap.lean)).
- **Expected shortfall.** On any class of integrable laws with a common strict upper bound on oriented shortfall, two coordinates suffice, with squared value error at most twice the excess risk. This covers common bounded intervals in the 2021 conjecture ([Shortfall](ConvexReports/Shortfall.lean)).

## Reproduce

From this directory with the project toolchain from the repository root (after `lake exe cache get`):

```sh
lake build ConvexReports && lake env lean --trust=0 06-convex-surrogate-complexity/Audit.lean
```

[Lake](../lakefile.toml) specifies `--trust=0` for the library. Lean 4.33.0 compiled 39 project modules. The [audit](Audit.lean) counted 1,118 declarations including 704 theorems, with transitive axioms `Quot.sound`, `Classical.choice`, `propext`. `Exact` means an attained and calibrated convex construction on the full space and matching lower bounds against either criterion on any convex report domain. For the real-valued shortfall target we use estimation error rather than a gap for exact equality. The dimensions measure coordinates, not decoding time or sample size.
