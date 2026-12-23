# Three steps from countable tests to a single loss

Use the [transfer notation](README.md#three-tests). A weak loss has nonnegative transfer on every wrong move between occupied reports. Say that it **exposes** a move if the transfer there is positive. There are four statements about one property:

* **G.** A single loss elicits it.
* **S.** A sequence of weak losses exposes every wrong move, possibly at different indices.
* **I.** Each wrong move has some weak loss exposing it.
* **C.** Each countable restriction has an eliciting loss.

Then $G\Rightarrow S\Rightarrow I\Rightarrow C$. Repeat a strict loss for the first implication; pick an exposing index for the second. For the third, restrict the witnesses to the countable family and invoke [countable cancellation](prereqs/Countable.lean). The last step allows different restrictions to use different losses. Here is the full distinction:

| Example | G | S | I | C |
|---|:---:|:---:|:---:|:---:|
| [Nonatomic mass, all Borel laws on the line](Universal/Atoms.lean) | − | − | − | + |
| [Two graphs, every Cantor point split](PLANE.md) | − | − | + | + |
| [Convex body, split outside a countable dense set](CYLINDER.md) | − | − | + | + |
| [Same body, split on that countable dense set](CYLINDER.md) | − | + | + | + |
| [Entire closed nine-outcome simplex](BOUNDARY.md) | − | + | + | + |

The first obstruction concerns laws, the second concerns comparisons, and the third concerns the sizes of the loss rows. These distinctions matter even if every individual integral is finite.

## 1. From C to I: keep track of the row space

For a countable $Q\subseteq P$, the eligible row space $V_Q$ can be larger than $V_P$. In addition, the set of comparison constraints shrinks. Both changes appear in [`localCancellation`](Universal/Space.lean). In a setting where every measurable bounded function is eligible, the change in constraints alone can defeat this step.

Indeed, let $a(p)$ denote the probability outside the positive point atoms of a Borel law on the line. On $Q$, take $A$ to be the union of the positive point atoms of its members. This is countable. For every $p\in Q$ one has $a(p)=p(A^c)$ since the extra points removed are $p$-null. The square loss against $\mathbf 1_{A^c}$ elicits $a$ there. In the full family, truth at $\delta_y$ gives $g_0(y)\le g_r(y)$ for every occupied $r$ and every $y$. Integration against a diffuse law gives the opposite of the strict inequality needed against report zero. Even a weak loss must tie on this comparison. See [`Atoms.common`, `event`, `tie`, `all_real`](Universal/Atoms.lean).

For a positive criterion suppose countably many laws determine integrability of measurable rows, and the arrays of eligible rows on the occupied reports have a second-countable topology making every expected row continuous. Each violation of weak truthfulness defines an open set of arrays. Their union is covered by countably many of these sets. Take the endpoint laws of those comparisons, the integrability tests, and the two laws in a prescribed wrong move. A loss eliciting on this countable set supplies eligible rows on $P$ and avoids every selected violation. Thus it is weak on $P$ and strict on the prescribed move. See [`detect`](Universal/Countable.lean). The [relative-face argument](README.md#why-whole-cells-matter) works even when the occupied report set prevents this product-space argument.

## 2. From I to S: cover comparisons

Second countability as above also gives this step: pull the topology back to the weak losses. Each move defines a nonempty open set of exposing losses. A countable dense subset meets them all. See [`cover_active`](Universal/Countable.lean).

For the entire finite simplex one can instead put the topology on the **pairs of laws**. For a weak loss $g$ subtract the truthful price at each vertex from every report to make each occupied row nonnegative. Let $V(p)=\min_r p\cdot g_r$ over occupied reports. Given distinct labels at $p,q$, expose a move from one of them against the label at $m=(p+q)/2$ that differs from its own. Then

$$V(p)+V(q)<2V(m).$$

On each fixed support stratum $V$ is continuous: nearby laws dominate $(1-\epsilon)$ times the original law for a lower bound, and evaluation at the original minimizing row gives an upper bound. The midpoint support is the union of the two supports. Thus the gap persists on an open neighborhood in the pair of strata. There the row truthful at either endpoint must lose strictly at the other: otherwise that row would attain both minima and force equality at the midpoint. Second countability on each pair of strata and the finite number of supports give S. The same argument uses finite mixtures of countably many generators in [`Generated.cover`](Universal/Cover.lean); see [`closed_cover`](Universal/Closed.lean) for its simplex specialization.

## 3. From S to G: sum the rows

Fix a covering sequence $g^n$ and write $M_{i,n}=\int |g^n_r|\,dp$ for $i=(p,r)$, $r$ occupied. There are strictly positive weights $w_n$ making $\sum_n w_n M_{i,n}$ finite for each $i$ iff there are countably many bounds $B^k$ such that each profile $M_{i,\bullet}$ lies below one $B^k$ coordinatewise. In one direction use $B^k_n=k/w_n$. In the other take

$$w_n=\frac{2^{-n}}{1+\max_{0\le k\le n}|B^k_n|}.$$

For a profile bounded by $B^k$, its weighted tail starting at $k$ is bounded by a geometric series. Sum the measurable rows pointwise, assigning zero where the series diverges. For each law, absolute convergence holds almost everywhere by Tonelli, and expectation commutes with summation. Each wrong transfer is a sum of nonnegative terms including a positive one. Unoccupied reports can then be priced one unit above a fixed occupied row. For the converse existence statement, a single strict loss yields the constant sequence. See [`weights_iff`, `sum_row`, `series_iff`](Universal/Series.lean).

On the full finite simplex, after subtracting the vertex prices as in step 2, it suffices to test the profiles at vertices: every other absolute risk is their finite convex combination. The criterion asks for **some** cover with these bounds. The [nine-outcome construction](BOUNDARY.md) proves failure for **every** cover, by deriving a contradiction from the existence of any strict loss. See [`closed_iff`, `closed_obstruction`](Universal/Closed.lean).
