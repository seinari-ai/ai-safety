# Three outcomes are necessary and sufficient for a failure on an arbitrary family

Let $C$ be the middle-thirds Cantor set. Write $d(x)=\operatorname{dist}(x,C)$, $h(x)=1+d(x)$. Use the following **fixed** compact, nonconvex family:

$$p(x,y)=\tfrac1{12}(4+x,4+y,4-x-y),\qquad 0\le x\le 1,\quad y=\pm h(x).$$

Both graphs are continuous. All masses are positive, and the midpoint of the two laws at $x=0$ is absent. Fix *any* subset $S\subseteq C$. Report $x$ together with a bit indicating the upper graph over $S$; everywhere else report $(x,0)$. Thus the two laws in a column share a report except over $S$.

**Theorem.** Every wrong move is irreversible and every countable restriction is elicitable. The following three conditions are equivalent:

1. A sequence of weak losses covers every wrong move.
2. A single loss elicits the property.
3. $S$ is countable.

Taking $S=C$ gives failure with a Borel report map. Two outcomes always satisfy the cancellation equivalence, even for arbitrary subfamilies, by [the line classification](Universal/Line.lean). [Lean: `Three.shape`, `Three.inside`, `Three.irreversible`, `Three.cover_iff`, `Three.elicit_iff`, `Three.failure`](Universal/Three.lean).

## Exposing a split

We maximize scores. Every real loss row gives an affine score $ax+by+e$ and conversely. The usual tangents $2ux-u^2$ expose all errors in the first coordinate. For $u\in S$, the hinge $|x-u|$ has an affine winning row $u-x$ on the left and $x-u$ on the right. At $u$ assign the top and bottom reports the rows $y-1$ and $-y-1$. These tie the hinge at their own points and lose against each other by 2 at the opposite points. Everywhere both rows are at most $d(x)\le |x-u|$. These menus are therefore weakly truthful and suffice for individual exposure. The countable-restriction conclusion follows by restriction and countable cancellation.

If $S$ is countable these menus form a countable cover. Their coefficients all have absolute value at most 2, giving outcome losses of absolute value at most 26 on occupied reports. A sum with positive summable weights is strictly truthful. [Lean: `peak_le`, `peak_eq`, `honest`, `distinguish`, `small`](Universal/Plane.lean) and [`Three.cost`, `Three.sufficient`](Universal/Three.lean).

## One weak menu can expose at most countably many splits

For a weakly truthful menu write $a_\pm(x),b_\pm(x)$ for the two slopes of the row winning at $(x,\pm h(x))$. Set

$$A(x)=a_+(x)+a_-(x),\qquad B(x)=b_+(x)-b_-(x).$$

The two within-column comparisons give $B\ge0$, strictly positive whenever the top beats the bottom strictly. Also $B(x)d(x)=0$: outside $S$ the reports coincide, and on $S$ the depth vanishes. Compare $x$ with $t$ along the upper graph in both directions, then along the lower graph in both directions. Adding cancels the four intercepts and gives

$$(A(t)-A(x))(t-x)\ \ge\ B(x)d(t)+B(t)d(x).$$

Thus $A$ is nondecreasing. For any $x\in C$ and integer $n\ge0$, take a remaining length-$3^{-n}$ interval containing $x$ and its midpoint $t$. Then $|t-x|\le3^{-n}$ and the open middle third gives $d(t)\ge 3^{-n}/6$. Consequently if $B(x)>0$, arbitrarily close points satisfy $|A(t)-A(x)|\ge B(x)/6$. Each exposed split forces a discontinuity of the monotone function $A$. There are at most countably many such points, so a countable cover requires countable $S$. [Lean: `hole`, `many`](Universal/Holes.lean), [`Honest.cross` through `Honest.countable`](Universal/Plane.lean).
