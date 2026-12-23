# Polynomial-Time Exact Bayes–Nash Equilibria in Bayesian Simple Security Games: A Machine-Checked Proof

**Seinari Research** · December 2026

## Abstract

In a simultaneous Bayesian simple security game, a defender allocates $r$ identical defensive resources across $m$ targets while an attacker, after privately observing one of $k$ types drawn from a known rational prior, chooses a single target to attack. Unlike general two-player normal-form games—where Stackelberg commitment is polynomial-time computable and Nash equilibrium is PPAD-complete—this structured setting reverses the landscape: optimal Stackelberg mixed strategies are NP-hard, and Conitzer (2015; `arXiv:2610.08796`, 2026) asked whether an exact Bayes–Nash equilibrium can be computed in polynomial time. Shiva Kintali resolved the rational bit-complexity question in pen-and-paper manuscripts in November 2026, establishing deterministic $\tilde{O}(L^{7/2})$ and $\tilde{O}(L^4)$ algorithms, a Las Vegas $\tilde{O}(L^{10/3})$ algorithm, and a simplified $L^{O(1)}$ proof.

We present the first complete, machine-checked resolution of Google DeepMind's `formal-conjectures` statement `Arxiv.«2610.08796».exists_isPolyTime_bayesNash` in Lean 4 (`v4.35.0`), verified end-to-end under `--trust=0` and replayed through `leanchecker` across 44 modules (5,138 lines, 772 theorems) using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The formal proof constructs a single deterministic multi-stack Turing machine (`TM2ComputableInPolyTime`) operating directly on canonical `BitstringEncoding` bitstrings and proves polynomial bit time uniformly across all valid and invalid rational inputs, including boundary budgets $r \in \{0, m\}$, vanishing payoff differences, negative payoffs, and zero-prior attacker types.

Our algorithm introduces four structural simplifications tailored to formal verification: (i) a doubly regularized market ($y_j = \operatorname{clip}_{[0,1]}(A(g_j u_j - t)) + u_j/A$ and attacker slopes $b_{ij} + 1/A$) that eliminates degenerate boundary and flat-payoff cases; (ii) a nested overloaded-cut comparison across geometric scales $d_h = (A^4)^h d$ that certifies menu quality without uniqueness assumptions and cancels the regularizing load terms identically across adjacent thresholds; (iii) witness-free binary power-of-two menu refinement paired with monotonicity-free threshold bisection; and (iv) a self-contained division-free Faddeev–LeVerrier recurrence for $j!\,[X^j]\operatorname{adj}(I + X C C^\top)$ that performs exact rational linear correction on rank-deficient tight systems without formalizing a general linear programming solver. We prove polynomiality rather than a tight exponent, output marginal coverages matching `formal-conjectures`, and explicitly distinguish the remaining open exact-real RAM formulation (`EconCSLib`), whose complexity is measured in scalar count rather than rational bit length.

---

## 1. Introduction

Security games model strategic resource allocation between a defender who protects a subset of $r \le m$ targets and an attacker who selects a target to attack (Kiekintveld et al., 2009). In the Bayesian simultaneous model posed by Conitzer at the Fall 2015 Simons Institute program and published as `arXiv:2610.08796` (Conitzer, 2026), the attacker privately observes a type $\theta \in \{1, \dots, k\}$ drawn from a known prior $\pi$, payoffs depend on the attacked target and whether it is covered, defender payoffs are independent of the attacker type, coverage weakly helps the defender ($u^0_1(t) \le u^1_1(t)$), and coverage weakly harms every attacker type ($u^1_2(\theta, t) \le u^0_2(\theta, t)$).

Although the expanded normal form has $\binom{m}{r}$ pure defender strategies and $m^k$ pure attacker contingent plans, the game is specified concisely by $O(km)$ numbers. In general two-player normal-form games, computing an optimal Stackelberg mixed strategy reduces to linear programming (Conitzer and Sandholm, 2006; von Stengel and Zamir, 2010), whereas computing a Nash equilibrium is PPAD-complete (Daskalakis, Goldberg, and Papadimitriou, 2009; Chen, Deng, and Teng, 2009). In Bayesian simple security games the situation inverts: optimal Stackelberg commitment is NP-hard (Conitzer, 2026; cf. Paruchuri et al., 2008; Korzhyk, Conitzer, and Parr, 2010), while Bayes–Nash equilibria admit compact marginal characterizations and, in a non-Bayesian multi-attacker-resource variant, polynomial-time computation (Korzhyk, Conitzer, and Parr, 2011).

### 1.1 Priority and Contributions

Mathematical priority for settling the rational polynomial-time question belongs to Shiva Kintali, who released three pen-and-paper manuscripts in November 2026: a deterministic $\tilde{O}(L^{7/2})$ bit-operation algorithm (Kintali, 2026a), a deterministic $\tilde{O}(L^4)$ and Las Vegas $\tilde{O}(L^{10/3})$ pair (Kintali, 2026b), and a simplified deterministic $L^{O(1)}$ proof (Kintali, 2026c). His framework introduced the key paradigm of solving a finite allocation market over a small quote menu guided by blocking bids against a full-market reference, followed by exact linear-system recovery from a high-precision approximate profile.

Our contribution is the first complete, machine-checked proof of the rational polynomial-time theorem in Lean 4, matching Google DeepMind's `formal-conjectures` target `Arxiv.«2610.08796».exists_isPolyTime_bayesNash` byte-for-byte without importing the conjecture file, compiled all the way to Mathlib's multi-stack Turing machine model (`TM2ComputableInPolyTime`) on canonical bitstrings.

| Dimension | Kintali (Nov 20–24, 2026) | This work (`BSG`, Lean 4.35.0) | `EconCSLib` (2026) |
|---|---|---|---|
| **Status** | First pen-and-paper proofs | First machine-checked proof (`--trust=0`, `leanchecker`) | Open |
| **Input & model** | Explicit rational input ($L$ bits), word/bit operations | Explicit rational `BitstringEncoding`, Mathlib `TM2ComputableInPolyTime` | Arbitrary real inputs, `ExactRealController` real RAM |
| **Time bound** | $\tilde{O}(L^{7/2})$, $\tilde{O}(L^4)$, $\tilde{O}(L^{10/3})$ LV, $L^{O(1)}$ | Polynomial in input bit length (`IsPolyTime`); exponent unoptimized | Polynomial in scalar count $3 + k + 2m + 2km$ |
| **Defender output** | Sparse rational lottery ($\le m$ pure defenses) | Rational marginals $x \in [0, 1]^m$, $\sum_j x_j = r$ | Explicit sparse real pure-defense lottery |
| **Core tools** | Quota sweep, blocking bids, LP/determinant recovery | Regularized market, shifted-price cuts, binary menu refinement, Faddeev–LeVerrier recovery | Unresolved |

### 1.2 Overview of the Proof Architecture

1. **Regularized market and finite-menu auction (Section 3).** At scalar defender threshold $t$ and perturbation parameter $A \ge 16$, we define site coverage $x_j = \operatorname{clip}_{[0,1]}(A(g_j u_j - t))$, posted price $y_j = x_j + u_j/A$, and regularized buyer ask $\operatorname{ask}_{ij}(y) = -u^0_{ij} + (b_{ij} + 1/A)y$. Both price and ask are strictly increasing even when $g_j = 0$ or $b_{ij} = 0$, giving an explicit piecewise-linear quota inverse $\operatorname{quota}(A, t, g_j, y)$. A finite menu of price levels clears in at most $k + 2|\text{bids}|$ path/cycle augmentations with all flow denominators dividing a fixed input denominator product.
2. **Shifted-price cut comparison and binary menu refinement (Section 4).** Comparing a trial assignment against an unconstructed fine-grid reference across nested overloaded cuts $S_h$ at geometric scales $d_h = (A^4)^h d$ proves that any failing menu test exposes one of $K = m(m+1)$ fixed shifted witnesses inside an open gap above a reported probe. Offering all power-of-two increments of each probe reduces a bit-distance potential strictly at every failed round, terminating in at most $K \cdot \operatorname{size}(3N)$ rounds without ever constructing the full grid or knowing the witnesses.
3. **Monotonicity-free threshold bisection (Section 5).** Binary search over the uniform threshold grid $t_k = k/(AD) - 1 \in [-1, A]$ locates consecutive indices $(k, k+1)$ with opposite budget signs without assuming monotonicity of the approximate oracle. Summing the one-sided cut inequality across all $m$ targets cancels the regularizing load sum $\sum_j u_j/A = 1/A$ identically, bounding total coverage overshoot by $m/A^2 \le 1/A$ and producing a $2^{-B}$-approximate profile.
4. **Division-free Faddeev–LeVerrier exact rational recovery (Section 6).** Filtering a game-determined candidate list of linear inequalities at tolerance $2^{-B}$ preserves all equilibrium disjunctions. Across $n+1$ geometric slack scales, the pigeonhole principle yields an empty open interval separating tight rows from loose rows. Turning tight rows into equations $Cx = b$ with cleared integer coefficients and setting $M = C C^\top$, the division-free trace recurrence $B_0 = I$, $B_{j+1} = \operatorname{tr}(MB_j)I - (j+1)MB_j$ computes $j!\,[X^j]\operatorname{adj}(I + XM)$ in exact integer arithmetic. At the first index annihilating $M$, integrality forces the obstruction $B_j(b - Cx)$ to vanish identically, and the previous iterate provides a bounded rational correction preserving every loose inequality—even when $C$ is rank-deficient.
5. **Uniform multi-stack Turing-machine compilation (Section 7).** Every algorithmic subroutine is proved polynomial-time in the `Groundwork.PolyT` fragment calculus (adapted from Anthropic's `formal-math` library) using binary representations for large parameters ($A, F, D, N, 2^B$) and explicitly proved polynomial unary loop counters. Canonical codecs compile the solver to `TM2ComputableInPolyTime` on `BitstringEncoding`.

---

## 2. Problem Formulation and Main Theorem

We adopt the exact formal specification of Google DeepMind's `formal-conjectures` repository (`BSG/Game.lean`, lines 1–112, identical to upstream `FormalConjectures/Arxiv/2610.08796/BayesianSecurityGames.lean` at commit `3d02c2c4`).

### 2.1 Game Input, Validity, and Equilibrium Predicate

A payoff pair is $\mathrm{PayoffPair} := \mathbb{Q} \times \mathbb{Q}$, listing the uncovered payoff first and the covered payoff second. An explicitly tabulated game instance is a triple

$$g = \bigl(r,\; [(v^0_j, v^1_j)]_{j=0}^{m-1},\; [(\pi_i,\; [(u^0_{ij}, u^1_{ij})]_{j=0}^{m-1})]_{i=0}^{k-1}\bigr) \in \mathrm{GameInput},$$

where $m = \mathrm{numTargets}(g)$, $k = \mathrm{numTypes}(g)$, $r = g.1$, $(v^0_j, v^1_j)$ is the defender's uncovered/covered payoff pair at target $j$, $\pi_i \in \mathbb{Q}$ is type $i$'s prior probability, and $(u^0_{ij}, u^1_{ij})$ is type $i$'s uncovered/covered payoff pair at target $j$.

A game $g \in \mathrm{GameInput}$ satisfies $\mathrm{Valid}(g)$ iff:
1. $m > 0$ and $r \le m$;
2. $\sum_{i=0}^{k-1} \pi_i = 1$ (forcing $k \ge 1$) and $\pi_i \ge 0$ for all $i$;
3. $v^0_j \le v^1_j$ for all targets $j \in \{0, \dots, m-1\}$;
4. each attacker type $i$ has a complete payoff table of length $m$ satisfying $u^1_{ij} \le u^0_{ij}$ for all $j$.

Define $g_j := v^1_j - v^0_j \ge 0$ and $b_{ij} := u^0_{ij} - u^1_{ij} \ge 0$. Zero differences ($g_j = 0$ or $b_{ij} = 0$), negative payoffs, boundary budgets ($r \in \{0, m\}$), and zero-prior types ($\pi_i = 0$) are all permitted.

An equilibrium profile $e = (x, p) \in \mathrm{EquilibriumOutput} := \mathrm{List}\,\mathbb{Q} \times \mathrm{List}(\mathrm{List}\,\mathbb{Q})$ specifies defender coverage marginals $x = (x_0, \dots, x_{m-1})$ and per-type attack distributions $p_i = (p_{i,0}, \dots, p_{i,m-1})$. With $U_i(j; x) := (1 - x_j)u^0_{ij} + x_j u^1_{ij} = u^0_{ij} - b_{ij} x_j$ and $P_j(p) := (\sum_{i=0}^{k-1} \pi_i p_{ij}) g_j$, $\mathrm{IsBayesNash}(g, e)$ holds iff:
- $|x| = m$, $|p| = k$, $\sum_{j=0}^{m-1} x_j = r$, and $0 \le x_j \le 1$ for all $j$;
- $|p_i| = m$, $\sum_{j=0}^{m-1} p_{ij} = 1$, and $p_{ij} \ge 0$ for all $i, j$;
- $p_{ij} > 0 \implies U_i(s; x) \le U_i(j; x)$ for all $i, j, s$ (including $\pi_i = 0$);
- $x_j > 0 \land x_s < 1 \implies P_s(p) \le P_j(p)$ for all $j, s$.

By the Birkhoff–von Neumann / interval-splitting equivalence for unit-schedule security games (Korzhyk, Conitzer, and Parr, 2010; Letchford and Conitzer, 2013), every rational vector $x \in [0, 1]^m$ summing to $r$ is the marginal coverage vector of a rational lottery over at most $m$ pure $r$-target allocations, computable in polynomial bit time.

### 2.2 Bit-Complexity Model and Main Theorem

In `FormalConjecturesForMathlib.Computability.Complexity`, `IsPolyTime f` is `Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)` under canonical `BitstringEncoding`: natural numbers in binary (`Nat.bits`), integers as $(z.\mathrm{toNat}, (-z).\mathrm{toNat})$, rationals as reduced pairs $(q.\mathrm{num}, q.\mathrm{den})$, and products/lists via self-delimiting bit framing.

**Theorem 1** (`BSG/Solution.lean`, `exists_isPolyTime_bayesNash`). *There exists a deterministic polynomial-time computable function $\mathrm{solve} : \mathrm{GameInput} \to \mathrm{EquilibriumOutput}$ satisfying $\mathrm{IsPolyTime}(\mathrm{solve})$ such that for every valid game $g \in \mathrm{GameInput}$, $\mathrm{IsBayesNash}(g, \mathrm{solve}(g))$ holds.*

The proof composes `BSG.uniform_solver` (`BSG/Solver.lean`) with `Groundwork.PolyT.bsg_machine` (`BSG/BitMachine.lean`).

---

## 3. Regularized Market and Finite-Menu Clearing

Throughout the search stages, we work with joint attack masses $q_{ij} \ge 0$ satisfying $\sum_{j=0}^{m-1} q_{ij} = \pi_i$ (`Assignment g q` in `BSG/Transport.lean`), with target load $u_j(q) := \sum_{i=0}^{k-1} q_{ij}$ satisfying $\sum_j u_j(q) = 1$ and $0 \le u_j(q) \le 1$.

### 3.1 Doubly Regularized Prices and Quota Inversion

For parameter $A > 0$ and scalar defender threshold $t \in \mathbb{Q}$ (`BSG/Market.lean`):

$$\operatorname{clip}(z) := \min(1, \max(0, z)), \qquad x_j(t, u) := \operatorname{clip}\bigl(A(g_j u - t)\bigr),$$
$$y_j(t, u) := x_j(t, u) + A^{-1} u, \qquad \operatorname{ask}_{ij}(y) := -u^0_{ij} + (b_{ij} + A^{-1}) y.$$

Write $\mathrm{cov}_j(q) := x_j(t, u_j(q))$ and $\mathrm{quote}_j(q) := y_j(t, u_j(q))$. A pair $(g, A)$ is *tame* (`Tame g A`) if $\mathrm{Valid}(g)$, $16 \le A$, $m \le A$, $g_j \le A$, and $b_{ij} + A^{-1} \le A$. Under tameness, every ask slope lies in $[A^{-1}, A]$, yielding (`Tame.ask_upper`, `Tame.ask_lower`):
- $x \le y + d \; (d \ge 0) \implies \operatorname{ask}_{ij}(x) \le \operatorname{ask}_{ij}(y) + Ad$,
- $y + d < x \; (d \ge 0) \implies \operatorname{ask}_{ij}(y) + A^{-1}d < \operatorname{ask}_{ij}(x)$.

The strictly increasing price map $u \mapsto y_j(t, u)$ admits the exact closed-form piecewise-linear inverse (`quota` in `BSG/Market.lean`):

$$\operatorname{quota}(A, t, g_j, y) := \max\!\left(0,\; \max\!\left(\frac{y - 1}{A^{-1}},\; \min\!\left(\frac{y}{A^{-1}},\; \frac{y + At}{A g_j + A^{-1}}\right)\right)\right).$$

**Lemma 1** (`BSG/Market.lean`). *For $A > 0$, $g_j \ge 0$, and $u \ge 0$, $y_j(t, u) < y \iff u < \operatorname{quota}(A, t, g_j, y)$ (`price_lt_quota`), and for $u > 0$, $y_j(t, u) \le y \iff u \le \operatorname{quota}(A, t, g_j, y)$ (`price_le_quota`). Under `Tame g A`, every assignment satisfies $0 \le \mathrm{quote}_j(q) \le 1 + A^{-1} < 2$, so $1 < \operatorname{quota}(A, t, g_j, 2)$ (`price_full`).*

### 3.2 Finite-Menu Auction Clearing

Given a finite list of posted prices $Y \subset \mathbb{Q}$ with $2 \in Y$, `MenuQuery.instanceOf` constructs a finite auction with $k$ buyers (demands $\pi_i$), $m$ sites, and bids $(i, j, \operatorname{ask}_{ij}(y), \operatorname{quota}(A, t, g_j, y))$. Any clearing assignment (`Clears` in `BSG/AuctionSpec.lean`) satisfies the posted-price inequality (`Posted`, `MenuQuery.posted_of_clears`):

$$q_{ij} > 0 \;\land\; y \in Y \;\land\; \mathrm{quote}_s(q) < y \implies \operatorname{ask}_{ij}(\mathrm{quote}_j(q)) \le \operatorname{ask}_{is}(y).$$

**Theorem 2** (`BSG/Auction.lean`, `exists_auction`). *There exists a deterministic polynomial-time algorithm $\mathrm{auction} \in \mathrm{PolyT}$ mapping every valid finite auction input $a$ ($k$ buyers, $m$ sites, $B_{\mathrm{bids}}$ bids) to a clearing assignment $q = \mathrm{auction}(a)$.*

*Proof outline.* Maintain a per-bid flow $f$ satisfying `Good a f` (`BSG/AuctionState.lean`): $f_b \ge 0$, buyer spending $\le \pi_i$, every positive-flow bid is quota-feasible and cheapest among strictly available bids for its buyer, and every $f_b.\mathrm{den}$ divides $\mathrm{denoms}(a) := \prod_i \pi_i.\mathrm{den} \cdot \prod_b \operatorname{quota}(b).\mathrm{den}$. From an underfilled buyer $i_0$, follow minimum-cost strictly available forward arcs and tight occupied reverse arcs (`BSG/AuctionWalk.lean`, `BSG/AuctionPath.lean`) to find either an open augmenting path or a directed cycle, and augment by the maximum feasible rational step $\delta > 0$ (`BSG/AuctionStep.lean`). Denominators remain divisors of $\mathrm{denoms}(a)$, uniformly bounding intermediate bit lengths (`Good.size`). The three finite sets `short` (underfilled buyers), `available` (strictly available bids), and `live` (available or positive-flow bids) shrink monotonically on every step, and the bottleneck achieving $\delta$ strictly removes an element from one of them (`BSG/AuctionProgress.lean`, `Moving.shrink`), terminating in at most $k + 2 B_{\mathrm{bids}}$ steps (`finish`).

---

## 4. Shifted-Price Cut Comparison and Binary Menu Refinement

An assignment $q$ *responds* with tolerance $e$ at threshold $t$ (`Responds g A t q e`) if $q_{ij} > 0 \implies \operatorname{ask}_{ij}(\mathrm{quote}_j(t, q)) \le \operatorname{ask}_{is}(\mathrm{quote}_s(t, q)) + e$ for all $i, j, s$.

### 4.1 Nested Overloaded Cuts

**Lemma 2** (`BSG/Transport.lean`). *Let $q, r$ be assignments for $g$.*
1. *(`Assignment.cross`) If $S \neq \varnothing$ and $u_j(r) < u_j(q)$ for all $j \in S$, there exist $i$, $j \in S$, $s \notin S$ with $q_{ij} > 0$ and $r_{is} > 0$.*
2. *(`Assignment.cut`) If $S_0 \supseteq S_1 \supseteq \cdots \supseteq S_m$ satisfy (a) $u_j(r) < u_j(q)$ for $j \in S_h$, and (b) $j \in S_{h+1} \land q_{ij} > 0 \land r_{is} > 0 \implies s \in S_h$ for all $h < m$, then $S_m = \varnothing$.*

Define $d_h := \mathrm{scale}(A, d, h) := (A^4)^h d$ and $\mathrm{Shift}(g, A, t, s, q, r, e)$: $q_{ij} > 0 \land \mathrm{quote}_k(t, q) \le \mathrm{quote}_k(s, r) + e \implies \operatorname{ask}_{ij}(\mathrm{quote}_j(t, q)) \le \operatorname{ask}_{ik}(\mathrm{quote}_k(s, r)) + 2Ae$.

**Theorem 3** (`BSG/Response.lean`). *Let $q, r$ be assignments for a tame pair $(g, A)$, $d \ge 0$, $A(s - t) \le d$, and $\mathrm{Responds}(g, A, s, r, Ad)$.*
1. *(`Assignment.compare`) If $\mathrm{Shift}(g, A, t, s, q, r, d_h)$ holds for all $0 \le h < m$, then $\mathrm{quote}_j(t, q) \le \mathrm{quote}_j(s, r) + d_m$ for all $j$.*
2. *(`Assignment.reverse_bound`) At $s = t$, if $\mathrm{quote}_j(t, q) \le \mathrm{quote}_j(t, r) + e$ ($e \ge 0$) for all $j$, then $\mathrm{quote}_j(t, r) \le \mathrm{quote}_j(t, q) + 2 A^4 e$ for all $j$.*
3. *(`Assignment.responds`) If $s = t$ and $\mathrm{Shift}(g, A, t, t, q, r, d_h)$ holds for all $0 \le h \le m$, then $\mathrm{Responds}(g, A, t, q, 4 A^5 d_m)$.*

*Proof sketch.* (1) Set $S_h := \{k : \mathrm{quote}_k(s, r) + d_h < \mathrm{quote}_k(t, q)\}$. By `price_step`, $k \in S_h \implies u_k(r) < u_k(q)$. If $j \in S_{h+1}$, $q_{ij} > 0$, $r_{ik} > 0$, and $k \notin S_h$, then `Shift`, `Responds` for $r$, and the lower ask slope give $A^{-1} d_{h+1} < 3 A d_h$, contradicting $d_{h+1} = A^4 d_h$ and $A \ge 16$ (`step_width`). Lemma 2(2) forces $S_m = \varnothing$. (2) `mass_close` gives $u_k(q) \le u_k(r) + Ae$; total-load conservation $\sum_k u_k = 1$ and $m \le A$ yield $u_j(r) \le u_j(q) + A^2 e$, bounding coverage and load-price differences by $A^4 e$ each. (3) Combine (1), (2), `Shift` at $h = m$, and upper ask slope.

### 4.2 Reference Witnesses and Witness-Free Binary Menu Refinement

For grid resolution $N \ge 1$ and menu $M \subseteq \{0, \dots, 3N\}$, let $\mathrm{levels}(N, M) := 2 :: [y/N : y \in M]$ and $\mathrm{probes}(q) := [\lfloor \mathrm{quote}_j(t, q) \cdot N \rfloor]_{j=0}^{m-1}$ (`BSG/Grid.lean`). Let $r$ be the unconstructed clearing assignment of the full grid $\{0, \dots, 3N\}$ (satisfying $\mathrm{Responds}(g, A, t, r, A/N)$ by `Posted.full`), and define the $K := m(m+1)$ fixed witnesses $W := \{\lfloor (\mathrm{quote}_j(t, r) + d_h) N \rfloor + 1 : 0 \le h \le m,\; 0 \le j < m\}$ with $d_h = \mathrm{scale}(A, 1/N, h)$.

**Theorem 4** (`BSG/Grid.lean`, `grid_learnable`). *Under `Tame g A`, $N \ge 1$, $d_m \le 1$, and $4 A^5 d_m \le \eta$, if a menu $M \subseteq \{0, \dots, 3N\}$ yields a clearing assignment $q$ failing $\mathrm{Responds}(g, A, t, q, \eta)$, then some $w \in W$ ($w \le 3N$) and $z \in \mathrm{probes}(q)$ satisfy $\mathrm{Gap}(M, z, w)$ ($z < w$ and no $y \in M$ lies in $(z, w]$).*

**Theorem 5** (`BSG/Learn.lean`, `exists_learner`). *Starting from $M_0 = []$, running $K \cdot \operatorname{size}(N)$ rounds that prepend $\{\min(N, z + 2^i) : z \in \mathrm{probes}.\mathrm{take}\,K,\; 0 \le i < \operatorname{size}(N)\}$ upon each failed query finds a passing menu $M \subseteq \{0, \dots, N\}$ in polynomial time for every $(N, K)$-learnable query oracle.*

*Proof sketch.* Define $\operatorname{rank}(N, w, M) := \min(\{\operatorname{size}(N)\} \cup \{\operatorname{size}(w - y) : y \in M, y \le w\})$ and $\Phi(M) := \sum_{w \in W} \operatorname{rank}(N, w, M) \le K \cdot \operatorname{size}(N)$. On a failed query hitting $\mathrm{Gap}(M, z, w)$, $i := \operatorname{size}(w - z) - 1 < \operatorname{size}(N)$ satisfies $2^i \le w - z < 2^{i+1}$, so $z + 2^i \in \mathrm{offers}$ strictly drops $\operatorname{rank}(N, w, \cdot)$ while no other witness rank increases (`rank_drop`, `potential_drop`). Truncating probes to $K$ and clipping to $N$ keeps encoding size polynomially bounded even on invalid inputs (`refine_bound`). Together with `MenuQuery.test`, this yields the uniform threshold oracle `BSG.oracle` (`BSG/Solver.lean`).

---

## 5. Monotonicity-Free Threshold Bisection and Near-Equilibrium Profile

Let $L := \operatorname{len}(g)$ and let $B = \mathrm{bits}(g)$ be the target precision computed before search (`BSG/Precision.lean`):

$$A := 16 + (2\cdot 2^L + 3)\cdot 2^B + m, \qquad F := (A^4)^m, \qquad D := A^2 F, \qquad N := 4 A^5 F D, \qquad \delta := 1/D.$$

Then $(g, A)$ is accurate to $2^{-B}$ (`Precision.accurate`: tame, $A^{-1} \le 2^{-B}$, and $(b_{ij} + 3)A^{-1} \le 2^{-B}$), $\mathrm{scale}(A, \delta, m) = 1/A^2$, $A\delta \le A^{-1}$, and $4 A^5 \mathrm{scale}(A, 1/N, m) = \delta \le A\delta$. On the threshold grid $t_k := k/(AD) - 1$ for $0 \le k \le U := (A+1)AD$, we have $t_0 = -1$ ($\spent = m \ge r$), $t_U = A$ ($\spent = 0 \le r$), and $A(t_{k+1} - t_k) = \delta$.

**Lemma 3** (`BSG/Bisect.lean`, `Bisect.spec`, `Bisect.poly`). *For any $U > 0$ and Boolean predicate $p$, scanning power-of-two jumps $2^{\operatorname{size}(U)-1}, \dots, 2^0$ finds $k < U$ with $(k = 0 \lor p(k) = \mathrm{true})$ and $(k+1 = U \lor p(k+1) = \mathrm{false})$ in $\operatorname{size}(U)$ oracle calls without requiring monotonicity of $p$.*

**Theorem 6** (`BSG/Near.lean`, `BSG/Solver.lean`). *At the bisection pivot $k$ for $p(k) := \mathrm{decide}(r \le \spent(g, A, t_k, q_k))$:*
1. *(`Assignment.spent_step`) $\spent(g, A, t_k, q_k) \le \spent(g, A, t_{k+1}, q_{k+1}) + A^{-1}$, hence $r \le \spent(g, A, t_k, q_k) \le r + A^{-1}$.*
2. *(`Oracle.near`) Setting $x_j := \mathrm{cov}_j(t_k, q_k)$, the profile $e = (x, q_k)$ satisfies $\mathrm{Near}(g, e, 2^{-B})$.*

*Proof sketch.* Theorem 3(1) gives $\mathrm{quote}_j(t_k, q_k) \le \mathrm{quote}_j(t_{k+1}, q_{k+1}) + A^{-2}$ for all $j$. Summing over $j$ and using $\sum_j \mathrm{quote}_j(t, q) = \spent(g, A, t, q) + A^{-1}$ (`Assignment.price_sum`) cancels $A^{-1}$ identically, leaving $\spent(t_k) \le \spent(t_{k+1}) + m A^{-2} \le \spent(t_{k+1}) + A^{-1}$. Removing the attack perturbations uses $\operatorname{ask}_{ij}(\mathrm{quote}_j) = \mathrm{cost}_{ij}(x_j) + b_{ij}(A^{-1}u_j) + A^{-1}\mathrm{quote}_j$, bounding the deviation error by $(b_{is} + 3)A^{-1} \le 2^{-B}$ (`ask_bounds`, `Assignment.near`), while $x_j > 0 \land x_s < 1$ implies $g_s u_s - g_j u_j < A^{-1} \le 2^{-B}$ (`defender`).

---

## 6. Exact Rational Correction via Division-Free Faddeev–LeVerrier Recurrence

### 6.1 Game-Determined Candidate Linear System

Pack $e = (x, q)$ into $v = \mathrm{encode}(g, e) \in \mathbb{Q}^{m + km}$. `Profile.rows g` (`BSG/ProfileRows.lean`) enumerates all candidate linear inequalities depending only on $g$: total budget ($\pm\sum x_j \le \pm r$), coverage bounds and boundary locks ($0 \le x_j \le 1$, $x_j \le 0$, $-x_j \le -1$), pairwise defender gain comparisons ($g_s u_s - g_j u_j \le 0$), per-type mass conservation ($\pm\sum_j q_{ij} \le \pm\pi_i$), entry nonnegativity and zero locks ($-q_{ij} \le 0$, $q_{ij} \le 0$), and pairwise attacker cost comparisons ($b_{ij} x_j - b_{is} x_s \le u^0_{ij} - u^0_{is}$).

Set $B := (\operatorname{len}(\mathrm{rows}\; g) + 2)^7$ before search (`ProfilePoly.lean`), and filter `rows g` to the sublist $S_{\mathrm{sel}}$ satisfied up to $2^{-B}$. Because $\operatorname{len}(S_{\mathrm{sel}}) \le \operatorname{len}(\mathrm{rows}\; g)$ (`Profile.len_filter`), any exact solution to $S_{\mathrm{sel}}$ satisfies $\mathrm{Near}(g, \cdot, 0)$ (`Profile.near_zero`).

### 6.2 Pigeonhole Slack Gap and Division-Free Faddeev–LeVerrier Repair

For $n$ inequalities $rs$ in $d$ variables, let $L_0 := \operatorname{len}(rs) + 2$, $D_0 := 2^{L_0}$, and $r_i := 2^{-L_0^6 i}$ ($0 \le i \le n+1$).

**Lemma 4** (`BSG/Recover.lean`, `gap`). *For any $x \in \mathbb{Q}^d$, some $i \in \{0, \dots, n\}$ leaves $(r_{i+1}, r_i)$ free of all $n$ row slacks $\beta - a^\top x$.*

At gap index $i$ with $\delta := r_{i+1} \ge 2^{-L_0^7}$, rows with slack in $[-\delta, \delta]$ are tight and all others have slack $\ge r_i \ge D_0^{8(n+1)+8}\delta$. Clearing denominators of tight rows (and zeroing loose rows) yields integral $C \in \mathbb{Z}^{n \times d}$, $b \in \mathbb{Z}^n$ with $|C_{al}| \le D_0^2$ and residual $e = b - Cx$ satisfying $|e_a| \le D_0 \delta$. With $M := C C^\top \in \mathbb{Z}^{n \times n}$, define (`BSG/RecoverMatrix.lean`):

$$B_0 := I_n, \qquad B_{j+1} := \operatorname{tr}(M B_j) I_n - (j+1) M B_j.$$

**Lemma 5** (`BSG/RecoverMatrix.lean`). *For $P(X) = I_n + XM$ and $T_j = [X^j]\operatorname{adj}(P(X))$: (1) $\frac{d}{dX}\det P(X) = \operatorname{tr}(P'(X)\operatorname{adj}(P(X)))$ (`jacobi`); (2) $B_j = j!\, T_j$ (`block_eq`); (3) $B_{n+1} = 0$ (`block_end`), $B_j M = M B_j$ (`block_comm`), and $B_j$ is integral (`block_whole`).*

**Theorem 7** (`BSG/RecoverBounds.lean`, `BSG/Recover.lean`). *If $D_0 \ge 2$, $n+1 \le D_0$, $d \le D_0$, $|C_{al}| \le D_0^2$, $|e_a| \le D_0 \delta$, and $D_0^{8(n+1)+2}\delta < 1$, then some $j \in \{0, \dots, n\}$ gives $\Delta_j := \frac{j+1}{\operatorname{tr}(M B_j)} C^\top B_j e$ (or $\Delta_0 = 0$ if $M = 0$) satisfying $C \Delta_j = e$ and $\|\Delta_j\|_\infty \le D_0^{8(n+1)+6}\delta$ (`solve_near`). Scanning all $(n+1)^2$ pairs $(i, j)$ and returning the first feasible $y = x + \Delta$ exactly solves every $2^{-(\operatorname{len}(rs)+2)^7}$-approximate system in polynomial bit time (`exists_recovery`).*

*Proof sketch.* Entry bounds give $|(B_j)_{al}| \le D_0^{8j}$ and $\|B_j e\|_\infty \le D_0^{8(n+1)+2}\delta < 1$. Whenever $M B_j = 0$, $(B_j C)(B_j C)^\top = 0 \implies B_j C = 0$ (`gram_zero`, `block_kills`), so $B_j e = B_j b \in \mathbb{Z}^n$ has magnitude $< 1$ and must be $0$. At the smallest $j^*$ with $M B_{j^*} = 0$: if $j^* = 0$ then $e = 0$; if $j^* = j+1$, then $\operatorname{tr}(M B_j) \neq 0$ (`tr_ne`, else $B_{j+1} C = 0 \implies M B_j = 0$), so $|\operatorname{tr}(M B_j)| \ge 1$ by integrality, and $B_{j+1} e = 0$ rearranges to $C \Delta_j = e$ with $\|\Delta_j\|_\infty \le D_0^{8(n+1)+6}\delta$, preserving every loose row of slack $\ge r_i$.

### 6.3 Conditional Normalization and Zero-Prior Best Responses

From $\mathrm{Near}(g, e', 0)$, `Profile.normalize` (`BSG/ProfileExact.lean`) sets $p'_{ij} := q'_{ij} / \pi_i$ for $\pi_i > 0$ and places a unit point mass on a minimum-cost target $j^*(i)$ for $\pi_i = 0$. Since $\pi_i p'_{ij} = q'_{ij}$ for all $i, j$ (`prior_mul`), `Profile.nash` establishes $\mathrm{IsBayesNash}(g, \mathrm{normalize}(g, e'))$.

---

## 7. Uniform Multi-Stack Turing Machine Compilation

Every algorithmic subroutine is proved in `Groundwork.PolyT` (from Anthropic's `formal-math` `ToTuring` library, adapted to Lean 4.35.0 via `ToTuring.patch`). Large parameters ($A, F, D, N, 2^B$) are always binary (`BSG/RatSize.lean`, `BSG/RatGcd.lean`, `BSG/RatPoly.lean`), while every loop uses an explicitly proved polynomial `Unary` counter (Euclidean bit-length fuel, $k + 2B_{\mathrm{bids}}$, $K \cdot \operatorname{size}(3N)$, $\operatorname{size}(U)$, $(n+1)^2$). Explicit clipping ensures polynomial bit growth even on invalid `GameInput` instances. `BSG/BitIO.lean`, `BSG/BitCodec.lean`, and `BSG/BitMachine.lean` prove `encodeNat_bits : bitEncode n = Nat.bits n`, implement single-pass delimited list/pair parsing (`blocks`, `split`) and signed integer / reduced rational codecs, and compile via `Host.compileBits` to `TM2ComputableInPolyTime` with bound $C(c)\cdot(X+1)^c$ (`PolyT.bsg_machine`).

---

## 8. Limitations and Open Problems

1. **Exact-real RAM / strongly polynomial complexity (`EconCSLib`).** `EconCSLib`'s `BayesianSecurityGameExactRealRAMQuestion` asks for arbitrary real inputs, a fixed `ExactRealController` word/real RAM, runtime polynomial in `scalarCount` $= 3 + k + 2m + 2km$, and explicit sparse pure-defense lotteries. This remains open: our binary grid depth and denominator-clearing recovery depend on rational bit lengths.
2. **Tight bit-complexity exponent.** We prove `IsPolyTime` without optimizing the degree, whereas Kintali (2026a,b) achieves deterministic $\tilde{O}(L^{7/2})$ and $\tilde{O}(L^4)$ and Las Vegas $\tilde{O}(L^{10/3})$.
3. **Explicit sparse pure-defense lottery in Lean.** Matching `formal-conjectures`, our Lean output gives marginal coverages $x \in [0, 1]^m$ with $\sum_j x_j = r$; formalizing the polynomial-time Birkhoff–von Neumann / interval-splitting extraction into a lottery over at most $m$ pure $r$-target defenses is a modular future extension.
4. **Generalized security games.** Multi-target schedules and type-dependent defender payoffs lie outside Conitzer's simple security game model.

---

## 9. Machine-Checked Verification (Lean 4)

All results are machine-checked in Lean 4 (`v4.35.0`, matching pinned `google-deepmind/formal-conjectures@3d02c2c4` and `anthropics/formal-math@6bb031d7`). Executing `./run.sh` builds all 44 `BSG` modules (5,138 lines, 1,073 declarations, 772 theorems) with `--trust=0`, checks byte-for-byte identity against upstream `BayesianSecurityGames.lean` without importing it, verifies zero warnings and zero custom axioms across all `BSG.*` modules (transitive axioms: `[propext, Classical.choice, Quot.sound]`), and replays every `BSG` module through `leanchecker`.

| Paper Result | Lean Module(s) | Exact Lean Symbols |
|---|---|---|
| Theorem 1 | `BSG/Game.lean`, `BSG/Solver.lean`, `BSG/Solution.lean` | `Arxiv.«2610.08796».exists_isPolyTime_bayesNash`, `BSG.uniform_solver` |
| Lemma 1 | `BSG/Market.lean` | `price_lt_quota`, `price_le_quota`, `Tame.price_full` |
| Theorem 2 | `BSG/Auction*.lean` | `BSG.exists_auction`, `Auction.Good.size`, `Auction.Moving.shrink`, `Auction.finish` |
| Lemma 2 | `BSG/Transport.lean` | `Assignment.cross`, `Assignment.cut` |
| Theorem 3 | `BSG/Response.lean` | `Assignment.compare`, `Assignment.reverse_bound`, `Assignment.responds` |
| Theorem 4 | `BSG/Grid.lean`, `BSG/MenuQuery.lean` | `Posted.full`, `Posted.shift`, `BSG.grid_learnable`, `MenuQuery.run` |
| Theorem 5 | `BSG/LearnSpec.lean`, `BSG/Learn.lean` | `BSG.exists_learner`, `BSG.oracle` |
| Lemma 3 | `BSG/Bisect.lean` | `Bisect.spec`, `Bisect.poly` |
| Theorem 6 | `BSG/Precision.lean`, `BSG/Near.lean`, `BSG/Solver.lean` | `Precision.accurate`, `Assignment.spent_step`, `Assignment.near`, `Oracle.near` |
| Lemma 4 | `BSG/Recover.lean` | `Correction.gap`, `Correction.radius_gap` |
| Lemma 5 | `BSG/RecoverMatrix.lean` | `Correction.jacobi`, `Correction.block_eq`, `Correction.block_end`, `Correction.block_comm` |
| Theorem 7 | `BSG/Recover*.lean` | `Correction.solve_near`, `BSG.exists_recovery` |
| Profile repair | `BSG/Profile*.lean` | `Profile.near_zero`, `Profile.nash`, `BSG.profile_reduction` |
| TM2 bridge | `BSG/Rat*.lean`, `BSG/Bit{IO,Codec,Machine}.lean` | `BitCodec.encodeNat_bits`, `Host.compileBits`, `PolyT.bsg_machine` |

---

## References

- Anthropic (2026). `formal-math`: Machine-checked Lean 4 formalizations (`eth/proof/machines/ToTuring`, commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`). https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/eth/proof/machines/ToTuring
- Chen, X., Deng, X., and Teng, S.-H. (2009). Settling the complexity of computing two-player Nash equilibria. *Journal of the ACM*, 56(3):Article 14.
- Conitzer, V. (2026). Open problem: Computing Bayes–Nash equilibrium in simple security games. *arXiv:2610.08796* (v1 June 1, 2026; v2 November 21, 2026; originally Simons Institute Fall 2015). https://arxiv.org/abs/2610.08796
- Conitzer, V. and Sandholm, T. (2006). Computing the optimal strategy to commit to. In *Proceedings of the 7th ACM Conference on Electronic Commerce (EC)*, pp. 82–90.
- Daskalakis, C., Goldberg, P. W., and Papadimitriou, C. H. (2009). The complexity of computing a Nash equilibrium. *SIAM Journal on Computing*, 39(1):195–259.
- EconCSLib Contributors (2026). `EconCSLib/OpenProblem/New/BayesianSecurityGames/Problem.lean` (commit `343df1d29c8339bb51f633c035992c53131f04cf`). https://github.com/gametheoryinlean/EconCSLib/blob/343df1d29c8339bb51f633c035992c53131f04cf/EconCSLib/OpenProblem/New/BayesianSecurityGames/Problem.lean
- Etessami, K. and Yannakakis, M. (2010). On the complexity of Nash equilibria and other fixed points. *SIAM Journal on Computing*, 39(6):2531–2597.
- Google DeepMind (2026). `formal-conjectures`: `FormalConjectures/Arxiv/2610.08796/BayesianSecurityGames.lean` (commit `3d02c2c4c126f5d28a9d70ca5cda6fddc3779894`). https://github.com/google-deepmind/formal-conjectures/blob/3d02c2c4c126f5d28a9d70ca5cda6fddc3779894/FormalConjectures/Arxiv/2610.08796/BayesianSecurityGames.lean
- Kiekintveld, C., Jain, M., Tsai, J., Pita, J., Ordóñez, F., and Tambe, M. (2009). Computing optimal randomized resource allocations for massive security games. In *AAMAS 2009*, pp. 689–696.
- Kintali, S. (2026a). Exact equilibria in Bayesian simple security games in deterministic $\tilde{O}(L^{7/2})$ bit time. Manuscript, November 20, 2026. https://shivakintali.github.io/papers/SecurityGames7by2.pdf
- Kintali, S. (2026b). A polynomial time algorithm for computing exact equilibria in Bayesian simple security games. Manuscript, November 23, 2026. https://shivakintali.github.io/papers/SecurityGames.pdf
- Kintali, S. (2026c). A polynomial-time algorithm for exact equilibria in Bayesian simple security games. Manuscript, November 24, 2026. https://shivakintali.github.io/papers/SecurityGames-short.pdf
- Korzhyk, D., Conitzer, V., and Parr, R. (2010). Complexity of computing optimal Stackelberg strategies in security resource allocation games. In *AAAI 2010*, pp. 805–810.
- Korzhyk, D., Conitzer, V., and Parr, R. (2011). Security games with multiple attacker resources. In *IJCAI 2011*, pp. 273–279.
- Letchford, J. and Conitzer, V. (2013). Solving security games on graphs via marginal probabilities. In *AAAI 2013*, pp. 591–597. https://cdn.aaai.org/ojs/8688/8688-13-12216-1-2-20201228.pdf
- Paruchuri, P., Pearce, J. P., Marecki, J., Tambe, M., Ordóñez, F., and Kraus, S. (2008). Playing games for security: An efficient exact algorithm for solving Bayesian Stackelberg games. In *AAMAS 2008*, pp. 895–902. http://www.ifaamas.org/Proceedings/aamas08/proceedings/pdf/paper/AAMAS08_0057.pdf
- von Stengel, B. and Zamir, S. (2010). Leadership games with convex strategy sets. *Games and Economic Behavior*, 69(2):446–457.
- Xu, H. (2016). The mysteries of security games: Equilibrium computation becomes combinatorial algorithm design. In *ACM EC 2016*, pp. 497–514.
