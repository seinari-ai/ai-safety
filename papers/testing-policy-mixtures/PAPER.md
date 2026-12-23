# Testing Policy Mixtures: Sharp High-Confidence Sample Complexity

**Seinari Research** · December 2026

## Abstract

An auditor observes a deployed categorical policy $y \in \Delta(D)$ and $K \ge 1$ reference policies $P_1, \dots, P_K \in \Delta(D)$ over a finite action alphabet $D$ of size $d \ge 2$ at a single repeatable condition. All $K+1$ distributions are unknown; each query selects either the live policy or one reference policy and returns an independent draw from $D$. Given accuracy $\varepsilon \in (0, 1/4]$ and error tolerance $\delta \in (0, 1/4]$, the test must accept with probability at least $1-\delta$ if $y \in \operatorname{conv}\{P_1,\dots,P_K\}$ and reject with probability at least $1-\delta$ if every mixture of the references lies at total variation distance at least $\varepsilon$ from $y$. Letting $a = K \ln(1/\delta)$, we determine the exact minimax sample complexity up to universal constant factors:

$$J(K, d, \varepsilon, \delta) = \max\!\left(\frac{a}{\varepsilon^2},\;\frac{\sqrt{ad}}{\varepsilon^2},\;\frac{(a d^2)^{1/3}}{\varepsilon^{4/3}}\right).$$

Every valid randomized sequential audit—including unbounded-depth adaptive stopping rules—requires worst-case expected sample count at least $c \cdot J(K, d, \varepsilon, \delta)$ for a universal constant $c > 0$. Conversely, a fixed-depth bounded adaptive experiment of deterministic depth at most $10^{17} \cdot J(K, d, \varepsilon, \delta)$ solves the problem with two-sided error at most $\delta$. For a binary question ($d = 2$) at fixed accuracy and confidence, optimal sample complexity scales linearly in $K$, and adaptive stopping offers at most a constant-factor worst-case speedup over fixed-depth sampling. We also prove a multi-condition lower bound for finite condition sets $X$ and a matching reference-dense upper bound when $|X|\,d \le K$. Every theorem is machine-checked in Lean 4.33.0 under `--trust=0` across 149 modules (2,840 declarations, 2,020 theorems) using only standard axioms.

---

## 1. Introduction

Evaluating whether a deployed agent behaves consistently with a family of approved or reference policies is a core black-box auditing primitive. Suppose an auditor has access to $K$ reference policies $P_1, \dots, P_K$ (such as vetted models, baseline controllers, or known behavioral archetypes) together with a deployed policy $y$. Rather than matching any single reference, the deployed system may randomize over the reference pool, route queries stochastically across components, or otherwise implement a convex combination $\sum_{g=1}^K q_g P_g$ with unknown mixture weights $q \in \Delta_K$. Because the auditor does not know the action probabilities of either the live system or the references in advance, all $K+1$ policies must be interrogated by sampling.

How many total queries are needed to decide, with error probability at most $\delta$ on both sides, whether $y$ lies in the convex hull $\operatorname{conv}\{P_1,\dots,P_K\}$ or is $\varepsilon$-far in total variation from every such mixture? Even on a single repeatable prompt with a binary action space ($d=2$), the answer is not obvious a priori: an adaptive auditor could try to eliminate unpromising references early, allocate more samples to plausible candidates, and stop as soon as enough evidence accumulates.

In this paper we resolve the minimax query complexity simultaneously in all four parameters $(K, d, \varepsilon, \delta)$ across the entire high-confidence regime $\varepsilon \in (0, 1/4]$ and $\delta \in (0, 1/4]$. Setting $a = K \ln(1/\delta)$, the optimal worst-case sample complexity is characterized up to universal constant factors by

$$J(K, d, \varepsilon, \delta) = \max\!\left(\frac{a}{\varepsilon^2},\;\frac{\sqrt{ad}}{\varepsilon^2},\;\frac{(a d^2)^{1/3}}{\varepsilon^{4/3}}\right).$$

This characterization exhibits three qualitative phenomena:

1. **Linear scaling in $K$ for small alphabets.** Whenever $a \ge d$—in particular for every binary question ($d = 2$) with $K \ge 2$ and $\delta \le 1/4$—the first branch $K \ln(1/\delta)/\varepsilon^2$ dominates. Unlike testing equality of a collection of $K$ distributions (where the high-confidence linear term $\ln(1/\delta)/\varepsilon^2$ does not multiply by $K$; Diakonikolas et al., 2021), testing membership in the convex hull allows an adversary to hide a single matching reference among $K$ candidates, forcing $\Omega(K \ln(1/\delta)/\varepsilon^2)$ queries.
2. **Joint coupling of $K$ and $\ln(1/\delta)$ across all regimes.** Specializing to $K=1$ recovers the optimal high-probability closeness-testing rate of Diakonikolas et al. (2021). For general $K \ge 1$, the number of references enters exclusively through the product $a = K \ln(1/\delta)$ in all three branches: linear in $K$ when $a \ge d$, square-root in $K$ when $d\varepsilon^4 \le a < d$, and cube-root in $K$ when $a < d\varepsilon^4$.
3. **No asymptotic advantage from adaptive stopping.** Our lower bound holds for every randomized sequential audit that may choose the next channel adaptively and stop at an arbitrary (possibly unbounded) random stopping time, bounding only the worst-case *expected* sample count. Our upper bound is realized by a finite-depth adaptive experiment whose deterministic query count never exceeds $10^{17}\, J(K, d, \varepsilon, \delta)$. Thus adaptive stopping cannot reduce worst-case expected sample complexity by more than a universal constant factor.

The entire proof is formalized and machine-checked in Lean 4.33.0 under `--trust=0` with zero proof holes and no custom axioms.

---

## 2. Problem Formulation and Sequential Audit Model

Let $X$, $G$, and $D$ be finite types representing conditions (prompts), reference policy indices, and output symbols, respectively. Write $K = |G| \ge 1$ and $d = |D| \ge 2$. Let $\Delta(D) = \{p : D \to \mathbb{R} \mid \forall a,\, p(a) \ge 0,\; \sum_{a \in D} p(a) = 1\}$ denote the probability simplex on $D$, and similarly $\Delta(G)$ the simplex of mixture weights over $G$.

**Definition 1 (Channel family, mixture fit, and $\varepsilon$-separation).** A *policy instance* consists of reference distributions $P : G \to X \to D \to \mathbb{R}$ and a live distribution $y : X \to D \to \mathbb{R}$. Its combined channel map $\mathrm{law}_{P,y} : (X \times \mathrm{Option}\,G) \to D \to \mathbb{R}$ assigns $(x, \mathrm{none}) \mapsto y(x)$ (the live channel at condition $x$) and $(x, \mathrm{some}\,g) \mapsto P_g(x)$ (reference $g$ at condition $x$). The instance is:

- **Valid** (`Valid P y`) if $\mathrm{law}_{P,y}(c) \in \Delta(D)$ for every channel $c \in X \times \mathrm{Option}\,G$;
- **Consistent with a mixture** (`Fits P y`) if there exists $q \in \Delta(G)$ such that $\sum_{g \in G} q(g)\,P_g(x)(a) = y(x)(a)$ for all $x \in X$ and $a \in D$;
- **$\varepsilon$-Far from all mixtures** (`Far P y ε`) if for every $q \in \Delta(G)$ there exists $x \in X$ such that
  $$d_{\mathrm{TV}}\!\left(\sum_{g \in G} q(g)\,P_g(x),\; y(x)\right) := \frac{1}{2}\sum_{a \in D} \left|\sum_{g \in G} q(g)\,P_g(x)(a) - y(x)(a)\right| \ge \varepsilon.$$

When $|X| = 1$ (formalized as `[Subsingleton X]`), there is a single repeatable condition $x_0$, and the promise problem tests whether $y(x_0) \in \operatorname{conv}\{P_g(x_0) : g \in G\}$ versus $\inf_{q \in \Delta(G)} d_{\mathrm{TV}}(\sum_g q(g) P_g(x_0), y(x_0)) \ge \varepsilon$.

**Definition 2 (Bounded experiments and adaptively stopped audits).** Let $A = X \times \mathrm{Option}\,G$ be the channel set.

- A *deterministic depth-$k$ test* (`Test A D k`) is a finite decision tree of depth at most $k$: each leaf returns a Boolean decision (accept or reject), and each internal node queries a channel $c \in A$ and branches on the observed symbol $a \in D$. Under any valid channel law $w : A \to \Delta(D)$, a test $t$ induces an acceptance probability $\mathrm{win}_w(t) \in [0,1]$ and an expected number of queries $\mathrm{time}_w(t) \in [0, k]$.
- A *bounded randomized experiment* (`Experiment A D k`) is a finite-support probability distribution over `Test A D k` (allowing private randomness before or during execution). Its acceptance probability is $\mathrm{report}(e, w) = \mathbb{E}_{t \sim e}[\mathrm{win}_w(t)]$ and its expected query count is $\mathrm{calls}(e, w) = \mathbb{E}_{t \sim e}[\mathrm{time}_w(t)] \le k$.
- A *general sequential audit* (`Audit A D`) consists of a sequence of bounded experiments $e_j \in \mathrm{Experiment}\,A\,D\,k_j$ together with limit maps $\mathrm{accept}(w)$ and $\mathrm{expected}(w)$. It *converges* on $w$ (`e.Converges w`) if $\mathrm{report}(e_j, w) \to \mathrm{accept}(w)$ and $\mathrm{calls}(e_j, w) \to \mathrm{expected}(w)$ as $j \to \infty$. Every bounded experiment $e$ embeds as a constant sequence `bounded e` that converges trivially on all $w$.

Representing general adaptively stopped protocols as convergent limits of finite-depth randomized trees avoids measurability overhead while strictly capturing every stopping rule with finite expected stopping time (via depth-$j$ truncation).

**Definition 3 (Correctness and query scale).** An audit $e \in \mathrm{Audit}(X \times \mathrm{Option}\,G, D)$ *solves* the $(\varepsilon, \delta)$-mixture testing problem within expected budget $B$ (`Categorical.Solves e ε δ B`) if:

1. For every valid instance $(P, y)$ satisfying `Fits P y`, $e$ converges on $\mathrm{law}_{P,y}$, $\mathrm{expected}(\mathrm{law}_{P,y}) \le B$, and $\mathrm{accept}(\mathrm{law}_{P,y}) \ge 1 - \delta$.
2. For every valid instance $(P, y)$ satisfying `Far P y ε`, $e$ converges on $\mathrm{law}_{P,y}$, $\mathrm{expected}(\mathrm{law}_{P,y}) \le B$, and $\mathrm{accept}(\mathrm{law}_{P,y}) \le \delta$.

For $a, d, \varepsilon > 0$, define the query price (`TransportGame.Pool.priceL`):

$$\mathrm{priceL}(a, d, \varepsilon) := \max\!\left(\frac{a}{\varepsilon^2},\;\frac{\sqrt{ad}}{\varepsilon^2},\;\frac{(a d^2)^{1/3}}{\varepsilon^{4/3}}\right),$$

and write $J(K, d, \varepsilon, \delta) := \mathrm{priceL}(K \ln(1/\delta), d, \varepsilon)$.

---

## 3. Main Results

**Theorem A (Sharp one-condition minimax complexity; `TransportGame.Pool.OneRow.minimax`).** There exists a universal constant $c > 0$ such that for every finite nonempty reference set $G$ ($K = |G| \ge 1$), every finite alphabet $D$ with $|D| = d \ge 2$, every singleton condition type $X$, and all $\varepsilon \in (0, 1/4]$ and $\delta \in (0, 1/4]$, letting $J = \mathrm{priceL}(K \ln(1/\delta), d, \varepsilon)$:

1. *(Adaptively stopped lower bound.)* For every sequential audit $e \in \mathrm{Audit}(X \times \mathrm{Option}\,G, D)$ and every $B \in \mathbb{R}$, if `Categorical.Solves e ε δ B`, then $B \ge c \cdot J$.
2. *(Fixed-depth bounded upper bound.)* There exist an integer depth $k \le 10^{17} \cdot J$ and a bounded randomized experiment $e \in \mathrm{Experiment}(X \times \mathrm{Option}\,G, D, k)$ such that `Categorical.Solves (Categorical.bounded e) ε δ (10^17 * J)`.

**Theorem B (Explicit finite-depth compilation; `TransportGame.Pool.OneRow.capped`).** Let $|X| = 1$, $K = |G| \ge 1$, $d = |D| \ge 1$, $\varepsilon \in (0, 1/4]$, and $L \ge 1$. Define

$$\mathrm{load}(K, z) := 2048\bigl(16400\sqrt{K+2} + 1026\sqrt{K} + 120\sqrt{z} + 32\sqrt{Kz}\bigr),$$

and set $T := \lceil \mathrm{priceL}(\mathrm{load}(K, L+6)^2, d, \varepsilon) \rceil$. Then there exists a bounded randomized experiment $e \in \mathrm{Experiment}(X \times \mathrm{Option}\,G, D, 12T)$ satisfying `Categorical.Solves (Categorical.bounded e) ε (exp (-L)) (12 * T)`. Moreover, $12T \le 10^{17}\,\mathrm{priceL}(KL, d, \varepsilon)$ (`TransportPriceBound.fixed_price`).

### Three-regime scaling phase diagram

Writing $a = K \ln(1/\delta)$, the three terms in $J(K, d, \varepsilon, \delta)$ partition the parameter space into three contiguous regimes determined by $a/d$ and $\varepsilon \in (0, 1/4]$:

| Regime | Boundary condition | Dominant term in $J$ | Scaling in $K$ (fixed $d, \varepsilon, \delta$) |
|---|---|---|---|
| Small alphabet / dense | $a \ge d$ | $a/\varepsilon^2 = K\ln(1/\delta)/\varepsilon^2$ | Linear: $\Theta(K)$ |
| Moderate alphabet | $d\varepsilon^4 \le a < d$ | $\sqrt{ad}/\varepsilon^2 = \sqrt{Kd\ln(1/\delta)}/\varepsilon^2$ | Square-root: $\Theta(K^{1/2})$ |
| Large alphabet / sparse | $a < d\varepsilon^4$ | $(a d^2)^{1/3}/\varepsilon^{4/3} = (Kd^2\ln(1/\delta))^{1/3}/\varepsilon^{4/3}$ | Cube-root: $\Theta(K^{1/3})$ |

**Corollary (Binary policy mixture testing).** For a binary question ($d = 2$) with $\varepsilon \in (0, 1/4]$ and $\delta \in (0, 1/4]$, $\ln(1/\delta) \ge \ln 4 > 1.386$. Thus $a = K \ln(1/\delta) \ge 2 = d$ for every $K \ge 2$ (and $a \ge \frac{\ln 4}{2} d$ at $K = 1$), so the minimax query complexity is $\Theta(K \ln(1/\delta)/\varepsilon^2)$: linear in the number of reference policies $K$ at fixed accuracy and confidence.

### Multi-condition extensions

**Theorem C (Multi-condition lower bound and reference-dense upper bound).** Let $X$, $G$, and $D$ be finite nonempty types with $|D| = d \ge 2$, $K = |G| \ge 1$, and $\varepsilon \in (0, 1/4]$.

1. *(General multi-condition lower bound; `TransportGame.Pool.all_confidence_lower`.)* There exists a universal constant $c > 0$ such that for every $L \ge \ln 4$, every sequential audit $e \in \mathrm{Audit}(X \times \mathrm{Option}\,G, D)$ solving the $(\varepsilon, e^{-L})$-problem within expected budget $B$ satisfies
   $$B \ge c \left(|X| \cdot \mathrm{priceL}(L, d, \varepsilon) + \mathrm{priceL}(KL, d, \varepsilon)\right).$$
2. *(Reference-dense upper bound; `TransportGame.Pool.goal_dense`.)* Whenever $|X|\,d \le K$ and $L \ge 8$, setting $T := \lceil 2048 \cdot \mathrm{priceL}(KL, d, \varepsilon) \rceil$, there exists a bounded experiment $e \in \mathrm{Experiment}(X \times \mathrm{Option}\,G, D, T)$ satisfying `Categorical.Solves (bounded e) ε (exp (-L)) T`.

Determining the sharp multi-condition upper bound in the intermediate regime $|X| > 1$ with $K < |X|\,d$ remains open.

---

## 4. Lower Bound Proof Architecture

The adaptively stopped lower bound (`TransportGame.Pool.all_confidence_lower`) combines three ingredients:

1. **Sequential change-of-measure inequality (`Pure.ControlledBandit`).** For any binary-output channel audit `e : Audit A` converging on a null law $p : A \to (0,1)$ and a finite family of alternatives $q_i : A \to (0,1)$ with $\sum_i \mathrm{KL}(p(c) \| q_i(c)) \le \kappa$ on every channel $c \in A$, `Controlled.Bandit.lower` proves $|I| \cdot (1 - 2\delta)\ln((1-\delta)/\delta) \le e.\mathrm{expected}(p) \cdot \kappa$. The proof works by induction on finite tree depth (`Controlled.Samples.Below.bound`) and passes to the limit along `e.Converges`. Embedding a binary channel into any alphabet $D$ with $|D| \ge 2$ (`Pure.TransportCategoricalLower`) preserves total variation distance, mixture membership, and query counts identically.
2. **Binary needle-in-a-haystack construction ($a/\varepsilon^2$; `Pure.TransportLower`).** Under the null, every reference $P_g$ is $\mathrm{Bernoulli}(1/2)$ and the live channel $y$ is $\mathrm{Bernoulli}(1/2 + 2\varepsilon)$, which is $2\varepsilon$-far from $\operatorname{conv}\{P_g\}$. Alternative $g^* \in G$ changes only $P_{g^*}$ to $\mathrm{Bernoulli}(1/2 + 2\varepsilon)$, making $y = P_{g^*}$ exact. Since each channel differs from the null in at most one alternative with KL divergence $O(\varepsilon^2)$, summing over all $K$ alternatives forces $B = \Omega(K \ln(1/\delta)/\varepsilon^2)$. An analogous hiding construction over $X$ yields the $|X|\ln(1/\delta)/\varepsilon^2$ term.
3. **Flattened rare-symbol pivot prior ($\sqrt{ad}/\varepsilon^2$ and $(ad^2)^{1/3}/\varepsilon^{4/3}$; `Pure.TransportOdds*`, `Pure.TransportGoalLower`, `Pure.TransportConfidentRate`).** For $d \ge 3K$, hard instances combine a heavy background mass with a light rare-symbol block of size $\Theta(d)$. Under the mixture alternative, a single randomly hidden pivot reference $g^* \in G$ matches the live perturbation on light bins; an audit of expected budget $B$ allocates a thinned tape of length $h \le 16B/K$ to $g^*$ (`Pure.TransportGoalRate`, `Pure.TransportGoalTransfer`). Controlling the weighted quadratic contrast and exponential tail of the unrepaired likelihood ratio across truncated/clipped independent light bins (`TransportGame.Pool.Odds.product_affine`, `penalty_le`) forces $B = \Omega(\max(\sqrt{Kd\ln(1/\delta)}/\varepsilon^2, (Kd^2\ln(1/\delta))^{1/3}/\varepsilon^{4/3}))$. For $d \le 3K$, the binary term already dominates (`TransportGoalLower.high_K`). Finally, `all_confidence_lower` stitches constant-risk ($\delta \le 1/4$) to high-confidence ($L \ge 8$) with a single universal constant $c > 0$.

---

## 5. Upper Bound Proof Architecture

Our Lean formalization constructs a matching fixed-depth tester in five stages:

1. **Signal decomposition and horizon inversion (`Pure.TransportPrice`, `Pure.TransportJointPrice`).** Defining $\mathrm{signal}(d, \varepsilon, T) := \min(T^2\varepsilon^2/d, T^{3/2}\varepsilon^2/\sqrt{d}, T\varepsilon)$, `TransportGame.Pool.price_iff_signal` proves the exact equivalence
   $$\mathrm{priceL}(a, d, \varepsilon) \le T \iff \sqrt{aT} \le \mathrm{signal}(d, \varepsilon, T).$$
   Bounding all noise, regret, reserve-drift, and rounding terms by $O(\sqrt{aT})$ while lower-bounding $\varepsilon$-far discrepancy energy by $\Omega(\mathrm{signal}(d, \varepsilon, T))$ simultaneously closes all three regimes.
2. **Leave-one-out pooled flattening (`Pure.TransportPooled`).** Given independent preliminary draws $u : I \to D$ from channels $P_i \in \Delta(D)$, defining $\mathrm{flatten}(u, a) := (1 + \mathrm{hits}(u, a))^{-1}$ satisfies the distribution-free leave-one-out identity (`TransportGame.Pool.reciprocal`)
   $$\left(\sum_{i \in I} P_i(a)\right) \cdot \mathbb{E}_u\!\left[\frac{1}{1 + \mathrm{hits}(u, a)}\right] \le 1,$$
   bounding the expected flattened $\ell_2^2$ mass by $|I|/s$ (`pooled`) while keeping effective dimension $\sum_a (1 + \mathrm{hits}(u, a)) = d + |I|$.
3. **Square-root mirror descent with implicit exploration (`Pure.TransportMirror`, `Pure.TransportIX`, `Pure.TransportFitRegret`).** The tester updates reference weights $p_t \in \Delta(G)$ via a square-root mirror step with EXP3-IX implicit-exploration exponential control. Because the update `learn` ignores the live feedback tape (`learn_feedback`), under any consistent instance (`Fits P y`) the acceptance event (statistic below $32\sqrt{KTz}$) holds with probability at least $1 - e^{-z}$ (`TransportOneRow.accept_fit`).
4. **Microstep reserve clocks and compensated capital telescope (`Pure.TransportReserve`, `Pure.TransportSymbolClock`, `Pure.TransportCapital`, `Pure.TransportOneRowSharp.paired`).** To maintain unbiased flattening weights online against adaptive $p_t$, the proof introduces a private microstep resolution $M \in \mathbb{N}$ and finite binary reserve tapes of length $M(MT) + 1$ with fair recoloring coins (`Reserve.recolor`). The core soundness theorem `TransportGame.Pool.OneRow.paired` applies `Reserve.telescope` to show that the exponential capital potential contracts at every microstep (`Reserve.contraction`), absorbing reserve insertions/deletions, simultaneous-tick collisions (`Pure.TransportCollisions`), and crossing gaps (`Pure.TransportClockGap`, `Pure.TransportFullTail`). Choosing $M$ large enough that $(d + T + 1)T/M \le e^{-z}$ and $d/M^2 \le T\varepsilon$ drives all discretization fees into $e^{-z}$ without increasing physical queries, giving `idealAccept ≤ 64 exp(-z)` under any $\varepsilon$-far instance (`TransportOneRow.gap`, `sound_of_compensated`).
5. **Lazy compilation to deterministic depth $12T$ (`Pure.TransportLazyCompile`, `Pure.TransportCompileReserve`, `Pure.TransportOneRow.compile`).** Because `given` depends on the microstep reference tape only through symbol counts (`read_counts`) and quiet microsteps use zero queries, the ideal procedure compiles into a genuine bounded experiment of depth $12T$ with total compilation and truncation error at most $2e^{-T} + \mathrm{Reserve.fee}(M, MT, d) \le 3e^{-z}$. Setting $z = L + 6$ yields $67 e^{-(L+6)} \le e^{-L}$ (`TransportOneRowRate.risk`), completing Theorems A and B.

---

## 6. Relation to Prior Work

- **Closeness testing ($K=1$):** Batu et al. (2000/2013) introduced sublinear closeness testing; Chan et al. (2014) and Diakonikolas and Kane (2016) resolved the constant-confidence rate $\Theta(\max(d^{2/3}/\varepsilon^{4/3}, d^{1/2}/\varepsilon^2))$; Diakonikolas et al. (STOC 2021, Theorem 1.2) established the optimal high-probability closeness rate, matching $J(1, d, \varepsilon, \delta)$ identically.
- **Two-component mixture testing ($K=2$):** Aliakbarpour, Kumar, and Rubinfeld (COLT 2019) studied testing whether $p \in \operatorname{conv}\{q_1, q_2\}$ at constant confidence, matching classical closeness complexity. Theorem A extends this to arbitrary $K \ge 1$, all $\delta \in (0, 1/4]$, adaptive source selection, and matching adaptively stopped lower bounds.
- **Collection equivalence and distribution clustering:** Diakonikolas et al. (STOC 2021, Theorem 1.4) characterize testing whether $m$ distributions are identical (where the linear-in-$\ln(1/\delta)$ term has no factor of $m$); Kumar and Pote (2025/2026) study two-clustering of $k$ distributions. Testing convex-hull membership $y \in \operatorname{conv}\{P_1,\dots,P_K\}$ scales $\ln(1/\delta)$ by $K$ across all three branches, including the dense binary term $K\ln(1/\delta)/\varepsilon^2$.
- **Implicit exploration and sequential lower bounds:** The upper bound adapts Neu's (2015) EXP3-IX implicit-exploration principle to mirror updates over unknown references; the adaptively stopped lower bound parallels Kaufmann, Cappé, and Garivier's (2016) KL change-of-measure lemma.

See [LITERATURE.md](LITERATURE.md) for verified URLs and a side-by-side comparison table.

---

## 7. Formal Verification in Lean 4

The complete proof is formalized in Lean 4.33.0 against pinned public Mathlib (`v4.33.0`) under `--trust=0`. Executing `./run.sh` compiles all 149 `Pure.*` modules and runs `Audit.lean` (`Seinari.auditProject`), yielding:

```
Pure: 149 modules, 2840 declarations, 2020 theorems; axioms [Quot.sound, Classical.choice, propext]
```

| Lean theorem | Module | Result |
|---|---|---|
| `TransportGame.Pool.OneRow.minimax` | `Pure.TransportOneRowSharp` | Theorem A (sharp lower + fixed-depth upper) |
| `TransportGame.Pool.OneRow.capped` | `Pure.TransportOneRowSharp` | Theorem B (explicit depth $12T$ experiment) |
| `TransportGame.Pool.OneRow.paired` | `Pure.TransportOneRowSharp` | Compensated reserve-clock telescope |
| `TransportGame.Pool.all_confidence_lower` | `Pure.TransportAllConfidence` | Theorem C(1) (multi-condition lower bound) |
| `TransportGame.Pool.goal_dense` | `Pure.TransportSignalRate` | Theorem C(2) ($|X|d \le K$, $L \ge 8$ upper bound) |
| `TransportGame.Pool.price_iff_signal` | `Pure.TransportJointPrice` | Exact horizon-vs.-signal inversion |
| `TransportGame.Pool.pooled` | `Pure.TransportPooled` | Leave-one-out flattening variance bound |
| `Controlled.Bandit.lower` | `Pure.ControlledBandit` | Sequential KL change-of-measure lower bound |

---

## 8. Limitations and Scope

1. **Single repeatable condition for the sharp upper bound.** Theorem A assumes `[Subsingleton X]`. Multi-condition testing with a shared mixture across $|X| > 1$ conditions is covered by Theorem C(1) (lower bound) and Theorem C(2) (upper bound when $|X|\,d \le K$ and $L \ge 8$); the intermediate regime $|X| > 1$ with $K < |X|\,d$ remains open.
2. **Asymptotic constants.** The proved upper bound carries the explicit constant $10^{17}$ and the lower bound carries an existential constant $c > 0$. These establish exact scaling in $(K, d, \varepsilon, \delta)$, not practical deployment sample sizes.
3. **Observational compatibility only.** Passing certifies compatibility of the live action distribution $y$ with $\operatorname{conv}\{P_1,\dots,P_K\}$ up to $\varepsilon$ in total variation at the tested condition, not internal agent mechanisms or untested prompts.
4. **Independent resettable draws.** The channel model assumes fresh independent draws from stationary distributions on $D$; stateful sessions or adaptive drift across queries are outside the model.
5. **Query complexity versus computational efficiency.** The Lean proof establishes existence of a bounded randomized decision tree (`Experiment`); per-step classical runtime optimization is not formalized.

---

## References

1. M. Aliakbarpour, R. Kumar, and R. Rubinfeld. *Testing mixtures of discrete distributions*. COLT 2019, PMLR 99:83–114. <https://proceedings.mlr.press/v99/aliakbarpour19b.html>
2. T. Batu, L. Fortnow, R. Rubinfeld, W. D. Smith, and P. White. *Testing closeness of discrete distributions*. J. ACM 60(1):4:1–4:25, 2013 (preliminary version FOCS 2000; <https://arxiv.org/abs/1009.5397>).
3. C. L. Canonne. *A survey on distribution testing: Your data is big. But is it blue?* Theory of Computing Library Graduate Surveys 9, 2020. <https://theoryofcomputing.org/articles/gs009/>
4. C. L. Canonne. *Topics and Techniques in Distribution Testing: A Biased but Representative Sample*. Foundations and Trends in Theoretical Computer Science, 2022. <https://ccanonne.github.io/survey-topics-dt.html>
5. S.-O. Chan, I. Diakonikolas, G. Valiant, and P. Valiant. *Optimal algorithms for testing closeness of discrete distributions*. SODA 2014, pp. 1193–1203. <https://arxiv.org/abs/1308.3946>
6. I. Diakonikolas, T. Gouleakis, D. M. Kane, J. Peebles, and E. Price. *Optimal testing of discrete distributions with high probability*. STOC 2021, pp. 542–555. <https://arxiv.org/abs/2009.06540>
7. I. Diakonikolas and D. M. Kane. *A new approach for testing properties of discrete distributions*. FOCS 2016, pp. 685–694. <https://ieeexplore.ieee.org/document/7782983>
8. E. Kaufmann, O. Cappé, and A. Garivier. *On the complexity of best arm identification in multi-armed bandit models*. JMLR 17(1):1–42, 2016. <https://arxiv.org/abs/1407.4443>
9. G. Kumar and Y. Pote. *A distribution testing approach to clustering distributions*. arXiv:2512.08376, 2025 (revised 2026). <https://arxiv.org/abs/2512.08376>
10. G. Neu. *Explore no more: Improved high-probability regret bounds for non-stochastic bandits*. NeurIPS 2015. <https://arxiv.org/abs/1506.03271>
