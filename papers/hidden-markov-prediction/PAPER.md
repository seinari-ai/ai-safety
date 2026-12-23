# When Hidden Randomness Defeats Universal Prediction: Observable Branching, Sharp Witness Lengths, and Effective Complexity

**Seinari Research** · December 2026

## Abstract

A finite-state hidden Markov source can make fresh random transitions at every step while emitting a completely deterministic sequence of bits. Conversely, a source whose latent states emit deterministic bits at every step can generate a diffuse output process that repeatedly defeats every universal predictor on algorithmically random histories. We establish an exact, intrinsic characterization of this boundary for computable finite-state binary hidden Markov sources. A source admits fixed-gap universal prediction failure if and only if its observed output law has positive diffuse (nonatomic) mass $D > 0$, if and only if an accessible closed communicating class contains a state from which two distinct equal-length output words have positive probability (`Branch`), and if and only if some accessible closed state has two positive outgoing edges with different labels or predictively inequivalent successors. Whenever this criterion holds, a single margin $\varepsilon > 0$ depends only on the source: for every universal lower semicomputable semimeasure $M$, target bit $b \in \{0,1\}$, and threshold $\delta > 0$, there exists a jointly random output sequence (weakly $2$-random, Schnorr random relative to $\emptyset'$, and passing the masked limit test) containing infinitely many occurrences of $b$ where the true conditional probability lies in $(\varepsilon, 1-\varepsilon)$ while both raw and normalized $M$-forecasts fall below $\delta$ and undershoot the truth by more than $\varepsilon$. Without observable recurrent branching, every Martin-Löf random output is an atom and both forecasts converge to $1$.

We further prove three quantitative and computational companions. First, on an $n$-state source ($n \ge 1$), observable splitting from a prescribed state is witnessed within at most $2n-1$ output bits, and recurrent branching from some accessible closed state is witnessed within at most $n$ bits; both optima are attained simultaneously for every $n \ge 1$ by an explicit irreducible $n$-state Countdown chain whose shortest split from state $q \in \{0,\dots,n-1\}$ has exact length $q+n$. Second, the diffuse mass $D$ is affine across finite mixtures, equals the exact total first-entry probability into splitting closed classes, and is approximated to within $2^{-r}$ in $2^{L(n-1)} r(n-1)$ steps whenever positive transitions have weight at least $2^{-L}$. Third, while exact rational codes make `Branch` computable, under uniform computable-real names (either lower rational offers or fast Cauchy approximants, proved uniformly equivalent on normalized rows) both `Branch` and every strict diffuse-mass threshold $D > q$ ($q \in \mathbb{Q} \cap [0,1)$) lie exactly at level $2n-1$ of the effective Ershov difference hierarchy. Every theorem is formalized and audited in Lean 4.33.0 under `--trust=0` across 155 modules (2,568 declarations, 1,854 theorems) using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Introduction

Solomonoff's universal induction theory guarantees that a universal lower semicomputable semimeasure $M$ learns to predict any computable environment $\mu$ with probability one [1, 2]. That measure-one guarantee leaves open a sharper question motivated by algorithmic randomness and worst-case safety reasoning: does $M$ converge on *every* individual history that passes effective statistical tests for randomness? For the fair coin, Hutter and Muchnik [5] exhibited a particular universal semimeasure that fails to converge on a Martin-Löf random sequence, and Lattimore and Hutter [7] ruled out pointwise Martin-Löf convergence for every universal mixture while posing open questions (§7) about arbitrary dominating semimeasures and stronger randomness notions such as weak $2$-randomness.

Real agents and environments, however, are rarely memoryless fair coins. A partially observable system has latent internal states whose transitions may be stochastic, periodic, transient, or unobservable from short prefixes. When does the hidden randomness of a finite-state hidden Markov model (HMM) actually create an obstruction to universal prediction, and when is that randomness invisible to every observer? A two-state chain that flips a fair coin to choose its next internal state while always printing $0$ has maximal latent transition entropy yet produces a single deterministic output record $000\dots$, on which every universal predictor converges to $1$. Conversely, a chain in which every individual state always emits a fixed bit can still generate an atomless output law if one state branches randomly into two states whose future bit streams differ.

This paper resolves the question completely for computable finite-state edge-emitting binary HMMs. The governing condition turns out to be an intrinsic property of the *observed* output law $\mu$, independent of the latent representation and preserved under arbitrary positive reweightings of the transition graph, yet testable by a sharp finite-horizon witness on the support graph and classified exactly in the effective difference hierarchy when transition weights are given as computable reals.

### 1.1 Summary of Main Results

Let $c$ be a computable finite-state edge-emitting binary HMM on state space $S$ of cardinality $n = |S| \ge 1$, with initial distribution $\pi$, transition-emission kernels $P_b(s,t)$ ($b \in \{0,1\}$), observed cylinder law $\mu(w) = \pi P_w \mathbf{1}$, induced probability measure $\nu_c$ on Cantor space $\{0,1\}^{\mathbb{N}}$, and diffuse mass $D(c) = \nu_c(\{\alpha : \nu_c(\{\alpha\}) = 0\})$.

| Result | Headline Statement | Key Lean Identifiers |
|---|---|---|
| **Theorem A** (§3) | `Branch c` $\iff$ non-uniform recurrent exit $\iff D(c) > 0 \iff$ no countable full-measure set $\iff$ fixed-gap universal prediction failure (raw & normalized, jointly random). Invariant under output-law equivalence and positive-support preservation. | `diffuse_iff_gap`, `gap_iff`, `branch_iff_diffuse`, `countable_support_iff`, `predictive_iff`, `joint_simultaneous`, `branch_congr`, `same_branch` |
| **Theorem B** (§4) | On $n$ states: prescribed-state split witness has length $\le 2n-1$; recurrent `Branch` witness has length $\le n$. Both optima are simultaneously attained by the irreducible $n$-state Countdown chain (exact shortest split $q+n$ from state $q$). | `split_iff`, `branch_short`, `Countdown.exact_length`, `Countdown.optimal` |
| **Theorem C** (§5) | Diffuse mass $D$ is affine over finite mixtures, takes $\{0,1\}$ on closed classes, equals $\sum_{k=0}^\infty \mathrm{firstEntry}(k)$, and converges within $2^{-r}$ in $2^{L(n-1)}r(n-1)$ steps under edge floor $2^{-L}$. | `diffuse_initial`, `diffuse_step`, `diffuse_closed`, `diffuse_eq_hitting`, `hitBefore_tendsto`, `finite_dyadic` |
| **Theorem D** (§6) | Lower offers $\iff$ fast Cauchy names on normalized rows. Exact rational codes make `Branch` computable; uniform computable-real names place both `Branch` and $D > q$ ($q \in \mathbb{Q} \cap [0,1)$) exactly at Ershov level $2n-1$ (c.e. at fixed sink count). | `fast_family`, `branch_computable`, `branch_class`, `diffuse_class`, `diffuse_level`, `diffuse_re`, `diffuse_sharp` |

### 1.2 Related Work

Our dichotomy extends the universal non-convergence program of Hutter and Muchnik [5], Wood, Sunehag, and Hutter [6], and Lattimore and Hutter [7] from the fair coin to arbitrary computable finite-state HMMs. Transferring a uniform conditional probability margin from a localized recurrent component to the full observed mixture connects to classical merging of opinions [4] and effective pointwise merging on Martin-Löf random sequences [8, 9]. Our finite witness bounds ($2n-1$ and $n$) contrast with the classical $n-1$ Krylov bound for full probability-law equivalence of probabilistic automata [10, 11, 12], because observable support splitting compares positive support from a single state rather than full real-valued future vectors between two states. Finally, our $(2n-1)$-level classification under computable-real representations uses the effective difference hierarchy framework analyzed by Hoyrup and Rojas [13]. A detailed comparison with all primary sources appears in `LITERATURE.md`.

---

## 2. Model, Preliminaries, and Observable Laws

Let $S$ be a finite state space with $n = |S| \ge 1$ (`[Fintype S] [Primcodable S]`), and let $\mathbb{B} = \{0,1\}$ (`Bool`) denote the binary output alphabet. Finite binary strings $w \in \mathbb{B}^*$ are written as `Word`, and infinite binary sequences $\alpha \in \mathbb{B}^{\mathbb{N}}$ as `Path`.

**Definition 1 (Computable edge-emitting HMM, `Chain S`).** A computable hidden Markov source $c$ on $S$ consists of an initial distribution $\pi : S \to \mathbb{R}_{\ge 0}$ with $\sum_{s \in S} \pi(s) = 1$ and a joint emission-transition kernel $P_b(s,t) = c.\mathrm{step}(s,b,t) \ge 0$ satisfying $\sum_{b \in \mathbb{B}} \sum_{t \in S} P_b(s,t) = 1$ for every $s \in S$, where both $\pi$ and $P$ admit primitive recursive lower rational offers (`Lower`). For normalized finite rows, lower computability is equivalent to full computability with explicit $2^{-k}$ rational approximants (Theorem D).

For any finite word $w = b_1 \cdots b_k \in \mathbb{B}^*$, define the ordered product kernel $P_w(s,t) = (P_{b_1} \cdots P_{b_k})(s,t)$ (`kernel c s w t`, with $P_\varepsilon = I$), the statewise future cylinder probability $F_s(w) = \sum_{t \in S} P_w(s,t)$ (`future c s w`), the joint endpoint flow $\phi(w,t) = \sum_{s \in S} \pi(s) P_w(s,t)$ (`flow c w t`), and the observed output law $\mu(w) = \sum_{t \in S} \phi(w,t) = \pi P_w \mathbf{1}$ (`law c w`). By finite additivity, $\mu(\varepsilon) = 1$ and $\mu(w0) + \mu(w1) = \mu(w)$, inducing a computable probability measure $\nu_c = \mathrm{coin}(c)$ on Cantor space $\mathbb{B}^{\mathbb{N}}$ with $\nu_c([w]) = \mu(w)$ on cylinders $[w]$. Let $\mathrm{pointAtoms}(\nu) = \{\alpha \in \mathbb{B}^{\mathbb{N}} : \nu(\{\alpha\}) > 0\}$, which is always countable, and define the **diffuse mass**
$$D(c) = \nu_c\bigl(\mathbb{B}^{\mathbb{N}} \setminus \mathrm{pointAtoms}(\nu_c)\bigr) \in [0,1].$$

**Definition 2 (Graph reachability, splitting, and predictive equivalence).**
- State $t$ is *reachable* from $s$ (`Reach c s t`) if $\exists w,\, P_w(s,t) > 0$; $s$ is *accessible* (`Access c s`) if $\exists w,\, \phi(w,s) > 0$; $s$ lies in a *closed communicating class* (`Closed c s`) if $\forall t,\, \mathrm{Reach}(s,t) \implies \mathrm{Reach}(t,s)$.
- State $s$ has an *observable split* (`Split c s`) if $\exists v,w \in \mathbb{B}^*$ with $|v| = |w|$, $v \neq w$, $F_s(v) > 0$, and $F_s(w) > 0$; it has a *short split* within horizon $k$ (`Short c s k`) if such $v,w$ exist with $|v| \le k$.
- The source has *observable recurrent branching* (`Branch c`) if $\exists s \in S$ with $\mathrm{Access}(s)$, $\mathrm{Closed}(s)$, and $\mathrm{Split}(s)$.
- Two states $t,u \in S$ are *predictively equivalent* (`Predictive c t u`) if $F_t(w) = F_u(w)$ for all $w \in \mathbb{B}^*$. State $s$ has a *uniform exit* (`UniformExit c s`) if any two positive outgoing edges $(s,b,t)$ and $(s,d,u)$ satisfy $b = d$ and $\mathrm{Predictive}(t,u)$.

**Definition 3 (Universal semimeasures, forecasts, and joint randomness).** A lower semicomputable semimeasure $M : \mathbb{B}^* \to \mathbb{R}_{\ge 0}$ satisfies $M(\varepsilon) \le 1$ and $M(w0) + M(w1) \le M(w)$; it is *universal* (`Universal M`) if for every lower semicomputable semimeasure $Q$ there exists $c_Q > 0$ with $M(w) \ge c_Q Q(w)$ for all $w$. Along $\alpha \in \mathbb{B}^{\mathbb{N}}$, the *raw* and *normalized* forecasts at step $n$ for the realized bit $\alpha_n$ are
$$\mathrm{raw}_M(\alpha, n) = \frac{M(\alpha_{<n} \alpha_n)}{M(\alpha_{<n})}, \qquad \mathrm{norm}_M(\alpha, n) = \frac{M(\alpha_{<n} \alpha_n)}{M(\alpha_{<n}0) + M(\alpha_{<n}1)}.$$
The randomness class `Masked.Joint`($\nu_c$) intersects three standard effective randomness notions under $\nu_c$: weak $2$-randomness (escaping every $\nu_c$-null $\Pi^0_2$ class), Schnorr randomness relative to the halting oracle $\emptyset'$, and the masked limit-test condition. A step $n$ is an $(\varepsilon,\delta)$-miss for $(c, M, b)$ (`Miss c M b ε δ α n`) when $\alpha_n = b$, $\mathrm{raw}_M(\alpha,n) < \delta$, $\mathrm{norm}_M(\alpha,n) < \delta$, $\mathrm{raw}_\mu(\alpha,n) \in (\varepsilon, 1-\varepsilon)$, and both forecasts undershoot $\mathrm{raw}_\mu(\alpha,n)$ by strictly more than $\varepsilon$.

---

## 3. Intrinsic Dichotomy: Observable Branching, Diffuse Mass, and Universal Prediction Failure

**Theorem A (Intrinsic Observable-Branching Dichotomy).** *For every computable finite-state hidden Markov source $c$ on $S$, the following five statements are equivalent:*
1. *$\mathrm{Branch}(c)$: some accessible closed state $s \in S$ admits an observable split (`Split c s`).*
2. *Non-uniform recurrent exit: some accessible closed state $s \in S$ satisfies $\neg\,\mathrm{UniformExit}(c, s)$ (`predictive_iff`).*
3. *Positive diffuse output mass: $D(c) > 0$ (`branch_iff_diffuse`).*
4. *Non-countable measure support: there is no countable set $A \subseteq \mathbb{B}^{\mathbb{N}}$ with $\nu_c(\mathbb{B}^{\mathbb{N}} \setminus A) = 0$ (`countable_support_iff`).*
5. *Fixed-gap universal prediction failure (`gap_iff`, `diffuse_iff_gap`): there exists $\varepsilon > 0$ (depending only on $c$) such that for every universal lower semicomputable semimeasure $M$, every bit $b \in \{0,1\}$, and every tolerance $\delta > 0$, there exists a sequence $\alpha$ satisfying `Masked.Joint`($\nu_c$, $\alpha$) such that $\mathrm{Miss}(c, M, b, \varepsilon, \delta, \alpha, n)$ holds for infinitely many $n$.*

*Furthermore, three structural refinements hold:*
- **Cylinder-localized uniform gap (`joint_simultaneous`):** *If $s$ is a closed splitting state, a single $\varepsilon > 0$ suffices for every prefix $y \in \mathbb{B}^*$ with $\phi(y,s) > 0$: for every universal $M$, bit $b$, and $\delta > 0$, a witnessing jointly random $\alpha \in [y]$ exists inside the cylinder $[y]$.*
- **Convergence without branching (`random_iff_atom`, `deterministic`):** *If $\neg\,\mathrm{Branch}(c)$, then every $\nu_c$-Martin-Löf random $\alpha$ is a singleton atom of $\nu_c$, and for every universal $M$ both $\mathrm{raw}_M(\alpha,n) \to 1$ and $\mathrm{norm}_M(\alpha,n) \to 1$.*
- **Presentation and weight invariance (`branch_congr`, `same_branch`):** *If two sources $c$ (on $S$) and $d$ (on $T$) induce the same observed law $\mu_c = \mu_d$, then $\mathrm{Branch}(c) \iff \mathrm{Branch}(d)$. If $c, d$ on the same state space $S$ have identical positive initial states and positive labelled edges, then $\mathrm{Branch}(c) \iff \mathrm{Branch}(d)$.*

### 3.1 Proof Architecture

**Predictive exit equivalence (1 $\iff$ 2).** If $\neg\,\mathrm{Split}(c,s)$, then for each length $\ell$ there is a unique positive word from $s$, carrying mass $1$; every positive outgoing edge from $s$ must emit its first bit, and all its successors must emit the unique remaining tail with certainty, so $\mathrm{UniformExit}(c,s)$ holds. Conversely, if every accessible closed state has uniform exits, any minimal-length witness $(b x, d y)$ from an accessible closed state $s$ must satisfy $b = d$; stepping along a positive $b$-edge to $t$ stays inside the accessible closed class, and predictive equivalence of $t$ with the successor $u$ along the second word transfers both tails $x, y$ to $t$, contradicting minimality.

**Diffuse mass equivalence (1 $\iff$ 3 $\iff$ 4).** Inside a closed class containing a splitting state $s$, every state $u$ reaches $s$ by a positive path and inherits a split. Letting $K$ be the maximum witness length across the class and $p > 0$ the smallest mass among the chosen words, any single $K$-bit word excludes at least one chosen word from each state and therefore has probability at most $1-p$ from every posterior supported in the class. Iterating yields exponential decay $\le (1-p)^{\lfloor m/K \rfloor}$ for length-$m$ cylinders, so the component measure from $s$ is diffuse (`component_diffuse`). Because prepending a finite positive-flow route $y$ is injective, any countable set $A$ leaves mass at least $\phi(y,s) > 0$ outside $A$ (`outside_countable`). Conversely, without a recurrent split, the Markov chain almost surely enters a non-splitting closed class in finite time, after which its output is uniquely determined; every non-atomic sequence is trapped in a single effective null intersection (`exceptional`).

**Fixed-gap prediction failure (1 $\implies$ 5) and effective conditional merging.** Three mechanisms overcome partial observability of the hidden state:
1. *Subset automaton and period-aligned bridges (`HiddenSupport`, `HiddenPeriod`, `HiddenReserve`).* A finite-vector recursion computes joint endpoint flows and both cuts of $\mu$, while a subset automaton tracks supported endpoints. Starting a localized component $\nu$ at an endpoint $t$ of a common observable stem $u$ with period-aligned phase guarantees that after any earlier prefix, a state of maximum posterior weight carries at least $1/n$ of the mass; routing back to $s$ and appending $u$ gives a heavy extension where both next-bit probabilities under $\nu$ have a uniform lower bound $a > 0$, independent of the posterior.
2. *Variable-rate masked replay (`MaskedVariable`, `HiddenSystem`).* Uniform contraction supplies upper cell fractions $2^{-\lfloor i/L \rfloor}$ on extensions of length $2i+6$, while variable-rate rescaling multiplies each restart at $y$ by $(\nu(y)-\nu(\mathrm{cell}))/\nu(y\,\bar{x}) \ge 1$ using the exact reserved cell mass. This constructs a single mask family producing jointly random paths for both requested bits with the same floor $a$.
3. *Effective single-bit conditional merging (`ConditionalMerge`, `Source.merge`).* After prefix $p$ with flow $d = \phi(p,t) > 0$, the shifted law $Q(z) = \mu(pz)$ satisfies $Q \ge d\nu$. Component randomness yields $Q \le C\nu$ along $\beta$, but $C$ depends on $\beta$ (and hence on $\delta$), so $d/C$ cannot serve as a uniform gap. Instead, for every rational $q > 0$, $\min(Q, q\nu)$ is a lower semicomputable semimeasure. Whenever the two children of a cylinder cross $q\nu$ on opposite sides by more than $\eta \nu(w)$, the lost mass is at least $\eta \nu(w)$; enumerating strict crossings and banking the lost mass into a $\nu$-proportional savings semimeasure shows that crossings occur finitely often along any $\nu$-Martin-Löf random path. Along any subsequence where parent ratios $Q/\nu \to L \in [d, C]$, choosing $q$ within $\eta$ of $L$ bounds the single-bit conditional discrepancy by $3\eta/d$. Hence $|\mathrm{raw}_Q(\beta,n) - \mathrm{raw}_\nu(\beta,n)| \to 0$ on every $\nu$-Martin-Löf random $\beta$—even with arbitrary zero-mass cylinders. Setting $\varepsilon = a/4$ and requesting $M$-forecasts below $\min(\delta, a/4)$ produces infinitely many joint undershoots exceeding $a/4$ with $\mathrm{raw}_\mu \in (a/4, 1-a/4)$.

### 3.2 Examples Separating the Hypotheses

- **Random latent motion, constant output:** Two states transition uniformly at random each step while always emitting $0$. The hidden chain is irreducible with $1$ bit of latent transition entropy per step, yet $\nu_c = \delta_{0^\infty}$, $D(c) = 0$, and every universal forecast converges to $1$.
- **Uncertain initial phase, deterministic tail:** Starting equally in the two phases of an alternating cycle produces $0101\dots$ or $1010\dots$ with probability $1/2$ each. The first bit is fair, but both histories are atoms ($D(c) = 0$) and forecasts converge to $1$ after step $0$.
- **Deterministic state emissions with delayed split:** State $A$ emits $0$ and branches equally to delay states $D_B, D_C$, each deterministically emitting $0$ into $B, C$; state $B$ emits $0$ and $C$ emits $1$, both returning to $A$. Every state has deterministic output bit, and $D_B, D_C$ even agree on their immediate next bit ($0$ w.p. $1$), yet $A$ splits at length $3$ ($000$ vs. $001$), giving $D(c) = 1$.
- **Infinitely many predictive posteriors inside one recurrent 2-state source:** From state $i \in \{1,2\}$ emit $0$ and stay with probability $p_i$, or emit $1$ and jump uniformly; take $p_1 = 1/3$, $p_2 = 2/3$, uniform start. After $k$ consecutive zeros, the next-zero probability is $(p_1^{k+1}+p_2^{k+1})/(p_1^k+p_2^k)$, strictly increasing in $k$. No finite deterministic state machine over prefixes tracks these conditionals, yet Theorem A applies directly.
- **Full topological support, countable measure support:** A transient state emits fair coins while transitioning with probability $1/2$ each step to an absorbing $0$-loop. Every finite cylinder has positive probability, yet the countable set of eventually-zero sequences has probability $1$ ($D(c) = 0$, $\neg\,\mathrm{Branch}(c)$).

---

## 4. Sharp Finite Witness Lengths and the Countdown Chain

How many output bits must an observer inspect before an observable split is guaranteed to appear if one exists at all? The answer depends on whether the starting state is prescribed in advance or may be chosen freely inside an accessible closed class.

**Theorem B (Sharp Witness Lengths).** *Let $c$ be a finite-state hidden Markov source on $S$ with $|S| = n \ge 1$.*
1. **Prescribed state (`split_iff`):** *For every $s \in S$, $\mathrm{Split}(c,s) \iff \mathrm{Short}(c, s, 2n-1)$.*
2. **Recurrent branching (`branch_short`):** *$\mathrm{Branch}(c) \iff \exists t \in S,\; \mathrm{Access}(c,t) \wedge \mathrm{Closed}(c,t) \wedge \mathrm{Short}(c, t, n)$.*
3. **Simultaneous optimality (`Countdown.optimal`, `Countdown.exact_length`):** *For every integer $n \ge 1$, there exists an irreducible $n$-state source $c_n$ on $\mathrm{Fin}\,n$ (every state reaches every state) such that:*
   - *there is a state $q^* = n-1$ satisfying $\mathrm{Short}(c_n, q^*, k) \iff 2n-1 \le k$, and*
   - *across all accessible closed states, $(\exists i,\; \mathrm{Access}(c_n,i) \wedge \mathrm{Closed}(c_n,i) \wedge \mathrm{Short}(c_n,i,k)) \iff n \le k$.*

### 4.1 Proof of Upper Bounds via Reference-Word Partition Refinement

In `HiddenRefine.lean` and `HiddenGraph.lean`, choose one positive outgoing edge $s \mapsto (b_s, \sigma(s))$ at every state $s \in S$. Following these deterministic reference choices forever produces an infinite reference word $R(s) \in \mathbb{B}^{\mathbb{N}}$ from each state. Define the equivalence relation $s \sim_k t$ if $R(s)$ and $R(t)$ agree on their first $k$ bits. At $k = 0$ all states lie in one class; advancing from $k$ to $k+1$ refines the partition by pairing $b_s$ with the $\sim_k$-class of $\sigma(s)$. If $\sim_{k+1}$ equals $\sim_k$, induction shows $\sim_j$ equals $\sim_k$ for all $j \ge k$. Because a partition of $n$ elements can strictly refine at most $n-1$ times, $\sim_{n-1}$ already determines $R(s)$ completely: any two states with distinct reference words disagree within $n-1$ bits.

Now test every positive outgoing edge $(t, d, u)$ against the chosen reference exit $(t, b_t, \sigma(t))$. If some reachable state $t$ has a positive edge with $d \neq b_t$, then $t$ splits at length $1 \le n$. If $d = b_t$ but $u \not\sim_{n-1} \sigma(t)$, then prepending $b_t$ to the differing $(n-1)$-bit prefixes of $R(u)$ and $R(\sigma(t))$ yields two distinct positive words from $t$ of length at most $n$ (`short_origin`). Conversely, if every reachable positive edge $(t, d, u)$ satisfies $d = b_t$ and $u \sim_{n-1} \sigma(t)$, induction on word length forces every positive word from $s$ to be a prefix of $R(s)$, contradicting $\mathrm{Split}(c,s)$.

Thus whenever $\mathrm{Split}(c,s)$ holds, some reachable state $t$ satisfies $\mathrm{Short}(c,t,n)$. By BFS reachability (`reach_iff`, `bounded`), a shortest directed path from $s$ to $t$ has at most $n-1$ edges; prepending the labels of that path gives $\mathrm{Short}(c,s, (n-1) + n) = \mathrm{Short}(c,s,2n-1)$ (`split_iff`). If $s$ is accessible and closed, then $t$ lies in the same accessible closed class, giving `branch_short` at length $n$.

### 4.2 The Sharp Countdown Family and Contrast with Probabilistic Equivalence

For $n = 1$, a single fair-coin state splits at length $1 = n = 2n-1$. For $n = m+1 \ge 2$, define the **Countdown chain** (`Countdown.chain m`) on states $\{0, 1, \dots, m\}$ starting at $0$:
- From any state $q > 0$, emit $0$ and move deterministically to $q-1$ with probability $1$.
- From state $0$, emit $1$ and restart uniformly at $m$ (probability $1/2$) or $m-1$ (probability $1/2$).

The chain is irreducible (`connected`). Starting from state $q$, every positive path must emit $q$ zeros, a $1$, and then at least $m-1 = n-2$ further zeros before the lower restart reaches $0$ and emits $1$ while the higher restart emits one more $0$. Hence every word of length $q+m = q+n-1$ is unique (`agree`), while length $q+n$ exhibits two distinct positive words (`exact_length`). Varying $q \in \{0,\dots,n-1\}$ attains both extremes: $q = 0$ gives the minimum recurrent split length $n$, and $q = n-1$ gives the maximum prescribed-state split length $2n-1$.

**Contrast with predictive equivalence and output entropy rate.** Testing full predictive equivalence $F_t = F_u$ between two states of an $n$-state source compares real vectors $P_w \mathbf{1}$ via Krylov subspaces $\mathrm{span}\{P_w \mathbf{1} : |w| \le j\}$, which stabilize by $j = n-1$ [10, 11, 12]. Observable splitting instead tests support non-uniqueness from a single state, where reaching a latent fork adds up to $n-1$ steps and distinguishing its successors adds up to $n$ bits. Note also that $\mathrm{Branch}(c)$ characterizes positive **output** entropy rate: inside a splitting closed class, block masses decay as $(1-p)^{\lfloor m/K \rfloor}$, yielding linear block entropy growth $\ge w \lfloor (m-m_0)/K \rfloor \log(1/(1-p))$; without a split, entrance into a deterministic closed class has a geometric tail, so the total output Shannon entropy is finite.

---

## 5. Exact Diffuse-Mass Decomposition and Hitting-Time Approximation

Beyond the qualitative dichotomy $D(c) > 0 \iff \mathrm{Branch}(c)$, the exact numerical value of the diffuse mass $D(c)$ satisfies a linear harmonic boundary-value law and equals the total hitting probability of splitting closed classes.

**Theorem C (Exact Diffuse Mass and Finite-Horizon Rate).** *Let $c$ be a computable finite-state HMM on $S$ ($|S| = n$), and let $D(s) = D(\mathrm{fromState}(c, s))$ denote the diffuse mass starting from state $s$.*
1. **Mixture affinity (`diffuse_initial`, `diffuse_step`):**
   $$D(c) = \sum_{s \in S} \pi(s)\, D(s), \qquad D(s) = \sum_{b \in \mathbb{B}} \sum_{t \in S} P_b(s,t)\, D(t).$$
2. **Closed-class boundary values (`diffuse_closed`):** *For every closed state $s$, $D(s) = 1$ if $\mathrm{Split}(c,s)$ and $D(s) = 0$ otherwise.*
3. **Exact hitting-time series (`diffuse_eq_hitting`, `hitBefore_tendsto`, `firstEntry_eq`):** *Let $T = \{s \in S : \mathrm{Closed}(c,s) \wedge \mathrm{Split}(c,s)\}$ be the target set of splitting closed states, let $\mathrm{firstEntry}_c(k)$ be the probability that the latent chain enters $T$ for the first time at step $k \ge 0$ (before emitting the $k$-th output bit), and let $\mathrm{hitBefore}_c(k) = \sum_{j < k} \mathrm{firstEntry}_c(j)$. Then*
   $$D(c) = \sum_{k=0}^\infty \mathrm{firstEntry}_c(k) = \lim_{k \to \infty} \mathrm{hitBefore}_c(k).$$
4. **Explicit dyadic convergence rate (`finite_error`, `finite_dyadic`):** *If every positive transition satisfies $P_b(s,t) \ge 2^{-L}$ ($L \in \mathbb{N}$), then setting $m = n-1$, for every precision $r \in \mathbb{N}$ we have*
   $$0 \le D(c) - \mathrm{hitBefore}_c\!\bigl(2^{L m} r m + 1\bigr) \le 2^{-r}.$$

**Proof sketch.** Deleting a single countable union containing all atoms of $\nu_c$ and all prefixed atoms of the component laws transfers cylinder-level mixture linearity to the diffuse complement (`HiddenDiffuse.lean`), establishing (1) even when components share atoms or have identical topological support. On a closed class $C$, either every state splits (so all mass is diffuse by `component_diffuse`, giving $D(s) = 1$) or no state splits (giving $D(s) = 0$). Writing $h(s) = \sum_{k=0}^\infty \mathrm{firstEntry}_s(k) \le D(s)$, the residual $r(s) = D(s) - h(s) \ge 0$ is harmonic on transient states and vanishes on every closed class; a strictly positive maximum of $r$ would propagate along every positive path into a closed class, contradiction (`HiddenHitting.lean`). Finally, from every transient state a shortest path of length at most $m = n-1$ enters some closed class with probability at least $p^m$ where $p = 2^{-L}$, so the transient survival probability after $k m$ steps is at most $(1-p^m)^k \le e^{-k p^m}$; taking $k = 2^{Lm} r$ yields error at most $e^{-r} \le 2^{-r}$ (`HiddenRate.lean`).

---

## 6. Input Representations and Exact Difference-Hierarchy Complexity

Theorem B reduces $\mathrm{Branch}(c)$ to a finite check on the positive-support graph of $c$. When $c$ is given uniformly as part of a computable family $\{c_x\}_{x \in \mathbb{N}}$ on $\mathrm{Fin}\,n$, the algorithmic difficulty of deciding $\mathrm{Branch}(c_x)$ or a strict diffuse-mass threshold $D(c_x) > q$ depends critically on how the transition probabilities are presented.

**Definition 4 (Representations and effective difference hierarchy).**
- *Exact rational codes:* total computable functions $p : \mathbb{N} \times S \to \mathbb{Q}_{\ge 0}$ and $q : \mathbb{N} \times S \times \mathbb{B} \times S \to \mathbb{Q}_{\ge 0}$ giving exact fractions (`rational_computable`).
- *Lower offers (`Lower`):* a single total primitive recursive sequence of rational pairs $(a,b) \mapsto a/(b+1)$ whose supremum equals each entry, with no convergence rate assumed.
- *Fast Cauchy names (`Fast`):* a total computable procedure returning a rational approximation within $2^{-k}$ on input $k$.
- *Difference level $k$ (`Level k`):* a predicate $A \subseteq \mathbb{N}$ lies in $\mathrm{Level}(k)$ (the $k$-th level of the effective Ershov difference hierarchy [13]) if there exist nested c.e. predicates $P_0 \supseteq P_1 \supseteq \dots \supseteq P_k = \emptyset$ such that $A(x) \iff \exists i,\; P_{2i}(x) \wedge \neg P_{2i+1}(x)$—equivalently, $A$ is computable in the limit starting from `false` with at most $k$ mind changes.

**Theorem D (Exact Effective Complexity).** *Fix $n \ge 1$ and let $S = \mathrm{Fin}\,n$.*
1. **Representation equivalence (`fast_iff_lower`, `fast_family`):** *For any family of finite normalized probability rows, admitting uniform fast Cauchy names is equivalent to admitting uniform lower rational offers.*
2. **Exact rational computability (`branch_computable`, `rational_computable`):** *If the positive-support predicates $\pi_x(s) > 0$ and $P_{x,b}(s,t) > 0$ are computable—in particular, for any computable family of exact rational codes—then $\{x : \mathrm{Branch}(c_x)\}$ is computable.*
3. **Exact $(2n-1)$-level completeness (`branch_class`, `diffuse_class`, `diffuse_level`, `diffuse_sharp`):** *For every predicate $A \subseteq \mathbb{N}$ and every rational threshold $q \in \mathbb{Q} \cap [0,1)$, the following are equivalent:*
   - *$A \in \mathrm{Level}(2n-1)$;*
   - *there exists a uniformly computable family $c : \mathbb{N} \to \mathrm{Chain}(\mathrm{Fin}\,n)$ (with `NamedRational` lower/fast names) such that $\forall x,\; \mathrm{Branch}(c_x) \iff A(x)$;*
   - *there exists a uniformly computable family $c : \mathbb{N} \to \mathrm{Chain}(\mathrm{Fin}\,n)$ such that $\forall x,\; D(c_x) > q \iff A(x)$.*
   *Moreover, there is an explicit computable family on $\mathrm{Fin}\,n$ witnessing $D(c_x) > q$ outside $\mathrm{Level}(2n-2)$ (and noncomputable) simultaneously for every $q \in [0,1)$.*
4. **Collapse at fixed sink count (`diffuse_interval`, `diffuse_re`, `branch_re`):** *Let $b(c)$ denote the number of closed communicating classes (sinks) of the full transition graph of $c$ ($1 \le b(c) \le n$). If $a \le b(c_x) \le b$ uniformly, then both $\mathrm{Branch}(c_x)$ and $D(c_x) > q$ lie in $\mathrm{Level}(2(b-a)+1)$. In particular, if $b(c_x)$ is constant, both predicates are computably enumerable (`REPred`).*

**Proof sketch.** For (1), given lower offers on a row summing to $1$, take running maxima and wait until the missing row mass is below $2^{-k}$; every coordinate error is then at most the residual. Conversely, fast approximants certify strict lower comparisons by subtracting $2^{-k}$ (`HiddenFast.lean`). For the upper bound in (3)–(4), observe that adding positive edges cannot increase the global sink count $b(c)$ (`sinks_anti`), and whenever $b(c)$ stays constant, all previously closed states remain closed (`closed_of_equal`) and positive splits persist (`HiddenRank.lean`). Consequently the integer rating $2(n - b(c)) + \mathbf{1}[\mathrm{Branch}(c)]$ is monotone in the positive support diagram, takes values in $\{0, \dots, 2n-1\}$, has uniformly c.e. strict lower cuts, and has odd parity precisely when $\mathrm{Branch}(c)$ holds (`HiddenDecision.lean`). For strict diffuse thresholds $D(c) > q$, each candidate positive subdiagram identifies candidate splitting closed states and evaluates finite-horizon hitting mass using the *actual* input weights; if $b$ drops, the even base $2(n-b)$ already jumps above the old score (`HiddenThreshold.lean`). For the matching lower bound (`HiddenLadder.lean`, `HiddenDiffuseSharp.lean`), start at state $0$ of $\mathrm{Fin}\,n$: at state $i$, a $1$-loop of weight $1/(t+4)$ encodes $P_{2i}$ (witnessed at stage $t$) and a $0$-edge to $i+1$ of weight $1/(t+4)$ encodes $P_{2i+1}$, with residual probability on the $0$-loop. Nesting forces a unique accessible terminal state whose $1$-loop decides membership while forcing $D(c_x) \in \{0,1\}$, realizing every threshold $q \in [0,1)$ simultaneously.

---

## 7. Scope, Limitations, and Mechanized Verification

### 7.1 Scope and External-Validity Limits

- **Individual exceptional histories vs. typical runs.** Theorem A does not contradict Solomonoff's measure-one convergence theorem. For any fixed $\nu_c$-Martin-Löf random sequence $\alpha$, multiplicative dominance $M \ge c_\mu \mu$ and Martin-Löf randomness keep $M(\alpha_{<n})/\mu(\alpha_{<n})$ bounded away from $0$, so forecasts along $\alpha$ cannot approach $0$ at positions where $\mathrm{raw}_\mu$ stays bounded below. The exceptional history $\alpha$ in Theorem A depends on $(M, b, \delta)$.
- **Weak $2$-randomness vs. full $2$-randomness.** The prediction failure holds for jointly random paths including weak $2$-randomness and $\emptyset'$-Schnorr randomness; full $2$-randomness admits positive convergence results [7].
- **Finite state spaces and support knowledge.** The bounds $2n-1$, $n$, and $\mathrm{Level}(2n-1)$ assume a known finite state count $n$ and binary outputs. Applying the finite witness check directly requires a positive-support oracle; without a positive lower bound on nonzero transitions, Theorem D proves that up to $2n-1$ mind changes are unavoidable.

### 7.2 Mechanized Verification in Lean 4.33.0 (`--trust=0`)

Every theorem in Sections 3–6 is verified end-to-end in Lean 4.33.0 with Mathlib `v4.33.0` and zero external packages, zero `sorry`, zero `admit`, zero `native_decide`, zero `unsafe`, and zero custom axioms (`lakefile.toml` enforces `--trust=0` on all libraries). Executing `./run.sh` builds all 155 `Pure` modules plus `Seinari.Audit` and `HiddenMarkovPrediction`, audits every declaration by module of origin (`Pure: 155 modules, 2568 declarations, 1854 theorems; axioms [Quot.sound, Classical.choice, propext]`), prints axioms for 25 headline theorems, and runs `verify_numbers.py` (checking the Countdown chain for $n=1\dots 8$, delayed deterministic splits, the 2-state infinite-posterior example, and dyadic hitting bounds).

| Component | Modules | Verified Entry Theorems |
|---|---|---|
| Core HMM, predictive exit, determinism | `Hidden`, `HiddenLaw`, `HiddenSupport`, `HiddenPredictive`, `HiddenAtoms`, `HiddenDeterministic` | `predictive_iff`, `random_iff_atom`, `deterministic` |
| Bridges, masked replay, conditional merge | `HiddenPeriod`, `HiddenBounds`, `HiddenReserve`, `HiddenSystem`, `HiddenMixture`, `ConditionalMerge`, `MaskedFinal` | `Source.merge`, `joint_mixture` |
| Intrinsic dichotomy & presentation invariance | `HiddenFinal`, `HiddenIntrinsic` | `joint_simultaneous`, `joint_iff`, `gap_iff`, `branch_iff_diffuse`, `countable_support_iff`, `branch_congr`, `diffuse_iff_gap` |
| Finite witnesses & Countdown chain | `HiddenRefine`, `HiddenGraph`, `HiddenSharp` | `short_origin`, `split_iff`, `branch_short`, `same_branch`, `Countdown.exact_length`, `Countdown.optimal` |
| Diffuse mass & hitting-time rate | `HiddenDiffuse`, `HiddenEntry`, `HiddenHitting`, `HiddenRate` | `diffuse_initial`, `diffuse_step`, `diffuse_closed`, `diffuse_eq_hitting`, `hitBefore_tendsto`, `finite_dyadic` |
| Representation & Ershov hierarchy | `HiddenRank`, `HiddenDecision`, `HiddenFast`, `HiddenLadder`, `HiddenThreshold`, `HiddenDiffuseSharp`, `HiddenClassification` | `fast_iff_lower`, `fast_family`, `branch_computable`, `branch_class`, `diffuse_class`, `diffuse_level`, `diffuse_re`, `diffuse_sharp` |

---

## References

1. R. J. Solomonoff, "A formal theory of inductive inference. Part I," *Information and Control*, vol. 7, no. 1, pp. 1–22, 1964. doi:10.1016/S0019-9958(64)90223-2.
2. R. J. Solomonoff, "Complexity-based induction systems: comparisons and convergence theorems," *IEEE Transactions on Information Theory*, vol. 24, no. 4, pp. 422–432, 1978. doi:10.1109/TIT.1978.1055913.
3. P. Martin-Löf, "The definition of random sequences," *Information and Control*, vol. 9, no. 6, pp. 602–619, 1966. doi:10.1016/S0019-9958(66)80018-9.
4. D. Blackwell and L. Dubins, "Merging of opinions with increasing information," *The Annals of Mathematical Statistics*, vol. 33, no. 3, pp. 882–886, 1962. doi:10.1214/aoms/1177704456.
5. M. Hutter and A. Muchnik, "On semimeasures predicting Martin-Löf random sequences," *Theoretical Computer Science*, vol. 382, no. 3, pp. 247–261, 2007. doi:10.1016/j.tcs.2007.03.040 (arXiv:0708.2319).
6. I. Wood, P. Sunehag, and M. Hutter, "(Non-)Equivalence of Universal Priors," arXiv:1111.3854, 2011.
7. T. Lattimore and M. Hutter, "On Martin-Löf (Non-)Convergence of Solomonoff's Universal Mixture," *Theoretical Computer Science*, vol. 588, pp. 2–15, 2015. doi:10.1016/j.tcs.2014.12.004.
8. V. G. Vovk, "On a randomness criterion," *Soviet Mathematics Doklady*, vol. 35, pp. 656–660, 1987.
9. S. M. Huttegger, S. Walsh, and F. Zaffora Blando, "Algorithmic randomness and the weak merging of computable probability measures," arXiv:2504.00440, 2025.
10. A. Paz, *Introduction to Probabilistic Automata*. New York: Academic Press, 1971.
11. W.-G. Tzeng, "A polynomial-time algorithm for the equivalence of probabilistic automata," *SIAM Journal on Computing*, vol. 21, no. 2, pp. 216–227, 1992. doi:10.1137/0221017.
12. S. Kiefer, A. S. Murawski, J. Ouaknine, B. Wachter, and J. Worrell, "Language equivalence for probabilistic automata," in *Proc. CAV 2011*, LNCS 6806, pp. 526–540, 2011. doi:10.1007/978-3-642-22110-1_42.
13. M. Hoyrup and C. Rojas, "On the information carried by programs about the objects they compute," in *Proc. STACS 2015*, LIPIcs 30, pp. 447–459, 2015. doi:10.4230/LIPIcs.STACS.2015.447.
