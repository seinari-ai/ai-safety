# Exact State and Edit Costs of Protected Forgiveness in an Evolved Four-State Prisoner's Dilemma Controller

**Seinari Research**  
December 2026

---

## Abstract

Can a learned finite-state strategy be edited to adopt a targeted safety or behavioral override while preserving its exact legacy reply on every other input history? We resolve this question exactly for `Evolved FSM 4`, a published four-state deterministic Mealy machine evolved for the Iterated Prisoner's Dilemma (Harper et al., 2017). For any positive integer $k \ge 1$, the *protected $k$-forgiveness specification* $F_k$ retains the opening cooperation, requires cooperating on every nonempty opponent history ending in at least $k$ consecutive cooperations, and requires matching `Evolved FSM 4`'s original reply on every other history.

We first extract the complete operational structure of `Evolved FSM 4`: all four states are reachable from the initial state, and `CDCD` is a shortest synchronizing word of length $4$, driving every state to state $1$. Consequently, live state carries zero conserved bits—any mid-match memory edit is erased within four observations—whereas holding transitions fixed and probing $\texttt{CDCD}\cdot w_s\cdot x$ reads out all eight output bits from any unknown cut, separating all $256$ output-table installations. We next prove that across all deterministic finite-state replacements starting fresh without external clocks or history access, the exact minimum number of states realizing $F_k$ is $N(k) = \max(4, 2k+1)$. Forgiveness after one cooperation fits in four states; forgiveness after two consecutive cooperations cannot be achieved by any rewrite of a four-state table and requires at least five states, while general $k \ge 2$ requires $2k+1$ states. Moreover, original state $2$ merges histories `D` and `DC`, obstructing mid-match repair from state $2$ alone without auxiliary trailing-cooperation state ($k$ labels in general; one bit at $k=2$). Finally, pricing each modified legacy `(state, input)` cell as one write while newly added states cost capacity, we characterize the exact memory–write Pareto frontier for every $k \ge 1$: zero writes are impossible; a single write is feasible if and only if total capacity is at least $N(k) + 3$ (forcing `(0, D)` to be the sole modified cell and rendering legacy states $1, 2, 3$ unreachable dead slots); for $k \ge 2$, two writes—modifying only `(2, C)` and `(3, C)`—suffice at the minimal capacity $2k+1$; and for $k=1$, capacities $4$, $5$–$6$, and $\ge 7$ require exactly $3$, $2$, and $1$ write respectively. All theorems are mechanized universally for arbitrary $k \ge 1$ in standalone Lean 4.33.0 under `--trust=0` using only standard axioms, and cross-checked exhaustively across $k = 1, \dots, 64$ ($4{,}225$ minimal states and $25{,}740$ reachable transitions with zero disagreements).

---

## 1. Introduction

When an engineer modifies a deployed learned policy to enforce a new behavioral rule—for example, overriding a refusal, inserting a safety boundary, or adding a forgiveness trigger—the edit rarely operates in a vacuum. Typically, the operator wants to preserve the controller's legacy decisions everywhere outside the newly specified trigger region. In large neural systems, assessing whether a localized weight edit can achieve a protected behavioral specification without collateral regressions or added internal capacity is largely empirical. In a finite-state sequential controller, however, the exact structural price of a protected repair—both in **internal state capacity** and in **number of edited legacy rules**—can be determined mathematically without approximation.

This paper establishes the exact state and edit costs of a concrete protected-repair problem on a published learned controller: Marc Harper's `Evolved FSM 4` for the Iterated Prisoner's Dilemma [Harper et al., 2017]. `Evolved FSM 4` was obtained by evolutionary reinforcement learning against a broad tournament corpus and is archived in the public Axelrod-Python library [Axelrod-Python, commit `d535a747`]. It is a four-state deterministic Mealy machine over the binary alphabet $\{C, D\}$ (cooperate, defect) that opens with `C` in state `0` and selects each subsequent move solely from its current memory state and the opponent's immediately preceding move.

For any integer threshold $k \ge 1$, we impose the **protected $k$-forgiveness specification** $F_k$:
1. Preserve the opening move `C`.
2. On every nonempty opponent history $w \in \{C, D\}^+$ ending in at least $k$ consecutive `C` moves, emit `C`.
3. On every other nonempty opponent history $w \in \{C, D\}^+$, emit the exact reply that `Evolved FSM 4` emits on $w$.

At first glance, `Evolved FSM 4` appears easy to patch: at $k = 1$, simply flipping three `C`-column output bits in its existing four-state table implements $F_1$ with no extra memory. At $k = 2$, however, the problem changes qualitatively. After observing `D`, `Evolved FSM 4` enters state `2`; after observing `DC`, it stays in state `2` via a self-loop `(2, C) -> (2, D)`. If the opponent plays `C` next, the history `D` becomes `DC`—where the legacy defection `D` must be preserved—whereas the history `DC` becomes `DCC`—where cooperation `C` is required. Protecting the old answer on the first cooperation after defection is what forces new memory.

### Main results

1. **Synchronizing reset and 8-bit operational quotient (Theorem A, Section 3).** All four states of `Evolved FSM 4` are reachable from state `0`, and `CDCD` is a shortest synchronizing word of length $4$, sending every state to state `1`. Hence live state carries zero conserved bits (any transient memory edit is erased in at most four observations). With transitions held fixed and the eight output bits allowed to vary freely, the eight preset probes $\texttt{CDCD}\cdot w_s\cdot x$ read out every output bit from any unknown starting cut, separating all $256$ output-table installations. For $k = 1$ on the fixed transition graph, flipping the `C`-outputs of states `1, 2, 3` is the unique valid output table.
2. **Exact minimum state count $N(k) = \max(4, 2k+1)$ (Theorem B, Section 4).** Across all deterministic finite-state replacements starting fresh and reading one opponent move per step without external clocks or history access, the exact minimum state count realizing $F_k$ is $N(k) = \max(4, 2k+1)$ for every $k \ge 1$. At $k = 2$, no rewrite of any four-state table can realize $F_2$; five states are necessary and sufficient. At $k = 3$, seven states are required, and in general $2k+1$ states for every $k \ge 2$. Furthermore, original state `2` merges `D` and `DC`, so mid-match initialization from state `2` alone is impossible for $k \ge 2$ without auxiliary trailing-cooperation information (one bit at $k = 2$, and $k$ distinct auxiliary labels in general).
3. **Exact memory–write Pareto frontier (Theorem C, Section 5).** Considering table-preserving repairs on state space $\{0, \dots, m-1\}$ ($m \ge 4$) initialized at state `0`, where modifying a legacy cell `(s, x) ∈ {0,1,2,3} × {C,D}` (either its next state, its output, or both) costs $1$ write while fresh states $s \ge 4$ cost capacity rather than writes:
   - Zero writes are impossible for every $k \ge 1$.
   - A single write is feasible if and only if $m \ge \max(4, 2k+1) + 3$. Whenever a 1-write repair exists, the single edited cell is forced to be `(0, D)`, leaving legacy states `1, 2, 3` as unreachable dead slots.
   - For every $k \ge 2$, two writes—changing only `(2, C)` and `(3, C)`—attain the minimum state count $2k+1$. Hence capacities $2k+1, 2k+2, 2k+3$ require exactly $2$ writes, and capacity $\ge 2k+4$ permits $1$ write.
   - For $k = 1$, capacity $4$ requires $3$ writes, capacities $5$ and $6$ require $2$ writes (by cloning state `3` into slot `4`), and capacity $\ge 7$ permits $1$ write.

### Relation to prior work

Our proof uses classical tools from sequential machine theory—Mealy machines [Mealy, 1955], black-box identification experiments [Moore, 1956], right-congruence state lower bounds [Nerode, 1958], partition-refinement minimization [Hopcroft, 1971; Renkin et al., 2022], and synchronizing automata [Volkov, 2022]—together with the problem formulation of minimal reactive repair [Baumeister, Finkbeiner, and Torfah, 2020]. While Baumeister et al. introduce SAT-based minimal repair algorithms for general temporal-logic specifications and Moore systems, we derive the exact closed-form state law $N(k) = \max(4, 2k+1)$ and complete memory–write Pareto frontier for a concrete evolved tournament controller [Harper et al., 2017] under an exact legacy-preservation constraint. Full verified citations appear in `LITERATURE.md`.

### Formal verification and scope boundaries

Every theorem in Sections 3–5 is proved universally for arbitrary $k \ge 1$ in standalone Lean 4.33.0 (`--trust=0`, zero external dependencies) and kernel-replayed with `leanchecker`; the `Audit.lean` check verifies 4 modules, 425 declarations, and 331 theorem declarations with zero custom axioms and zero `sorry` (transitive axiom dependencies restricted to `propext`, `Classical.choice`, and `Quot.sound`). In addition, `check.mjs` independently runs partition-refinement minimization and reachable product equivalence across $k = 1, \dots, 64$ ($4{,}225$ minimal states and $25{,}740$ reachable transitions, zero disagreements).

We state our scope limits explicitly:
- **Behavioral contract, not payoff or motive:** "Forgiveness" names the formal transducer map $F_k$. Whether $F_k$ raises tournament payoffs against a given opponent pool or reflects an internal motive requires separate evidence.
- **Fixed-history comparison:** Policies are compared on identical observed opponent move sequences $w \in \{C, D\}^+$. Against an adaptive live opponent, altering a reply can change subsequent opponent moves.
- **Deterministic single-symbol controllers:** State lower bounds hold over all deterministic Mealy machines reading one opponent symbol per step without side channels (external clocks, history tapes, or shared memory).

---

## 2. Formal Model and Specification

Let $\Sigma = \{C, D\}$ be the binary move alphabet of the Iterated Prisoner's Dilemma, where $C$ denotes cooperation and $D$ denotes defection.

**Definition 1 (Deterministic Mealy machine).** A *deterministic $n$-state Mealy machine* $M = (Q, q_0, \delta, \lambda)$ over $\Sigma$ consists of a finite state set $Q = \{0, \dots, n-1\}$, an initial state $q_0 \in Q$, a transition map $\delta : Q \times \Sigma \to Q$, and an output map $\lambda : Q \times \Sigma \to \Sigma$. Extend $\delta$ iteratively to words $w \in \Sigma^*$ by $\delta^*(q, \varepsilon) = q$ and $\delta^*(q, xw) = \delta^*(\delta(q, x), w)$. On any nonempty opponent history $wx \in \Sigma^+$ (with prefix $w \in \Sigma^*$ and final symbol $x \in \Sigma$), the reply emitted at the last step from state $q$ is
$$\lambda^*(q, w, x) := \lambda(\delta^*(q, w), x).$$

**Definition 2 (`Evolved FSM 4`).** Marc Harper's `Evolved FSM 4` [Harper et al., 2017; Axelrod-Python commit `d535a747`, lines 672–705] opens with $C$ in state $0$ and is given by the $4$-state Mealy machine $M_0 = (\{0,1,2,3\}, 0, \delta_0, \lambda_0)$ defined in Table 1.

| State $s$ | Input $C$: $(\delta_0(s, C), \lambda_0(s, C))$ | Input $D$: $(\delta_0(s, D), \lambda_0(s, D))$ | Outputs on $D, DD, DDD$ |
| :---: | :---: | :---: | :---: |
| `0` | `(0, C)` | `(2, D)` | `D, C, C` |
| `1` | `(3, D)` | `(0, C)` | `C, D, C` |
| `2` | `(2, D)` | `(1, C)` | `C, C, D` |
| `3` | `(3, D)` | `(1, D)` | `D, C, D` |

*Table 1: Transition and output table of `Evolved FSM 4`, together with the three-step output signature emitted on $D$, $DD$, and $DDD$ from each state. Notice that the four `DDD` signatures (`DCC`, `CDC`, `CCD`, `DCD`) are pairwise distinct.*

In the published implementation (`FSMPlayer`, lines 68–126), the binary move choice is stored directly as a discrete bit per `(state, input)` cell with no numeric utility, value function, or explicit opponent model. Cutting a match immediately before reading the next opponent symbol, the pair `(T, s)` consisting of the installed table `T` and current state `s` is a complete invariant of the controller's future replies.

**Definition 3 (Trailing cooperation count and protected $k$-forgiveness).** For any word $w \in \Sigma^*$, define $\operatorname{tr}_C(w) \in \mathbb{N}$ recursively from the left by $\operatorname{tr}_C(\varepsilon) = 0$, $\operatorname{tr}_C(wC) = \operatorname{tr}_C(w) + 1$, and $\operatorname{tr}_C(wD) = 0$. For any integer threshold $k \ge 1$, the *protected $k$-forgiveness specification* $F_k : \Sigma^* \times \Sigma \to \Sigma$ is
$$F_k(w, x) := \begin{cases} C & \text{if } \operatorname{tr}_C(wx) \ge k, \\ \lambda_0^*(0, w, x) & \text{otherwise.} \end{cases}$$
A deterministic Mealy machine $M$ *realizes* $F_k$ if $\lambda_M^*(q_0, w, x) = F_k(w, x)$ for all $w \in \Sigma^*$ and $x \in \Sigma$ (with opening move $C$ kept unchanged).

Observe two immediate consequences of Definition 3 for every $k \ge 1$:
- **All $D$-replies are protected:** Since $\operatorname{tr}_C(wD) = 0 < k$, we have $F_k(w, D) = \lambda_0^*(0, w, D)$ for every prefix $w \in \Sigma^*$.
- **Reachability invariants of $M_0$:** By inspecting Table 1, state $1$ is entered only on input $D$ (from states $2$ and $3$), while state $3$ is entered only on input $C$ (from states $1$ and $3$). Hence for every history $w \in \Sigma^*$:
  $$\delta_0^*(0, w) = 1 \implies \operatorname{tr}_C(w) = 0, \qquad \delta_0^*(0, w) = 3 \implies \operatorname{tr}_C(w) \ge 1. \tag{1}$$

---

## 3. Live-State Reset and Complete Operational Quotient

Before asking how many states are needed to repair `Evolved FSM 4`, we characterize what information can persist in its live state versus its installed transition-and-output table.

**Theorem A (Shortest synchronizing word, zero conserved bits, and 8-bit operational quotient).** *For `Evolved FSM 4` ($M_0$):*
1. *Reachability:* All four states $\{0, 1, 2, 3\}$ are reachable from state $0$ via $\varepsilon \mapsto 0$, $D \mapsto 2$, $DD \mapsto 1$, and $DDC \mapsto 3$.
2. *Shortest synchronizing word:* The word $\texttt{CDCD}$ drives every state $s \in \{0, 1, 2, 3\}$ to state $1$, and no word of length $\le 3$ synchronizes all four states.
3. *Zero conserved live-state bits:* Every function $f : \{0, 1, 2, 3\} \to \mathcal{X}$ conserved along all transitions ($f(\delta_0(s, x)) = f(s)$ for all $s, x$) is constant.
4. *Complete operational quotient on fixed transitions:* Let $w_0 = D$, $w_1 = \varepsilon$, $w_2 = DD$, $w_3 = C$. For any installed 8-bit output table $o : \{0, 1, 2, 3\} \times \Sigma \to \Sigma$ on the fixed transition map $\delta_0$ and any unknown starting cut $s_0 \in \{0, 1, 2, 3\}$, the eight preset probes $\texttt{CDCD}\cdot w_s \cdot x$ satisfy
   $$\lambda_{(\delta_0, o)}^*(s_0, \texttt{CDCD}\cdot w_s, x) = o(s, x) \qquad \forall s \in \{0,1,2,3\},\; x \in \Sigma.$$
   Thus these eight binary probes separate all $2^8 = 256$ output-table installations from any cut without observing internal state.
5. *Uniqueness at $k = 1$ on fixed transitions:* An output table $o$ on $\delta_0$ realizes $F_1$ if and only if $o(s, C) = C$ and $o(s, D) = \lambda_0(s, D)$ for all $s \in \{0, 1, 2, 3\}$—that is, flipping exactly the three cells $(1, C), (2, C), (3, C)$.

*Proof.*
(1) Direct trace from Table 1: $\delta_0^*(0, \varepsilon) = 0$, $\delta_0^*(0, D) = 2$, $\delta_0^*(0, DD) = 1$, $\delta_0^*(0, DDC) = 3$.
(2) Tracking the image of the full state set $\{0,1,2,3\}$ under $\texttt{CDCD}$ yields
$$\{0,1,2,3\} \xrightarrow{C} \{0,2,3\} \xrightarrow{D} \{1,2\} \xrightarrow{C} \{2,3\} \xrightarrow{D} \{1\}.$$
Thus $\delta_0^*(s, \texttt{CDCD}) = 1$ for every $s \in \{0,1,2,3\}$. Exhaustive evaluation over all $1 + 2 + 4 + 8 = 15$ words of length $\le 3$ confirms that every word of length $\le 3$ leaves at least two distinct states in its image (mechanized in `no_shorter_sync_word`).
(3) By induction on word length, $f(\delta_0^*(s, w)) = f(s)$ for all $s$ and $w$. Evaluating at $w = \texttt{CDCD}$ gives $f(s) = f(\delta_0^*(s, \texttt{CDCD})) = f(1) = f(\delta_0^*(0, \texttt{CDCD})) = f(0)$.
(4) Starting from any $s_0$, $\texttt{CDCD}$ resets the machine to state $1$. From state $1$, Table 1 routes $\delta_0^*(1, D) = 0$, $\delta_0^*(1, \varepsilon) = 1$, $\delta_0^*(1, DD) = 2$, and $\delta_0^*(1, C) = 3$. Applying $x$ then emits $o(s, x)$ directly.
(5) Setting $o_1(s, C) = C$ and $o_1(s, D) = \lambda_0(s, D)$ trivially satisfies $F_1$ since $\operatorname{tr}_C(wC) \ge 1$ and $\operatorname{tr}_C(wD) = 0$. Conversely, any $o$ realizing $F_1$ agrees with $o_1$ on all eight probes $\texttt{CDCD}\cdot w_s\cdot x$ from state $0$, so $o = o_1$ by Part (4). $\square$

Theorem A has an immediate operational consequence for controller intervention: a transient state-register overwrite (changing $s$ without editing the table) is erased within four observations by $\texttt{CDCD}$, and from state $1$ the continuation `DDCC` passes through $0 \to 2 \to 2$ and still answers a second consecutive `C` with `D`. Conversely, the eight preset probes provide an exact black-box identification experiment in the sense of Moore [1956] for all $256$ output reassignments on the learned transition graph.

---

## 4. Exact Minimum State Count: $N(k) = \max(4, 2k+1)$

We now lift the restriction to fixed transitions and allow an arbitrary deterministic finite-state replacement $M = (\{0, \dots, n-1\}, q_0, \delta, \lambda)$.

**Theorem B (Exact minimal state count).** *For every integer $k \ge 1$:*
1. *Lower bound:* Every deterministic Mealy machine $M$ on $n$ states realizing $F_k$ satisfies
   $$n \ge N(k) := \max(4, 2k+1).$$
2. *Upper bound:* There exists a deterministic Mealy machine $M_k$ on exactly $N(k)$ states realizing $F_k$.

In particular, $N(1) = 4$, $N(2) = 5$, $N(3) = 7$, and in general $N(k) = 2k+1$ for all $k \ge 2$.

*Proof of lower bound (Myhill–Nerode witness separation).*
First suppose any two opponent histories $w_1, w_2 \in \Sigma^*$ reach the same state in a machine $M$ realizing $F_k$: $\delta_M^*(q_0, w_1) = \delta_M^*(q_0, w_2)$. We claim they must reach the same parent state in $M_0$, i.e., $\delta_0^*(0, w_1) = \delta_0^*(0, w_2)$. Indeed, for any suffix $u \in \{\varepsilon, D, DD\}$, because all $D$-replies are protected by $F_k$,
$$\lambda_0^*(\delta_0^*(0, w_1), u, D) = F_k(w_1 u, D) = \lambda_M^*(\delta_M^*(q_0, w_1), u, D) = \lambda_M^*(\delta_M^*(q_0, w_2), u, D) = \lambda_0^*(\delta_0^*(0, w_2), u, D).$$
By Table 1, the four states $\{0, 1, 2, 3\}$ have pairwise distinct output triples on $(D, DD, DDD)$ (`DCC`, `CDC`, `CCD`, `DCD`), forcing $\delta_0^*(0, w_1) = \delta_0^*(0, w_2)$.

For $k = 1$, the four histories $\{\varepsilon, DD, D, DDC\}$ reach the four distinct parent states $\{0, 1, 2, 3\}$, so they must map to four distinct states in $M$; hence $n \ge 4$.

For $k \ge 2$, define the family of $2k + 1$ witness histories:
$$\mathcal{W}_k := \{\varepsilon,\; DD\} \;\cup\; \{D C^i : 0 \le i \le k-1\} \;\cup\; \{DD C^j : 1 \le j \le k-1\}.$$
Their parent states in $M_0$ are:
- $\varepsilon \mapsto 0$ ($1$ witness),
- $DD \mapsto 1$ ($1$ witness),
- $D C^i \mapsto 2$ for $0 \le i \le k-1$ ($k$ witnesses, since state $2$ has a $C$ self-loop),
- $DD C^j \mapsto 3$ for $1 \le j \le k-1$ ($k-1$ witnesses, since $1 \xrightarrow{C} 3$ and state $3$ has a $C$ self-loop).

Total cardinality is $1 + 1 + k + (k - 1) = 2k + 1$. We prove that all $2k + 1$ witnesses reach pairwise distinct states in $M$:
- Any two witnesses from different parent states are already separated by one of $\{D, DD, DDD\}$ as shown above.
- Consider two witnesses $D C^{r_1}$ and $D C^{r_2}$ in parent state $2$ with $0 \le r_1 < r_2 \le k-1$. Append the cooperation run $u = C^{k - 1 - r_2}$ followed by final input $C$. For $D C^{r_2}$, the trailing cooperation count becomes $r_2 + (k - 1 - r_2) + 1 = k$, so $F_k(D C^{r_2} u, C) = C$. For $D C^{r_1}$, the trailing cooperation count is $r_1 + (k - 1 - r_2) + 1 = k - (r_2 - r_1) < k$, while $M_0$ remains on state $2$'s $C$ self-loop and emits $\lambda_0(2, C) = D$; hence $F_k(D C^{r_1} u, C) = D \ne C$. Therefore $\delta_M^*(q_0, D C^{r_1}) \ne \delta_M^*(q_0, D C^{r_2})$.
- Identically, for two witnesses $DD C^{r_1}$ and $DD C^{r_2}$ in parent state $3$ with $1 \le r_1 < r_2 \le k-1$, appending $u = C^{k - 1 - r_2}$ and final input $C$ forces $F_k(DD C^{r_2} u, C) = C$ while $F_k(DD C^{r_1} u, C) = \lambda_0(3, C) = D$.

Thus $\delta_M^*(q_0, \cdot)$ injects $\mathcal{W}_k$ into $\{0, \dots, n-1\}$, proving $n \ge 2k+1$ by the finite pigeonhole principle (`fin_le_of_inj`).

*Proof of upper bound (explicit construction).*
For $k = 1$, the 4-state output-flipped machine of Theorem A(5) realizes $F_1$.

For $k \ge 2$, define the $(2k+1)$-state machine $M_k$ with abstract state labels
$$Q_k := \{0,\; 1\} \;\cup\; \{2_0, 2_1, \dots, 2_{k-1}\} \;\cup\; \{3_1, \dots, 3_{k-1}\},$$
initialized at $0$. In concrete integer indices $\{0, \dots, 2k\}$, we place legacy slots $0 \mapsto 0$, $1 \mapsto 1$, $2 \mapsto 2_0$, $3 \mapsto 3_1$, fresh slots $3 + r \mapsto 2_r$ ($1 \le r \le k-1$), and fresh slots $k + 1 + r \mapsto 3_r$ ($2 \le r \le k-1$). Define the transitions and outputs of $M_k$ from a label carrying parent state $s \in \{0,1,2,3\}$ and tracked count $c$ (where $c = 0$ on $0, 1$ and $c = r$ on $2_r, 3_r$):
- **On input $D$:** reset count to $0$, transition to $\delta_0(s, D)$ (encoding state $2$ as $2_0$), and emit $\lambda_0(s, D)$.
- **On input $C$:**
  - From $0$: stay in $0$, emit $C$ (note $\lambda_0(0, C) = C$ already agrees with forgiveness).
  - From $1$: transition to $3_1$, emit $D$ (by invariant (1), every history reaching parent state $1$ has $\operatorname{tr}_C(w) = 0$, so after one $C$ the trailing count is $1 < k$, and $\lambda_0(1, C) = D$).
  - From $s_r$ ($s \in \{2, 3\}$): transition to $s_{\min(r+1, k-1)}$, and emit $C$ if $r = k - 1$ (equivalently $r + 1 \ge k$) and $D$ otherwise.

By induction on history length (`minRepair_run`), after any history $w \in \Sigma^*$ the state of $M_k$ satisfies the exact forward-simulation invariant:
1. Erasing subscripts recovers $\delta_0^*(0, w)$.
2. Whenever $\delta_0^*(0, w) \in \{2, 3\}$, the subscript equals $\min(k - 1, \operatorname{tr}_C(w))$.

Because $\min(k - 1, \operatorname{tr}_C(w)) + 1 \ge k \iff \operatorname{tr}_C(w) + 1 \ge k$ and all $D$-transitions preserve $\lambda_0$, $M_k$ matches $F_k(w, x)$ on every nonempty history $wx \in \Sigma^+$ (`minRepair_realizes`). $\square$

### Concrete minimal 5-state repair at $k = 2$

Instantiating $M_2$ yields the five-state table shown in Table 2, reusing states `0, 1`, interpreting legacy states `2, 3` as `2₀, 3₁`, and adding one fresh state `4` (`2₁`). Only **two** legacy cells change: `(2, C): (2, D) → (4, D)` and `(3, C): (3, D) → (3, C)`.

| State | Label | Input $C$: $(\delta, \lambda)$ | Input $D$: $(\delta, \lambda)$ | Legacy status |
| :---: | :---: | :---: | :---: | :--- |
| `0` | `0` | `(0, C)` | `(2, D)` | Unchanged |
| `1` | `1` | `(3, D)` | `(0, C)` | Unchanged |
| `2` | `2₀` | **`(4, D)`** | `(1, C)` | `(2, C)` modified |
| `3` | `3₁` | **`(3, C)`** | `(1, D)` | `(3, C)` modified |
| `4` | `2₁` | `(4, C)` | `(1, C)` | New state (`2₁`) |

*Table 2: Minimal 5-state repair $M_2$ for protected 2-forgiveness ($k = 2$). Modified legacy entries are shown in bold. On `DCC`, replies change from `DDD` to `DDC`; on `DCD`, replies remain `DDC`. Even after an arbitrarily long repaired run `D C^m`, the subsequent reply to `D` preserves `Evolved FSM 4`'s exact answer `C` (`4 → 1` emitting `C`).*

### Mid-match initialization obstruction

Notice that even if an operator installs the minimal 5-state machine $M_2$ *mid-match* while `Evolved FSM 4` is currently sitting in state `2`, state `2` alone does not contain enough information to initialize $M_2$: both `D` and `DC` reach state `2` in $M_0$, yet `F_2(D, C) = D` while `F_2(DC, C) = C` (`mid_match_state2_obstruction`). Initializing $M_2$ mid-match from state `2` requires one auxiliary bit (whether the immediately preceding opponent move was `C`); for general $k \ge 2$, state `2` requires $k$ auxiliary labels $\{2_0, \dots, 2_{k-1}\}$ (and state `3` requires $k - 1$ labels $\{3_1, \dots, 3_{k-1}\}$). Undoing the $k = 2$ repair mid-match, by contrast, is lossless: projecting state `4` back onto state `2` and restoring the two legacy cells recovers `Evolved FSM 4`'s exact continuation on every future history.

---

## 5. Exact Memory–Write Pareto Frontier

In hardware tables, firmware patches, or constrained policy surgery, modifying existing legacy rules and allocating fresh states can carry different costs. We formalize this tradeoff directly.

**Definition 4 (Table-preserving repair and write count).** Let $m \ge 4$. A *table-preserving repair of capacity $m$* is a deterministic Mealy machine $M = (\{0, \dots, m-1\}, 0, \delta, \lambda)$ retaining initial state $0$. Its *legacy write count* is the number of cells in $\{0,1,2,3\} \times \{C, D\}$ whose next state, output, or both differ from `Evolved FSM 4`:
$$e(M) := \bigl|\{(s, x) \in \{0,1,2,3\} \times \Sigma : (\delta(s, x), \lambda(s, x)) \ne (\delta_0(s, x), \lambda_0(s, x))\}\bigr|.$$
Entries of freshly allocated states $s \in \{4, \dots, m-1\}$ count toward state capacity $m$, not legacy writes.

**Theorem C (Exact memory–write Pareto frontier).** *For every integer threshold $k \ge 1$ and capacity $m \ge 4$:*
1. *Zero writes impossible:* Every capacity-$m$ repair realizing $F_k$ has $e(M) \ge 1$.
2. *Exact 1-write capacity law:* A capacity-$m$ repair realizing $F_k$ with $e(M) = 1$ exists if and only if
   $$m \ge N(k) + 3 = \max(4, 2k+1) + 3.$$
   Moreover, in every 1-write repair, the sole modified legacy cell is `(0, D)`, and legacy states `{1, 2, 3}` are unreachable dead slots.
3. *Frontier for $k \ge 2$:*
   - $m < 2k+1$: no repair exists.
   - $2k+1 \le m \le 2k+3$: the minimum write count is exactly $2$, attained at $m = 2k+1$ by $M_k$ (editing only `(2, C)` and `(3, C)`).
   - $m \ge 2k+4$: the minimum write count is $1$.
4. *Frontier for $k = 1$:*
   - $m = 4$: the minimum write count is exactly $3$, attained by flipping `(1, C), (2, C), (3, C)`.
   - $m \in \{5, 6\}$: the minimum write count is exactly $2$, attained at $m = 5$ by cloning state `3` into slot `4` and editing only `(1, C) → (4, C)` and `(2, C) → (2, C)`.
   - $m \ge 7$: the minimum write count is $1$.

*Proof.*
(1) If $e(M) = 0$, then cells `(0, D)` and `(2, C)` are unchanged, so on $D C^k$ the machine enters state $2$ and loops on `(2, C)` emitting $D$, violating $F_k(D C^{k-1}, C) = C$ (`zero_edits_impossible`).

(2) *Necessity (`one_edit_capacity_lower_bound`):* Suppose $M$ realizes $F_k$ with $e(M) = 1$. Consider the two legacy trajectories:
- On $D C^k$, $M_0$ traverses the legacy cells $\{(0, D),\; (2, C)\}$ and emits $D$ at the last step, whereas $F_k$ requires $C$.
- On $DD C^k$, $M_0$ traverses the legacy cells $\{(0, D),\; (2, D),\; (1, C),\; (3, C)\}$ and emits $D$ at the last step, whereas $F_k$ requires $C$.

Their cell sets intersect in the single cell $\{(0, D)\}$. If `(0, D)` were unchanged, then whichever path avoided the sole edited cell would remain faithful to $M_0$ and emit $D$ on its final $C$, a contradiction. Hence `(0, D)` **must** be the unique edited legacy cell, and all seven remaining legacy cells—in particular `(1, C)`, `(2, C)`, and `(3, C)`—are untouched.

Now observe that in any machine realizing $F_k$, every reachable state $q = \delta_M^*(0, w)$ must emit $C$ at the end of $C^k$ (since $\operatorname{tr}_C(w C^k) \ge k$). However, with `(1, C) = (3, D)`, `(2, C) = (2, D)`, and `(3, C) = (3, D)` all untouched:
- starting at `2`, reading $C^k$ stays in `2` and emits `D`;
- starting at `3`, reading $C^k$ stays in `3` and emits `D`;
- starting at `1`, reading $C^k$ emits `D` immediately if $k = 1$, or transitions to `3` and loops in `3` emitting `D` if $k \ge 2$.

Therefore none of the legacy states `{1, 2, 3}` can be reachable from `0` in $M$. All $N(k)$ pairwise Myhill–Nerode inequivalent witness histories from Theorem B must map into $\{0, \dots, m-1\} \setminus \{1, 2, 3\}$, which has cardinality $m - 3$. By `fin_le_of_inj`, $N(k) \le m - 3$, i.e., $m \ge N(k) + 3$.

*Sufficiency (`one_edit_exact_capacity`):* Take any minimal $N(k)$-state realization $B$ satisfying $B.\mathrm{init} = 0$, $\delta_B(0, C) = 0$, $\lambda_B(0, C) = C$, and $\delta_B(0, D) \ne 0$ (namely `withOut k1Out` for $k = 1$ and $M_k$ for $k \ge 2$). Embed $B$ into $\{0, \dots, N(k)+2\}$ by mapping $0 \mapsto 0$ and every nonzero state $q \in \{1, \dots, N(k)-1\}$ to $q + 3$, while preserving `Evolved FSM 4`'s exact legacy rows on `{1, 2, 3}` (`liftToOneEdit`). On state `0`, cell `(0, C) = (0, C)` is unchanged and only cell `(0, D)` is redirected to $\delta_B(0, D) + 3 \ge 4$. Hence $e(M) = 1$, and forward simulation along $0 \mapsto 0$, $q \ne 0 \mapsto q + 3$ proves that the lifted machine realizes $F_k$.

(3) For $k \ge 2$, Theorem B rules out $m < 2k+1$, Part (2) rules out $e(M) = 1$ for $m \le 2k+3$ and attains $e(M) = 1$ for $m \ge 2k+4$, and direct inspection of $M_k$ (`minRepair_editCount`) shows that its legacy rows `0, 1` and cells `(2, D), (3, D)` are identical to `Evolved FSM 4`, while only `(2, C)` and `(3, C)` differ—giving $e(M_k) = 2$ at $m = 2k+1$.

(4) For $k = 1$, at $m = 4$ any unchanged legacy cell `(s, C)` for $s \in \{1, 2, 3\}$ makes state $s$ emit $D$ on input $C$, violating $F_1(w, C) = C$ and rendering $s$ unreachable; the remaining $\le 3$ states cannot accommodate the $4$ witnesses of Theorem B. Hence all three cells `(1, C), (2, C), (3, C)` must be modified, forcing $e(M) \ge 3$ (`k1_capacity4_requires_three_edits`), attained by `k1Out`. At $m = 5$, cloning state `3` into fresh slot `4` with `(4, C) = (4, C)` and `(4, D) = (1, D)`, redirecting `(1, C) → (4, C)`, and flipping `(2, C) → (2, C)` leaves slot `3` untouched (dead) and uses exactly $2$ legacy writes (`k1TwoEdit_correct`); leaving slot `5` unused extends this to $m = 6$, while Part (2) proves $e(M) = 1$ requires $m \ge 7$. $\square$

| Threshold $k$ | Impossible ($m$) | 3 writes ($m$) | 2 writes ($m$) | 1 write ($m$) |
| :---: | :---: | :---: | :---: | :---: |
| $k = 1$ | $m \le 3$ | $m = 4$ | $m \in \{5, 6\}$ | $m \ge 7$ |
| $k = 2$ | $m \le 4$ | — | $m \in \{5, 6, 7\}$ | $m \ge 8$ |
| $k = 3$ | $m \le 6$ | — | $m \in \{7, 8, 9\}$ | $m \ge 10$ |
| General $k \ge 2$ | $m \le 2k$ | — | $2k+1 \le m \le 2k+3$ | $m \ge 2k+4$ |

*Table 3: Exact minimum number of legacy `(state, input)` cell writes required to realize protected $k$-forgiveness $F_k$ as a function of total state capacity $m$. Buying three extra dead slots drops the required write count from $2$ to $1$ for every $k \ge 2$ (and from $2$ to $1$ at $m = 7$ for $k = 1$).*

This exhibits a sharp structural phenomenon in controller repair: **memory buys write sparsity through dead-slot routing**. At $k = 2$, four slots are impossible, five through seven require two writes, and eight suffice for a single write—where three legacy slots (`1, 2, 3`) remain untouched solely to keep the write count at one while carrying zero live behavior.

---

## 6. Mechanized Formalization and Exhaustive Computational Cross-Check

All theorems above are verified by two independent artifacts shipped in this repository and executed end-to-end by `./run.sh`:

1. **Standalone Lean 4.33.0 formalization (`--trust=0`, zero external dependencies).**
   - `TeachingForgiveness/Model.lean`: defines `Move`, `Mealy`, `fsm4`, `trailingC`, `protectedSpec`, and `Realizes`, and proves Theorem A (`fsm4_reachable`, `cdcd_synchronizes`, `no_shorter_sync_word`, `zero_conserved_bits`, `operational_quotient_readout`, `operational_quotient_injective`, `k1_fixed_graph_realizes`, `k1_fixed_graph_unique`).
   - `TeachingForgiveness/MinimalState.lean`: proves a self-contained finite pigeonhole lemma (`fin_le_of_inj`), constructs the witness family $\mathcal{W}_k$ and minimal machine $M_k$, and proves Theorem B universally for all $k \ge 1$ (`min_states_lower_bound`, `minRepair_realizes`, `exact_min_states`) plus the mid-match state-2 obstruction (`mid_match_state2_obstruction`).
   - `TeachingForgiveness/EditTradeoff.lean`: defines `legacyEditCount` and `liftToOneEdit` and proves Theorem C universally for all $k \ge 1$ (`zero_edits_impossible`, `one_edit_capacity_lower_bound`, `one_edit_exact_capacity`, `minRepair_editCount`, `k1_capacity4_requires_three_edits`, `k1TwoEdit_correct`, `k2_headline`).
   - `Audit.lean` and stock `leanchecker`: verify 4 `TeachingForgiveness` modules, 425 declarations, and 331 theorem declarations with zero custom axioms, zero `sorry`, and transitive axiom dependencies restricted to `propext`, `Classical.choice`, and `Quot.sound`.

2. **Exhaustive finite-graph cross-check (`check.mjs`).**
   For every threshold $k = 1, \dots, 64$, `check.mjs` independently constructs the full reachable product automaton pairing `Evolved FSM 4` with a trailing-`C` counter capped at $k$, runs iterative partition-refinement Mealy minimization [Hopcroft, 1971], asserts that the resulting minimal state count equals $\max(4, 2k+1)$ at every $k$ (totaling $4 + \sum_{k=2}^{64} (2k+1) = 4{,}225$ minimal states), and verifies bisimulation equivalence against the repaired designs (3 designs at $k=1$: minimal/3-write, 2-write, 1-write; and 2 designs at each $k \in \{2,\dots,64\}$: minimal/2-write and 1-write) across every reachable state pair and input symbol—checking **25,740 transitions with zero disagreements**.

---

## 7. Discussion and Limitations

The protected-forgiveness problem on `Evolved FSM 4` serves as a clean, completely analyzable benchmark for behavioral-preservation edits in learned sequential policies:

- **Why protection, not override alone, drives memory cost:** Unconditionally cooperating after one `C` fits inside four states because `Evolved FSM 4` does not need to distinguish `D` from `DC`. Requiring $k \ge 2$ while protecting the legacy defection on `DC` splits the self-loop states `2` and `3` into $k$ and $k-1$ distinct equivalence classes respectively, raising the minimum state count to $2k+1$.
- **Why capacity and edit count trade off discontinuously:** Under legacy-table write accounting, adding capacity lets a single-write redirect at `(0, D)` bypass legacy states `1, 2, 3` completely, converting edit complexity into $3$ dead slots. Any evaluation of "minimal edits" that counts modified parameters without accounting for added capacity (or dead routing) misses this Pareto boundary.
- **Limitations:** Our results characterize exact input–output equivalence for one published four-state evolved controller under deterministic single-symbol execution. They do not claim tournament payoff optimality for $F_k$, do not attribute motives to the controller, and do not extend directly to stochastic policies or continuous neural weight spaces without a corresponding behavioral quotient.

---

## References

- Axelrod, R. (1984). *The Evolution of Cooperation*. Basic Books, New York.
- Axelrod-Python Contributors. `axelrod/strategies/finite_state_machines.py`, commit `d535a7471ef4565495653d2cfc10e3c5ce04cfc6` (lines 68–126 and 672–705). Public GitHub repository: https://github.com/Axelrod-Python/Axelrod/blob/d535a7471ef4565495653d2cfc10e3c5ce04cfc6/axelrod/strategies/finite_state_machines.py
- Baumeister, T., Finkbeiner, B., and Torfah, H. (2020). Explainable Reactive Synthesis. In *Automated Technology for Verification and Analysis (ATVA 2020)*, LNCS 12302, pp. 413–428. DOI: `10.1007/978-3-030-59152-6_23`, arXiv:2012.14582.
- Harper, M., Knight, V., Jones, M., Koutsovoulos, G., Glynatsi, N. E., and Campbell, O. (2017). Reinforcement learning produces dominant strategies for the Iterated Prisoner's Dilemma. *PLoS ONE* 12(12): e0188046. DOI: `10.1371/journal.pone.0188046`.
- Hopcroft, J. E. (1971). An $n \log n$ algorithm for minimizing states in a finite automaton. In Z. Kohavi and A. Paz (eds.), *Theory of Machines and Computations*, Academic Press, pp. 189–196. DOI: `10.1016/B978-0-12-417750-5.50022-1`.
- Mealy, G. H. (1955). A method for synthesizing sequential circuits. *Bell System Technical Journal* 34(5): 1045–1079. DOI: `10.1002/j.1538-7305.1955.tb03788.x`.
- Moore, E. F. (1956). Gedanken-experiments on sequential machines. In C. E. Shannon and J. McCarthy (eds.), *Automata Studies*, Annals of Mathematics Studies 34, Princeton University Press, pp. 129–153.
- Nerode, A. (1958). Linear automaton transformations. *Proceedings of the American Mathematical Society* 9(4): 541–544. DOI: `10.1090/S0002-9939-1958-0135681-9`.
- Renkin, F., Schlehuber-Caissier, P., Duret-Lutz, A., and Pommellet, A. (2022). Effective reductions of Mealy machines. In *Formal Techniques for Distributed Objects, Components, and Systems (FORTE 2022)*, LNCS 13273, pp. 146–164. arXiv:2206.10228.
- Volkov, M. V. (2022). Synchronization of finite automata. *Russian Mathematical Surveys* 77(5): 819–891 (Russian original: *Uspekhi Matematicheskikh Nauk* 77(5): 53–130). DOI: `10.4213/rm10005`, `10.4213/rm10005e`.
