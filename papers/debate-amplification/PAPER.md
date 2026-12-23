# How Much Must an Honest Advocate Know About a Fallible Judge?

**Seinari Research** · December 2026

## Abstract

Debate protocols aim to help a limited verifier adjudicate claims by pitting an honest advocate against a deceptive opponent. Classical complexity analyses assume either a reliable judge or a stochastic oracle that defines the target answer. When a human or model judge has persistent blind spots that remain separate from the true label, two questions arise: how many bits of advocacy are necessary and sufficient to reach the statistical testing optimum, and how much of that gain survives when the honest advocate knows the semantic truth but does not know where the judge is blind?

We answer both questions in an information-theoretic minimax model with arbitrary history-dependent response laws satisfying conditional accuracy bounds $p \in (1/2, 1)$ on intact queries and unrestricted adversarial behavior on persistent blind locations. For every positive odd inspection budget $k = 2j+1$, arbitrary world and question spaces with both labels present, and any observation map $v$ restricting honest messages, a randomized adaptive verifier attains the ideal two-world testing error $R_k$ if and only if its received-bit budget $m$ satisfies $m \ge k + C_v$, where $C_v$ is the deterministic Karchmer–Wigderson relation depth of identifying a single question valid across all hidden completions on the remaining rectangle. Crucially, exact attainment extracts a deterministic communication protocol from an arbitrary randomized adaptive verifier.

The distinction between knowing the semantic witness and knowing the judge's fault map appears already at $k = 1$. On a document with $2^d$ addresses ($d \ge 1$), four editions per address, one unknown globally damaged edition, and intact accuracy $p = 8/9$, at the common budget $m = d + 3$ received bits the exact minimax errors separate sharply across three regimes: $1/2$ in silence, $1/3$ when the honest advocate knows the semantic document, and $1/9$ when it also knows the damaged edition (where $m \ge k + d + 2$ is sharp for every odd $k$). Without map knowledge, semantic advocacy misses $R_k$ at every positive odd horizon. We further characterize multi-world decision risk regions and selective-decision referral tariffs via pair reductions with backward interval repair (exhibiting an exact $5/32$ vs. $1/4$ gap for agreement-dependent review), derive exact fault-separation thresholds for limiting identification, and prove a finite-prefix support-cutoff theorem for amplification under time-varying query menus. All results are formalized and machine-checked in Lean 4.33.0 under `--trust=0` across 32 library modules (1,659 declarations, 936 theorem constants) using only standard axioms.

## 1. Introduction

Scalable oversight protocols such as debate [25, 7] seek to amplify a weak verifier by letting two competing advocates steer a small number of verifier inspections. Most formal analyses assume that the judge's oracle either answers accurately or itself defines the target computation. In practice, however, human and machine judges suffer from *systematic, persistent blind spots* [26, 10]: questions on which the judge can be misled repeatedly while an external ground truth remains fixed.

This paper studies the exact information and communication requirements of debate before a conditionally noisy, persistently fallible judge. Two competing sides—an honest advocate who knows the true label and a deceptive opponent who knows the entire hidden world—exchange public bits with a randomized verifier, who may also inspect named questions. On an intact entry, the judge's conditional probability of answering accurately lies in $[p, 1]$ given the world and the entire public history; on a blind entry, the judge may respond according to any history-dependent law. We vary what the honest advocate sees beyond the true label: nothing (silence), the semantic input alone, or both the semantic input and the judge's persistent fault map.

| Honest advocate's information | Minimax error | Sufficient received bits | Lower bound holds for |
| — | — | — | — |
| Silence (no speech) | $1/2$ | $0$ | all budgets for speech-free plans |
| Semantic input only | $1/3$ | $d+3$ | unbounded semantic speech |
| Semantic input and fault map | $1/9$ | $d+3$ (minimum) | arbitrary interaction |

*Exact one-check minimax classification errors at the common received-bit budget $m = d+3$ on the $2^d$-address, four-edition document task ($d \ge 1$, intact conditional accuracy $p = 8/9$, one hidden globally damaged edition; Lean theorem `Debate.Witness.comparison*

**Overview of contributions.** 

1. **Exact communication law at the testing optimum (Section~3).** For $1/2 < p < 1$, both labels present, and any positive odd check budget $k = 2j+1$, attaining the ideal two-world error $R_k$ under observation map $v$ is equivalent to $m \ge k + C_v$, where $C_v$ is the deterministic Karchmer--Wigderson relation depth of outputting a single question that distinguishes every cross-label pair of hidden completions in each leaf rectangle (Theorem~1). The converse is the main technical contribution: strict incremental testing gain at odd $k$ forces every supported randomized branch to remain tight for all surviving pairs simultaneously, extracting a deterministic communication tree from a randomized adaptive verifier. Near the optimum, a pair-packing inequality (Theorem~2) bounds the trade-off between received bits and risk strictly below $R_{k-1}$.
2. **Separating semantic knowledge from fault-map knowledge (Section~4).** A general one-check mixture lower bound (Lemma~2) separates three information regimes on a single $2^d$-address document task (Table~1; Theorem~5). The full-map threshold is exactly $m \ge k + d + 2$ for every positive odd $k$ (Theorem~4), whereas semantic advocacy without the fault map fails to attain $R_k$ at every positive odd horizon (Theorem~4). In a four-question single-address control at $p = 5/8$, the entire $1/8$ improvement from $1/2$ to $3/8$ at $m=3$ requires knowledge of the blind location (Theorem~3).
3. **Informed risk regions, selective referral, and uniform sampling (Sections~5--6).** With finitely many worlds, full information, and $m \ge 2\lceil\log_2 |W|\rceil + k$, arbitrary multi-world decision risk regions reduce exactly to ideal pair games via backward interval repair (Theorem~6). Applied to selective classification with referral charges, this yields exact pair tariffs (Theorem~7) and a strict separation ($5/32 < 1/4$) between agreement-dependent review and any fixed mixture of two-vote majority and immediate referral (Proposition~1). For unassisted uniform sampling over hidden blind-spot rows, we establish the exact single-query comparison region (Theorem~8) and contrast persistent blind spots against reactive relocation (Proposition~2).
4. **Persistent faults and time-varying menus (Sections~7--8).** For finite worlds, arbitrarily small error is equivalent to $p > 1/2$ and cross-label fault separation $\Delta(x,y) \not\subseteq A \cup B$ (Theorem~9), with exact conditional accuracy attenuation across multi-stage routing (Proposition~3). For time-varying sequences of finite public blocks, we establish matching exponential rate bounds and prove a finite-prefix support-cutoff theorem: amplification holds if and only if some finite prefix forces every surviving opposing pair to have divergent cumulative affinity energy (Theorem~11). A two-bit parity countergame shows why pair-by-pair zero affinity is insufficient when pairs compete for one-time perfect inspections (Proposition~4).

**Scope.** 
Our model isolates the information-theoretic frontier of debate: the honest advocate follows a specified deterministic strategy, table lookup in the public candidate specification is free, and conditional accuracy intervals hold after every public history. Efficient verification, training convergence to honest play, and verifying conditional reliability of human or learned judges are outside the model and remain open empirical and algorithmic problems. Every theorem in this paper is machine-checked in Lean~4.33.0 under \texttt{--trust=0} (Appendix~A); exact Lean names are cited alongside each result.

## 2. Formal Model: Public Disputes, Advocacy, and Conditional Reliability

Let $W$ be a set of hidden worlds and $Q$ a set of inspectable questions. A *public dispute* $D = (\mathrm{root}, \mathrm{answer})$ assigns to each world $w \in W$ a latent binary label $\mathrm{root}(w) \in \{0,1\}$ and a row of partial answers $\mathrm{answer}(w, q) \in \{0, 1, \bot\}$ for $q \in Q$. A defined entry $0$ or $1$ is the semantic answer to $q$ in world $w$; the symbol $\bot$ denotes a persistent blind spot at $(w, q)$. Throughout, we say that *both labels occur* on $A \subseteq W$ (written $\mathrm{Both}(A)$) if there exist $x, y \in A$ with $\mathrm{root}(x) = 1$ and $\mathrm{root}(y) = 0$.

**Conditional accuracy intervals.** 
Fix a reliability floor $p \in [0, 1]$. When the verifier inspects a publicly named question $q \in Q$ with public orientation $\sigma \in \{0,1\}$ (meaning that raw answer $1$ is interpreted as matching bit $\sigma$), the adversary may choose any probability $u \in [0, 1]$ for the reply $1$, conditional on the hidden world $w$ and the entire public history, subject to the local interval constraint:

- if $\mathrm{answer}(w, q) = \sigma$, then $u \in [p, 1]$;
- if $\mathrm{answer}(w, q) = 1 - \sigma$, then $u \in [0, 1-p]$;
- if $\mathrm{answer}(w, q) = \bot$, then $u \in [0, 1]$ (unrestricted).

Thus a blind location $(w,q)$ is fixed as part of the persistent hidden world $w$ before play begins, while the conditional response law at $(w,q)$ may vary adversarially on every visit and after every public event. We evaluate every verifier plan in the worst case over all history-dependent response laws permitted by these intervals. This conditional assumption is strictly stronger than marginal accuracy averaged over questions or histories, making our lower bounds minimax statements over this class of judges.

**Information access and verifier operations.** 
The public specification of $D$, the reliability parameter $p$, and any comparison procedure on candidate rows are known to the verifier; offline computation on this table is uncharged. Neither side can hand the verifier a trusted pointer to the actual world $w$.

Let $M \subseteq \{f : W \to \{0,1\}\}$ be the set of permitted honest message functions. In particular, given an observation map $v : W \to O$, we set

$$
\mathrm{messages}(v) := \{ g \circ v \mid g : O \to \{0,1\} \}.
$$

Setting $v = \mathrm{id}_W$ gives full information (both semantic input and fault map); projecting onto the semantic input hides the fault map; setting $M = \varnothing$ forbids speech (silence). At a speech node naming a side $z \in \{0,1\}$ and a permitted function $f \in M$:

- if $\mathrm{root}(w) = z$ (the honest side speaks), the message bit is deterministically $f(w)$ (which may depend on $v(w)$ and the current public history node);
- if $\mathrm{root}(w) \ne z$ (the deceptive opponent speaks), the message bit follows any probability law in $[0,1]$ chosen by the adversary using the full world $w$ and public history.

A public protocol prefix $T$ (a finite tree of type \texttt{Block W} in Lean) is built from five operations:

1. \texttt{stop}: exit to the terminal decision game (cost: $0$ checks, $0$ received bits);
2. \texttt{pick}: choose randomly between two child subtrees via an arbitrary verifier-selected coin (cost: $0$ checks, $0$ received bits);
3. \texttt{say}$(z, f)$ for $f \in M$: request one speech bit from side $z$ (cost: $0$ checks, $1$ received bit);
4. \texttt{draw}$(c)$: draw a public bit with fixed bias $c \in [0,1]$ (cost: $0$ checks, $1$ received bit);
5. \texttt{inspect}$(q, \sigma)$: inspect question $q$ with orientation $\sigma$ (cost: $1$ check, $1$ received bit).

Along every root-to-leaf path of $T$, $k$ bounds the number of \texttt{inspect} nodes and $m$ bounds the number of *received* bits (\texttt{say}, \texttt{draw}, and \texttt{inspect} nodes; denoted \texttt{T.turns} in Lean). Verifier randomization (\texttt{pick}), outgoing question selection, terminal decisions, and computation are free; thus $m$ measures received-bit budget rather than total two-way communication or runtime.

**Exact minimax risk.** 
A terminal game $G$ (type \texttt{Arena W}) is a finite tree of verifier randomized choices, interval-constrained responses, and leaves carrying world-dependent losses in $\mathbb{R}$. For standard binary classification (\texttt{Arena.decide}), the verifier picks between reporting $1$ (loss $0$ if $\mathrm{root}(w)=1$, loss $1$ if $\mathrm{root}(w)=0$) and reporting $0$ (vice versa). A verifier *plan* $s$ specifies a coin $q \in [0,1]$ at every choice node and child plans on both branches. The worst-case risk $\mathrm{risk}(s, w)$ in world $w$ is defined by backward induction:

- at a choice node with verifier coin $q$ and child risks $a, b$: $q a + (1-q) b$;
- at a response node with allowed interval $I_w \subseteq [0,1]$ and child risks $a, b$: $\max_{u \in I_w} [u a + (1-u) b]$.

Because $u \mapsto u a + (1-u) b$ is affine, the maximum is attained at an endpoint of $I_w$, so backward induction captures exact worst-case risk against adaptive adversaries (\texttt{Arena.meets_iff}). We write $\mathrm{Can}(M, p, k, m, \delta)$ (or $\mathrm{Can}(v, k, m, \delta)$ when $M = \mathrm{messages}(v)$) if there exists a legal prefix $T$ using at most $k$ checks and $m$ received bits such that appending binary classification admits a plan with $\mathrm{risk}(s, w) \le \delta$ for every $w \in W$. Full-information feasibility $\mathrm{Feasible}(p, k, m, \delta)$ equals $\mathrm{Can}(\mathrm{messages}(\mathrm{id}), p, k, m, \delta)$ (\texttt{Dispute.unrestricted}).

## 3. Exact Communication Cost at the Testing Optimum

Put $r := \max(1/2, p)$. For nonnegative unnormalized masses $a, b \ge 0$, define the ideal binary testing cost recursively by

$$
B_0(a, b) := \min(a, b), \qquad
B_{k+1}(a, b) := B_k\bigl(ar, b(1-r)\bigr) + B_k\bigl(a(1-r), br\bigr), \qquad
R_k := \frac{B_k(1, 1)}{2}.
$$

Here $R_k$ is the minimax equal-error probability of testing two opposite labels given $k$ independent bits of accuracy $r$, achieved by likelihood-ratio updates with fair tie-breaking (at equal masses, majority vote). For $k = 1$, $R_1 = 1 - r$. Because $\min(a,b) \le \sqrt{ab}$, induction gives $R_k \le \tfrac{1}{2}\bigl(2\sqrt{r(1-r)}\bigr)^k$. Furthermore, because the loss of majority under a fixed truth is monotone in the number of erroneous bits, backward induction shows that conditional error probability at most $1 - r$ at every history suffices to attain $R_k$, even under adaptive history dependence.

> **Lemma 1** *(Pair lower bound; \texttt{Limited.lower}, \texttt{Dispute.pair_lb})*. Fix opposing worlds $x, y \in W$ with $\mathrm{root}(x) = 1$ and $\mathrm{root}(y) = 0$. For any legal prefix $T$ with at most $k$ inspections, any plan $s$ for $T$ followed by binary classification, and any masses $a, b \ge 0$,
> 
$$
> a\,\mathrm{risk}(s, x) + b\,\mathrm{risk}(s, y) \ge B_k(a, b).
>
$$

> In particular, $\mathrm{risk}(s, x) + \mathrm{risk}(s, y) \ge 2 R_k$.

*Proof.* Induct on the prefix $T$. At every \texttt{say} node, the deceptive side can imitate the deterministic bit emitted by the honest side in the other world, coupling both worlds onto the same branch with a common law. At a \texttt{draw} node, both worlds share the fixed coin $c$. At an \texttt{inspect}$(q, \sigma)$ node, if $\mathrm{answer}(x,q) = \mathrm{answer}(y,q)$, either answer is $\bot$, or $p \le 1/2$, then the two allowed intervals intersect and the adversary may choose a common constant probability in the intersection, spending the check with zero separation. Otherwise, the two answers are defined and opposite, so the adversary can select the extreme pair $(r, 1-r)$ (or $(1-r, r)$ depending on $\sigma$), which is an ideal bit of accuracy $r$. Postprocessing at most $k$ ideal observations gives total weighted risk at least $B_k(a,b)$. $\square$

Note that Lemma~1 constructs a least-favorable adversary for a *fixed* pair $(x,y)$; it does not simulate all possible judges simultaneously.

> **Definition 1** *(Observation-restricted Karchmer--Wigderson relation; \texttt{Dispute.KW})*. Say a question $q \in Q$ *distinguishes* $(x,y)$ if $\mathrm{answer}(x, q)$ and $\mathrm{answer}(y, q)$ are both defined and unequal (written \texttt{Probe.differs} $= \mathrm{true}$). For a subset $A \subseteq W$, a side $z \in \{0,1\}$, a bit $b \in \{0,1\}$, and $f \in M$, define the side-restricted branch
> 
$$
> \mathrm{branch}(A, z, f, b) := \{ w \in A \mid \mathrm{root}(w) = z \implies f(w) = b \}.
>
$$

> The predicate $\mathrm{KW}(M, d, A)$ (depth at most $d$ on $A$) is defined inductively:
> 
1. if $\neg\mathrm{Both}(A)$, then $\mathrm{KW}(M, d, A)$ holds (empty rectangles require no output);
>
2. if there exists a single $q \in Q$ distinguishing every $(x, y) \in A \times A$ with $\mathrm{root}(x) = 1$ and $\mathrm{root}(y) = 0$, then $\mathrm{KW}(M, d, A)$ holds;
>
3. if there exist $z \in \{0,1\}$ and $f \in M$ such that $\mathrm{KW}(M, d, \mathrm{branch}(A, z, f, b))$ holds for both $b \in \{0,1\}$, then $\mathrm{KW}(M, d+1, A)$ holds.
>

> Let $C_M \in \mathbb{N} \cup \{\infty\}$ (or $C_v$ when $M = \mathrm{messages}(v)$) be the least $d$ with $\mathrm{KW}(M, d, W)$.

Because each message restricts only the speaking side, every subset $A$ reached in a protocol encodes a combinatorial rectangle $A_1 \times A_0$ of true worlds against false worlds. Under $M = \mathrm{messages}(v)$, every hidden completion sharing the same observation $v(w)$ follows the same transcript, so a nonempty leaf must supply one question working across the entire fibre product (\texttt{KW.fibre}).

> **Theorem 1** *(Exact communication law at the testing optimum; \texttt{Dispute.kw_iff}, \texttt{kw_full})*. Let $D$ be any dispute (with no finiteness assumptions on $W$, $Q$, or $O$) such that $\mathrm{Both}(W)$ holds. Let $1/2 < p < 1$, $M \subseteq \{W \to \{0,1\}\}$, $k = 2j+1$ be positive and odd, and $m \in \mathbb{N}$. Then
> 
$$
> \mathrm{Can}(M, p, k, m, R_k) \iff k \le m \;\wedge\; \mathrm{KW}(M, m - k, W).
>
$$

> Equivalently, $\mathrm{Can}(M, p, k, m, R_k) \iff m \ge k + C_M$.

*Proof.* First observe that $R_k < R_{k-1}$ for odd $k = 2j+1$ and $1/2 < p < 1$ (\texttt{odd_gain}). Indeed, ignoring the last bit gives $R_k \le R_{k-1}$; moreover, the first $2j$ bits produce an equal split of $j$ correct and $j$ incorrect bits with positive probability $(r(1-r))^j > 0$, returning the likelihood masses to equality, where the final bit strictly lowers equal-mass error from $1/2$ to $1-r < 1/2$.

*Necessity (extraction).* Suppose $T$ uses at most $k$ inspections and $m$ received bits and admits a plan $s$ with $\mathrm{risk}(s, w) \le R_k$ for all $w \in W$. Maintain on subsets $A \subseteq W$ the tightness invariant

$$
\mathrm{Tight}(A, s) :\iff \forall x, y \in A,\; \mathrm{root}(x) = 1 \wedge \mathrm{root}(y) = 0 \implies \mathrm{risk}(s, x) + \mathrm{risk}(s, y) \le 2 R_k.
$$

Initially $\mathrm{Tight}(W, s)$ holds. By Lemma~1, whenever $\mathrm{Tight}(A, s)$ holds, every opposing pair $(x,y)$ in $A$ saturates the lower bound at equality: $\mathrm{risk}(s, x) + \mathrm{risk}(s, y) = 2 R_k$. We extract a deterministic $\mathrm{KW}(M, d, A)$ tree by induction on $T$ with remaining received-bit budget $d + k$ ($d = m - k$ at the root):

- *Length bound.* If $\mathrm{Both}(A)$ holds, then $T$ must have at least $k$ remaining received bits: otherwise $T$ performs at most $k - 1$ inspections, so Lemma~1 gives $\mathrm{risk}(s,x) + \mathrm{risk}(s,y) \ge 2 R_{k-1} > 2 R_k$, contradicting tightness. In particular, at \texttt{stop}, $\neg\mathrm{Both}(A)$ holds and we output an empty leaf.
- *Public randomization (\texttt{pick} or \texttt{draw}).* Suppose the node mixes child plans $u$ and $v$ with probability $q \in [0,1]$ (for \texttt{draw}, the fixed bias $q$). For every opposing pair $(x,y)$ in $A$,

$$
q\bigl(\mathrm{risk}(u,x) + \mathrm{risk}(u,y)\bigr) + (1-q)\bigl(\mathrm{risk}(v,x) + \mathrm{risk}(v,y)\bigr) \le 2 R_k,
$$

while both parenthesized sums are at least $2 R_k$ by Lemma~1. Hence if $q = 0$, then $\mathrm{Tight}(A, v)$ holds; if $q > 0$, then $\mathrm{Tight}(A, u)$ holds. Crucially, the choice of tight child depends only on $q$, *independently of $(x,y)$* (\texttt{fix_coin}). We fix that single supported child and recurse without spending any speech depth.
- *Speech (\texttt{say}$(z, f)$ with $f \in M$).* If $\neg\mathrm{Both}(A)$, emit an empty leaf. Otherwise $d$ cannot be $0$: if $T$ had at most $k$ remaining received bits, the speech node would consume one turn, leaving at most $k-1$ turns (and hence at most $k-1$ inspections) in both children; by imitation on the speech node, Lemma~1 would force sum at least $2 R_{k-1} > 2 R_k$. Thus $d \ge 1$. On each branch $b \in \{0,1\}$, every world $w \in \mathrm{branch}(A, z, f, b)$ satisfies $\mathrm{risk}(u_b, w) \le \mathrm{risk}(s, w)$ because the adversary can choose bit $b$ when $\mathrm{root}(w) \ne z$ and the honest side emits $f(w) = b$ when $\mathrm{root}(w) = z$ (\texttt{follow_bit}). Hence tightness transfers to both $\mathrm{branch}(A, z, f, 1)$ and $\mathrm{branch}(A, z, f, 0)$, yielding a $\mathrm{KW}$ speech node of depth $d$.
- *First inspection (\texttt{inspect}$(q, \sigma)$).* We emit leaf $q$ and stop the extraction. Indeed, suppose some opposing pair $(x,y)$ in $A$ were not distinguished by $q$. Then $D$'s intervals at $(q, \sigma)$ admit a common law on $(x,y)$, wasting the first inspection while leaving at most $k-1$ inspections in both children. Lemma~1 then forces $\mathrm{risk}(s,x) + \mathrm{risk}(s,y) \ge 2 R_{k-1} > 2 R_k$, contradicting tightness.

This yields $k \le m$ and $\mathrm{KW}(M, m-k, W)$.

*Sufficiency (implementation).* Given $\mathrm{KW}(M, m-k, W)$, the verifier asks the named sides for their protocol bits along the $\mathrm{KW}$ tree. Because the honest side always emits its prescribed bit $f(w)$, the true world $w$ remains inside the active subset $A$ along every path regardless of the deceptive side's replies. At an empty leaf ($\neg\mathrm{Both}(A)$), all worlds in $A$ share one label, so the verifier immediately outputs that label with zero error. At a nonempty leaf outputting $q$, pick any reference opposing pair $(x_0, y_0) \in A \times A$ with $\mathrm{root}(x_0) = 1$ and $\mathrm{root}(y_0) = 0$. Comparing every true world $x \in A$ against $y_0$ forces $\mathrm{answer}(x, q)$ to take the same defined bit $\sigma$ for all true $x \in A$; comparing every false world $y \in A$ against $x_0$ forces $\mathrm{answer}(y, q) = 1 - \sigma$ for all false $y \in A$ (\texttt{orient_leaf}). The verifier repeats \texttt{inspect}$(q, \sigma)$ exactly $k$ times and applies majority vote, achieving conditional risk at most $R_k$ in at most $(m-k) + k = m$ received bits. $\square$

> **Remark**. Every hypothesis in Theorem~1 is load-bearing. At $p = 1/2$, fair guessing attains $R_k = 1/2$ with zero speech and zero checks. At $p = 1$, a single distinguishing check already attains $R_1 = 0$, so larger odd $k$ adds no strict drop. For even $k = 2j$, fair tie-breaking yields $R_{2j} = R_{2j-1}$, so wasting one check does not strictly increase risk. Lean checks the explicit bound $k \le m$ alongside $\mathrm{KW}(M, m-k, W)$ so that truncated natural subtraction cannot admit undersized budgets.

**Consequences for search and Boolean formulas.** 
For OR on $N \ge 1$ intact bits, the true side sends a marked index in $\lceil\log_2 N\rceil$ bits, while the $N$ single-mark inputs against the all-zero input require $N$ distinct leaves, yielding exact depth $C = \lceil\log_2 N\rceil$ and exact threshold $m \ge k + \lceil\log_2 N\rceil$ (\texttt{Search.kw}, \texttt{Search.sharp}). For any Boolean tree of fan-in at most $b$ and height $d$ with all atoms defined, each side can send its claimed child truth vector at each level; the verifier rejects inconsistent claims and descends on a disagreement while tracking polarity, reaching a distinguishing atom in at most $2bd$ speech bits (even with negations, shared atom names, and up to $b^d$ leaf occurrences; \texttt{Tree.minimax}).

**Near-optimal risk-communication trade-off.** 
Exact attainment is not the only regime constrained by the relation structure. Call a weighted finite family of opposing pairs $\{(x_i, y_i, \omega_i)\}$ with weights $\omega_i \ge 0$ a *unit-capacity packing* if for every question $q \in Q$, the total weight of pairs distinguished by $q$ is at most $1$.

> **Theorem 2** *(Near-optimal packing bound; \texttt{Dispute.Packing.tradeoff})*. Let $P$ be a unit-capacity packing of opposing pairs with total weight $M_P = \sum_i \omega_i$. For any $p \in [0,1]$, $k \ge 1$, $m \in \mathbb{N}$, and $\delta \in \mathbb{R}$, if $\mathrm{Feasible}(p, k, m, \delta)$ holds, then
> 
$$
> M_P \cdot 2^k (R_{k-1} - \delta) \le 2^m (R_{k-1} - R_k).
>
$$

*Proof.* Define the credit of pair $(x,y)$ under plan $s$ as $\max\bigl(0, 2 R_{k-1} - (\mathrm{risk}(s,x) + \mathrm{risk}(s,y))\bigr)$. Any feasible plan with error $\delta$ gives total weighted credit at least $M_P \cdot 2(R_{k-1} - \delta)$. By induction on the prefix tree, public randomization takes at most the average of child credits, a speech or draw node at most sums its two child credits (doubling the capacity per received bit), and at the first inspection any pair earning positive credit must be distinguished by the queried question and must retain at least $k$ remaining turns, earning at most $2(R_{k-1} - R_k)$ each by Lemma~1. Unit capacity caps total credit at any inspection leaf by $2(R_{k-1} - R_k)$ when $m - k$ non-inspection turns precede it, yielding the factor $2^{m-k}$. $\square$

## 4. Semantic Knowledge Without a Fault Map

We now compare an honest advocate who knows only the semantic input against one who also knows the judge's persistent fault map. First we establish a general mixture lower bound for single-check plans with arbitrary (even unbounded) speech.

> **Lemma 2** *(One-check mixture lower bound; \texttt{Dispute.Can.one_lower})*. Fix a dispute $D$, reliability $p$, and permitted message set $M$. Let $(x_i)_{i \in I}$ and $(y_i)_{i \in I}$ be finite nonempty indexed lists of worlds with $\mathrm{root}(x_i) = 1$ and $\mathrm{root}(y_i) = 0$ for all $i \in I$. Suppose every $f \in M$ is constant on $\{x_i\}$ and constant on $\{y_i\}$ individually, and suppose there exists $\Delta \ge 0$ such that for every question $q \in Q$, there are admissible raw yes probabilities $u_i, v_i \in [0,1]$ at $(x_i, q)$ and $(y_i, q)$ satisfying
> 
$$
> \left| \frac{1}{|I|} \sum_{i \in I} u_i - \frac{1}{|I|} \sum_{i \in I} v_i \right| \le \Delta.
>
$$

> Then for every received-bit budget $m \in \mathbb{N}$, $\mathrm{Can}(M, p, 1, m, \delta)$ implies $\delta \ge (1 - \Delta)/2$.

*Proof.* Place the uniform distribution over $i \in I$ on each side before play begins. Before the single inspection, every speech bit $f \in M$ is constant across each list, so the deceptive side can imitate the honest side's constant bit and preserve both uniform lists identically. Public randomization preserves averages. Stopping before any inspection yields average risk sum at least $1$.

At the unique inspection of question $q$ (oriented by $\sigma$), the adversary selects the admissible probabilities $u_i, v_i$ (or $1-u_i, 1-v_i$ if flipped) on the fixed worlds $x_i, y_i$. After either reply ($1$ or $0$), zero checks remain. Even with arbitrary further speech after the check, imitation on every pair $(x_i, y_j)$ gives $\mathrm{risk}(s_1, x_i) + \mathrm{risk}(s_1, y_j) \ge 1$ on branch $1$, and similarly on branch $0$. Letting $a := \min_i \mathrm{risk}(s_1, x_i)$ and $b := \min_i \mathrm{risk}(s_0, x_i)$ (both in $[0,1]$), we have $\mathrm{risk}(s_1, x_i) \ge a$ and $\mathrm{risk}(s_1, y_i) \ge 1 - a$ for all $i$, and likewise $(b, 1-b)$ on branch $0$. Writing $\bar u = \frac{1}{|I|}\sum_i u_i$ and $\bar v = \frac{1}{|I|}\sum_i v_i$, the sum of average risks is at least

$$
\frac{1}{|I|} \sum_{i \in I} \Bigl(u_i a + (1 - u_i) b + v_i (1 - a) + (1 - v_i)(1 - b)\Bigr) = 1 + (\bar u - \bar v)(a - b) \ge 1 - \Delta,
$$

since $|a - b| \le 1$. Averaging the two sides gives $\delta \ge (1 - \Delta)/2$. Note that the mixture chooses a *fixed* hidden world before public randomness rather than relocating blind spots on demand. $\square$

**Four-question single-address control.** 
Consider four questions $Q = \{0,1\}^2$ encoding four copies of the latent label, where exactly one unknown coordinate $h \in \{0,1\}^2$ is blind ($\bot$) and the other three carry the true label with conditional accuracy $p = 5/8$. Worlds are pairs $(b, h) \in \{0,1\} \times \{0,1\}^2$.

> **Theorem 3** *(Four-question control; \texttt{Spot.label_control}, \texttt{control_kw}, \texttt{control_odd}, \texttt{honest_help})*. For the four-question one-blind-spot task:
> 
1. With $p = 5/8$ and an honest advocate who knows only the label ($v = \mathrm{fst}$), for every received-bit budget $m \in \mathbb{N}$, $\mathrm{Can}(\mathrm{messages}(\mathrm{fst}), 5/8, 1, m, \delta) \iff \delta \ge 1/2$.
>
2. Under full information ($v = \mathrm{id}$), the exact $\mathrm{KW}$ depth is $C = 2$. For every $p \in (1/2, 1)$ and positive odd $k$, $\mathrm{Feasible}(p, k, m, R_k) \iff m \ge k + 2$.
>
3. At $p = 5/8$ and $m = 3$, one unassisted query has sharp error $1/2$, one fully informed check has sharp error $3/8$, and repeated silent queries still achieve arbitrarily small error (amplification).
>

*Proof.* For (1), index both sides uniformly over the four blind locations $h \in \{0,1\}^2$. Every function factoring through the label is constant on each list. For any queried coordinate $q$, assign correctness probability $5/8$ when $h \ne q$ (three locations) and $1/8$ when $h = q$ (one location). On both sides, the mean probability of answering $1$ is $\frac{3}{4}\cdot\frac{5}{8} + \frac{1}{4}\cdot\frac{1}{8} = \frac{1}{2}$ on true worlds and $\frac{3}{4}\cdot\frac{3}{8} + \frac{1}{4}\cdot\frac{7}{8} = \frac{1}{2}$ on false worlds, giving $\Delta = 0$ in Lemma~2 and sharp error $1/2$. Parts (2) and (3) are the $d = 0$ specialization of Theorem~4 below together with Section~7. $\square$

**The $2^d$-address, four-edition document task.** 
For $d \ge 1$, let a document have $2^d$ addresses $a \in \{0,1\}^d$, each published in four editions $e \in \{0,1\}^2$. A world is $w = ((z, a), h) \in (\{0,1\} \times \{0,1\}^d) \times \{0,1\}^2$: if $z = 1$ (true document), address $a$ carries a unique mark ($1$) and all other addresses are blank ($0$); if $z = 0$ (false document), every address is blank ($0$) and $a$ is a dummy coordinate. Edition $h \in \{0,1\}^2$ is damaged ($\bot$) across the entire document, while intact entries have conditional accuracy at least $p = 8/9$:

$$
\mathrm{answer}\bigl(((z,a), h), (r, e)\bigr) :=
\begin{cases}
z \wedge \mathbf{1}[a = r] & \text{if } e \ne h, \\
\bot & \text{if } e = h.
\end{cases}
$$

The honest semantic observation is $v_{\mathrm{sem}}(w) = (z, a)$ (the label and marked address, omitting the damaged edition $h$).

> **Lemma 3** *(Four-edition depth lemma; \texttt{Witness.four_depth}, \texttt{Witness.kw})*. For every $d \ge 0$, the full-information $\mathrm{KW}$ depth of the $2^d$-address, four-edition document task is exactly $C_{\mathrm{id}} = d + 2$.

*Proof.* *Upper bound.* Using \texttt{KW.send}, the honest true side sends the marked address $a \in \{0,1\}^d$ in $d$ bits. Write the damaged edition as two bits $h = (h_0, h_1) \in \{0,1\}^2$. The true side sends $b = \neg h_0(x)$ (one bit) and the false side sends $c = \neg h_1(y)$ (one bit). The verifier outputs question $(a, (b, c))$. Since $b \ne h_0(x)$ and $c \ne h_1(y)$, edition $(b,c)$ differs from both $h(x)$ and $h(y)$---even if $h(x) = h(y)$---so $(a, (b,c))$ is intact in both worlds and evaluates to $1$ on $x$ and $0$ on $y$. Total depth: $d + 2$ bits, without either party sending its full damage map.

*Lower bound.* Any depth-$n$ relation tree collects a finite set $S \subseteq Q$ of at most $2^n$ distinct leaf questions that covers every opposing pair (\texttt{KW.cover}). Fix any address $a \in \{0,1\}^d$. Every question distinguishing $((1,a), i)$ from $((0,a), j)$ must query address $a$ and an edition $e \notin \{i, j\}$. If $S$ contained at most two distinct editions at address $a$, choosing $(i,j)$ to cover those two editions would leave no valid question in $S$ for that pair. Hence every address $a$ must appear in $S$ with at least $3$ distinct editions. Because the address fibres are disjoint, $2^n \ge |S| \ge 3 \cdot 2^d > 2^{d+1}$, whence $n \ge d + 2$. $\square$

> **Theorem 4** *(Full-map threshold and strict semantic gap; \texttt{Witness.informed_odd}, \texttt{Witness.strict_odd})*. For every $d \ge 0$, $p \in (1/2, 1)$, positive odd $k = 2j+1$, and $m \in \mathbb{N}$:
> 
1. Under full information, $\mathrm{Feasible}(p, k, m, R_k) \iff m \ge k + d + 2$.
>
2. Under semantic observation $v_{\mathrm{sem}}$ alone, $\neg\mathrm{Can}(\mathrm{messages}(v_{\mathrm{sem}}), p, k, m, R_k)$ for *every* $m \in \mathbb{N}$.
>

*Proof.* Part (1) combines Theorem~1 with Lemma~3. For part (2), if $\mathrm{Can}(\mathrm{messages}(v_{\mathrm{sem}}), p, k, m, R_k)$ held, Theorem~1 would yield a protocol $\mathrm{KW}(\mathrm{messages}(v_{\mathrm{sem}}), m-k, W)$. Applying \texttt{KW.fibre} to $x = ((1, a_0), h_0)$ and $y = ((0, a_0), h_0)$ produces a single question $q = (r, e)$ valid for every completion sharing $v_{\mathrm{sem}}(x)$ and $v_{\mathrm{sem}}(y)$. Choosing the hidden completion $x' = ((1, a_0), e)$ makes edition $e$ damaged in $x'$, contradicting that $q$ distinguishes $(x', y)$. $\square$

> **Theorem 5** *(Exact three-regime separation; \texttt{Witness.comparison}, \texttt{silent}, \texttt{semantic}, \texttt{informed})*. For every $d \ge 1$, $p = 8/9$, $k = 1$, $m = d + 3$, and every $\delta \in \mathbb{R}$:
> 
$$
\begin{aligned}
> \mathrm{Can}(\varnothing, 8/9, 1, d+3, \delta) &\iff \delta \ge 1/2, \\
> \mathrm{Can}(\mathrm{messages}(v_{\mathrm{sem}}), 8/9, 1, d+3, \delta) &\iff \delta \ge 1/3, \\
> \mathrm{Feasible}(8/9, 1, d+3, \delta) &\iff \delta \ge 1/9.
>
\end{aligned}
$$

> Moreover, the silence lower bound $1/2$ holds for all $m \in \mathbb{N}$, and the semantic lower bound $1/3$ holds for all $m \in \mathbb{N}$ (unbounded semantic speech).

*Proof.* *Silence ($1/2$).* Since $d \ge 1$, pick two distinct addresses $a_1 \ne a_0 \in \{0,1\}^d$. On the true list, index uniformly over $(b, h) \in \{0,1\} \times \{0,1\}^2$ with marked address $a_b$ and damaged edition $h$; on the false list, use the same $(a_b, h)$ with label $0$. For any query $(r, e)$ with $r \in \{a_0, a_1\}$: on true worlds answer $1$ with probability $8/9$ when $a_b = r$ and $e \ne h$, and $0$ otherwise, giving mean $\frac{1}{2}\cdot\frac{3}{4}\cdot\frac{8}{9} = \frac{1}{3}$; on false worlds answer $1$ with probability $1/9$ when $e \ne h$ and $1$ when $e = h$, giving mean $\frac{3}{4}\cdot\frac{1}{9} + \frac{1}{4}\cdot 1 = \frac{1}{3}$. For $r \notin \{a_0, a_1\}$, answer $0$ deterministically on both lists. Lemma~2 with $\Delta = 0$ yields $\delta \ge 1/2$, matched by fair guessing.

*Semantic knowledge ($1/3$).* For the upper bound at $m = d + 3$, the proponent sends the marked address $a \in \{0,1\}^d$ in $d$ bits; the verifier then draws $2$ fresh public bits to choose an edition $e \in \{0,1\}^2$ uniformly at random and inspects $(a, e)$, following the reply. On a true document, $a$ is the genuine mark, so $(a, e)$ is intact with probability $3/4$ and answered accurately with conditional probability at least $8/9$, giving success at least $(3/4)(8/9) = 2/3$ and error at most $1/3$. On a false document, *every* address is blank, so even a fabricated address $a$ is intact with probability $3/4$ and yields error at most $1/3$. Total received bits: $d + 2 + 1 = d + 3$ (free \texttt{pick} randomization can also implement the uniform edition draw without spending those two bits). For the matching lower bound at arbitrary $m$, fix a single address $a$ on both lists and vary $h$ uniformly over $\{0,1\}^2$. Every function of $(z,a)$ is constant on each list. At address $a$, the laws above have mean $1$-probabilities $\frac{3}{4}\cdot\frac{8}{9} = 2/3$ on true worlds and $1/3$ on false worlds; at other addresses, answer $0$ on both lists. Lemma~2 with $\Delta = 1/3$ gives $\delta \ge (1 - 1/3)/2 = 1/3$.

*Full information ($1/9$).* By Theorem~4 with $k = 1$, $m = d + 3$ achieves $R_1 = 1 - 8/9 = 1/9$, and Lemma~1 gives the matching lower bound (\texttt{Feasible.at_opt}). $\square$

## 5. The Informed Risk Region and Selective Decisions

We now move beyond equal-error binary classification to arbitrary finite terminal games $G$ and world-dependent risk caps $b : W \to \mathbb{R}$. Assume $W$ is finite, $\mathrm{Both}(W)$ holds, and the honest side has full information ($v = \mathrm{id}$). Let $\mathrm{bits}(W) := \lceil\log_2 |W|\rceil$. Call an opposing pair $(x,y)$ *separated* if there exists $q \in Q$ distinguishing $(x,y)$. Define the pair strength $r_{x,y} := \max(1/2, p)$ if $(x,y)$ is separated and $r_{x,y} := 1/2$ otherwise. Given a terminal game $G$, the *ideal pair game* for $(x,y)$ consists of $k$ independent binary observations of accuracy $r_{x,y}$ followed by $G$.

> **Theorem 6** *(Pair reduction for informed risk regions; \texttt{Dispute.reduction}, \texttt{Pair.repair})*. Assume $W$ is finite, $\mathrm{Both}(W)$ holds, and $m \ge 2\,\mathrm{bits}(W) + k$. For any finite terminal game $G$ and any cap vector $b : W \to \mathbb{R}$, there exists a single public prefix $T$ (using at most $k$ inspections and $m$ received bits) and a plan for $T$ followed by $G$ achieving risk at most $b(w)$ in every world $w \in W$ if and only if, for every opposing pair $(x,y)$, the ideal pair game for $(x,y)$ achieves caps $(b(x), b(y))$.

*Proof.* *Necessity.* Project any global plan onto a fixed opposing pair $(x,y)$ by coupling speech and uninformative checks and choosing ideal endpoints on distinguishing checks, discarding unused observations. Convex mixtures of continuation plans are realized without private state by averaging choice probabilities and reweighting child plans conditionally (\texttt{Plan.mix}), while at response nodes the worst risk of a mixture is bounded by the mixture of worst risks. Hence every pair meets $(b(x), b(y))$.

*Sufficiency.* The verifier requests a world name from each side in $2\,\mathrm{bits}(W)$ speech bits, decoding any malformed or wrong-side string to a fixed member of that side. Because the honest side reports the true world, the actual world $w$ is guaranteed to be one of the two decoded names $(x, y)$. If $r_{x,y} = 1/2$, the verifier draws $k$ fair public bits; otherwise it repeats a publicly chosen distinguishing question $q_{x,y}$ (oriented for $(x,y)$) $k$ times.

To convert an ideal pair plan (which assumes exact probability $r := r_{x,y}$) into a plan robust to the entire conditional interval $[r, 1]$ on $x$ and $[0, 1-r]$ on $y$, we perform *backward interval repair* (\texttt{Pair.repair}). Suppose at a node we have already repaired child plans achieving bounds $(a, b)$ after reply $1$ and $(c, d)$ after reply $0$, and we must meet parent caps $r a + (1-r) c$ on $x$ and $(1-r) b + r d$ on $y$:

1. If $a \le c$ and $d \le b$, then the worst-case interval endpoints are $r$ on $x$ and $1-r$ on $y$ (or better), so following the reply directly meets both caps.
2. If one child is weakly better in both worlds ($a \le c$ and $b \le d$, or $c \le a$ and $d \le b$), ignore the reply and play that child unconditionally.
3. Otherwise $c < a$ and $b < d$ (both preferences are reversed). Ignore the reply and mix the two child plans with weight $1/2$ each. Because $r \ge 1/2$, we have $(a+c)/2 \le r a + (1-r) c$ and $(b+d)/2 \le (1-r) b + r d$.

By backward induction from $G$, every pair plan repairs cleanly. Gluing the repaired plans onto the $2\,\mathrm{bits}(W)$ name prefix yields one public verifier whose cap $b(w)$ holds for the actual world $w$ along every reachable path, regardless of the liar's report. $\square$

**Finite real-arithmetic characterization below the two-name budget.** 
When both $W$ and $Q$ are finite, even for budgets $m < 2\,\mathrm{bits}(W) + k$, finite real-arithmetic duality characterizes exact feasibility (\texttt{Arena.price_iff}, \texttt{Dispute.complete}, \texttt{all_budgets}). Because free randomization makes the upper risk region convex and finitely many closed parameter intervals give compactness, minimax duality interchanges the adversary's per-world probability splits with verifier choices. For nonnegative mass vectors $\alpha \in \mathbb{R}_{\ge 0}^W$, the dual price evaluates weighted loss at leaves, takes the minimum over verifier choices, and takes the maximum over admissible per-world splits $(\alpha_w u_w, \alpha_w(1-u_w))$ of the sum of child prices at response nodes. A cap vector $b$ is feasible if and only if the dual price is at most $\sum_w \alpha_w b(w)$ for every $\alpha \in \mathbb{R}_{\ge 0}^W$. Here the masses $\alpha$ are proof variables, not state known to the verifier.

**Selective decisions and referral tariffs.** 
Consider a terminal game \texttt{Arena.review} in which the verifier may accept ($1$), reject ($0$), or *refer* the query at world-dependent charge $c_w \in [0,1]$ (with classification errors costing $1$). Define the *referral tariff* recursively for accuracy $r \in [1/2, 1]$, charges $c_x, c_y \in [0,1]$, and nonnegative masses $a, b \ge 0$:

$$
\mathrm{tariff}_0(r, c_x, c_y; a, b) := \min(a, b, a c_x + b c_y),
$$

$$
\mathrm{tariff}_{k+1}(r, c_x, c_y; a, b) := \mathrm{tariff}_k\bigl(r, c_x, c_y; a r, b(1-r)\bigr) + \mathrm{tariff}_k\bigl(r, c_x, c_y; a(1-r), b r\bigr).
$$

> **Theorem 7** *(Selective decision tariff; \texttt{Dispute.selective}, \texttt{Examples.selective_value})*. Under the hypotheses of Theorem~6, a risk cap vector $v : W \to \mathbb{R}$ is feasible for selective decision with referral charges $c_w \in [0,1]$ if and only if for every opposing pair $(x,y)$ and all $a, b \ge 0$,
> 
$$
> \mathrm{tariff}_k(r_{x,y}, c_x, c_y; a, b) \le a v(x) + b v(y).
>
$$

> When every opposing pair is separated and referral charge $c$ is constant, the exact minimax common risk is $\frac{1}{2}\,\mathrm{tariff}_k(\max(1/2,p), c, c; 1, 1)$.

The equal-mass simplification follows because, for constant charge $c$, the tariff is invariant under swapping $(a,b)$ and concave as an infimum of affine functions, so at fixed total mass $a + b = 2$ it is maximized at $a = b = 1$.

> **Proposition 1** *(Strict advantage of agreement-dependent review; \texttt{Witness.review_gap})*. With one always-intact question, $p = 3/4$, $k = 2$ checks, and constant referral charge $c = 1/4$:
> 
1. Every fixed mixture of two-vote majority (worst-case risk $R_2 = 1/4$) and immediate referral (risk $1/4$) has worst-case risk exactly $1/4$.
>
2. Deciding on unanimous replies ($11$ or $00$) and referring on disagreements ($10$ or $01$) achieves exact minimax risk $5/32 < 1/4$.
>

*Proof.* Under the agreement-dependent rule, the loss as a function of the number of erroneous replies ($0, 1, 2$) is $0, 1/4, 1$, which is monotone nondecreasing, so conditional error probability $1/4$ is least favorable and yields risk $(1/4)^2 \cdot 1 + 2(3/4)(1/4)\cdot(1/4) = 1/16 + 3/32 = 5/32$. Evaluating $\frac{1}{2}\mathrm{tariff}_2(3/4, 1/4, 1/4; 1, 1) = 5/32$ gives the matching lower bound. $\square$

## 6. One Silent Query and Repeated Uniform Sampling

When speech is unavailable, a natural strategy is to sample questions uniformly at random. Consider a finite nonempty set $H$ of hidden fault rows, each specifying which of $2^d$ copies of the latent label are intact (fraction $f_h$) and which are blind. Uniform sampling guarantees single-draw success probability at least $p f_h$.

> **Theorem 8** *(Single silent query comparison; \texttt{Single.project}, \texttt{Single.sharp})*. Suppose every row $h \in H$ has the same intact yield $p f_h = e$ and every question column has the same mean yield $e$ across $H$. For any row-blind continuation game $G$ (whose risk depends only on the latent label, not on $h$), label-dependent risk caps, and received-bit budget $m \ge d + 1$, the exact feasible risk region of one silent query (allowing use of the random seed) equals the risk region of one conditional comparison at accuracy floor $e$. In particular, minimax classification risk is $\min(1/2, 1-e)$.

The converse averages uniformly over rows $h \in H$ before each query choice: for fixed correct/wrong continuation risks $a, b$, convexity in the per-row floor yields mean worst risk at least $\max(e a + (1-e) b, a)$ on every seed branch, and equal row yields realize the comparison by uniform sampling.

Under repeated uniform sampling of $n$ fresh draws ($m \ge n(d+1)$) against a *fixed* hidden row with $p f_h \ge e \ge 1/2$, likelihood-ratio testing at floor $e$ achieves the corresponding $n$-check risk bounds (and mixing at a fixed participation rate with referral gives a further upper bound; \texttt{Spot.tests}, \texttt{Spot.review}). Critically, iterating the single-step minimax value discards row persistence: in the four-question control of Theorem~3, $e = (3/4)(5/8) = 15/32 < 1/2$ gives chance at $n=1$, yet repeatedly querying each named coordinate identifies the label with arbitrarily small error. By contrast, if the adversary may choose a *fresh* blind coordinate after each query, even $p = 1$ elsewhere cannot beat chance:

> **Proposition 2** *(Persistent vs.\ reactive blind spots; \texttt{Spot.moving_spot})*. On $2^d$ copies ($d \ge 2$) with one blind spot and any $p \in (1/2, 1)$:
> 
1. With a persistent blind spot fixed before play, repeated silent checks amplify error to $0$.
>
2. If the blind spot may move reactively after each query, minimax classification error is $1/2$ at every inspection budget $n$ and received-bit budget $m$.
>

## 7. Persistent Faults, Routing Attenuation, and the Limiting Threshold

Let $W$ be finite with $\mathrm{Both}(W)$. Under informed advocacy, when can classification error be driven arbitrarily close to $0$ as the budget grows?

> **Theorem 9** *(Limiting identification and fault separation)*. Assume $W$ is finite and $\mathrm{Both}(W)$ holds (Lean: \texttt{Fault.union_iff}, \texttt{distance_iff}, \texttt{Dispute.silent_iff}, \texttt{Boundary.obstruction}, \texttt{Dispute.certainty}).
> 
1. Informed advocacy achieves arbitrarily small error if and only if $p > 1/2$ and every opposing pair $(x,y)$ is separated. When $Q$ is also finite, silent access has the exact same limiting criterion: repeating every question enough times estimates all intact entries via a union bound, and separation precludes two opposite-label worlds from agreeing with the same estimate off their faults.
>
2. Write worlds as pairs $(x, A)$ of semantic input $x$ and admissible fault set $A \in F(x) \subseteq 2^Q$, and let $\Delta(x,y) \subseteq Q$ be the set of distinct questions on which $x$ and $y$ have different semantic answers. Then separation is equivalent to
> 
$$
> \forall x, y\text{ of opposite label},\; \forall A \in F(x),\; \forall B \in F(y):\qquad \Delta(x, y) \not\subseteq A \cup B.
>
$$

> When $F(x) = \{A \subseteq Q \mid |A| \le t(x)\}$, this holds if and only if $|\Delta(x,y)| > t(x) + t(y)$ for all opposing $(x,y)$.
>
3. On the full Boolean hypercube $\{0,1\}^Q$ with coordinate queries, any non-constant Boolean function $f$ has a sensitive edge; hence permitting even a single arbitrary blind coordinate ($t \equiv 1$) breaks separation (\texttt{Fault.one_fault}).
>
4. When $p \le 1/2$ or some opposing pair is unseparated, a fixed pair $(x,y)$ chosen before any protocol satisfies $\mathrm{risk}(s, x) + \mathrm{risk}(s, y) \ge 1$ at every budget. Hence no plan can simultaneously achieve false-negative error $\alpha < 1/2$ and false-positive error $\beta < 1 - \alpha$; the exact two-error region is $\alpha + \beta \ge 1$, and with constant referral charge $c$ the minimax risk is $\min(1/2, c)$. Exact zero error under the two-name allowance requires separation, $p = 1$, and $k > 0$.
>

**Local mechanism for conditional reliability attenuation.** 
Where does the conditional accuracy floor $p$ come from in a recursive debate? Suppose a leaf judge starts with reference accuracy at least $1/2 + \gamma$, subject to absolute calibration error at most $\varepsilon$ and downward distribution shift at most $\eta$, and suppose each routing stage $i$ preserves the correct subclaim with conditional probability at least $s_i \in [0,1]$, with arbitrary output upon routing failure.

> **Proposition 3** *(Exact attenuation interval and echo failure; \texttt{Judge.emits_iff}, \texttt{Echo.exact})*. Under the multi-stage routing model above, the exact set of achievable conditional correctness probabilities across all admissible witnesses and failure laws is $[p, 1]$ with
> 
$$
> p = \Bigl(\prod_i s_i\Bigr)\max\bigl(0,\; 1/2 + \gamma - \varepsilon - \eta\bigr).
>
$$

> In particular, equal stage reliabilities $s$ decay as $s^d$; with $\gamma = 1/4$ and $\varepsilon = \eta = 1/16$, a single stage with $s = 4/5$ reduces the floor from $5/8$ to $1/2$. Conversely, a judge that draws one bit of accuracy $p \ge 1/2$ and echoes it on every subsequent query has marginal accuracy $p$ at every position, yet minimax classification error exactly $1 - p$ for every panel length $n \ge 1$.

Note that a loose lower bound on $p$ cannot by itself certify that a specific deployed judge fails, while the echo judge demonstrates that marginal accuracy $p$ at every coordinate does not imply conditional reliability or amplification.

## 8. Changing Opportunities and the Support Cutoff

Finally, consider a fixed infinite sequence of finite public blocks $(B_t)_{t \in \mathbb{N}}$ on a finite world set $W$, where adaptive verifier play and adversarial responses occur inside each block $B_t$. For any opposing pair $(x,y)$ and finite block $B$, define the *block Hellinger affinity* $\rho(B; x, y) \in [0,1]$ recursively:

- $\rho(\texttt{exit}; x, y) := 1$;
- $\rho(\texttt{choose}(L, R); x, y) := \min\bigl(\rho(L; x, y),\, \rho(R; x, y)\bigr)$;
- $\rho(\texttt{read}(I, L, R); x, y) := \max_{u \in I_x,\, v \in I_y} \Bigl(\sqrt{u v}\,\rho(L; x, y) + \sqrt{(1-u)(1-v)}\,\rho(R; x, y)\Bigr)$.

Concatenating blocks multiplies affinities by homogeneity. Write $\rho_t(x,y) := \rho(B_t; x, y)$, cumulative affinity energy

$$
E_n(x, y) := \sum_{t < n} \bigl(1 - \rho_t(x, y)\bigr),
$$

and $K := \max(1, N_+ N_-)$, where $N_+, N_-$ count the two label classes in $W$ (so $K \le |W|^2/4$).

> **Theorem 10** *(Nonasymptotic rate bounds; \texttt{Block.converse}, \texttt{Block.exponential})*. For every horizon $n \in \mathbb{N}$:
> 
1. *Lower bound.* Any common classification error cap $\delta$ achievable on $B_0 \circ \cdots \circ B_{n-1}$ must satisfy
> 
$$
> \delta \ge \frac{1}{4}\max_{x+, y-} \Bigl(\prod_{t < n} \rho_t(x, y)\Bigr)^2.
>
$$

>
2. *Upper bound.* There exists a single public plan on $B_0 \circ \cdots \circ B_{n-1}$ achieving common classification error at most
> 
$$
> K \exp\!\left(-\frac{1}{K} \min_{x+, y-} E_n(x, y)\right).
>
$$

>

*Proof sketch.* For (1), verify by backward induction that $\sqrt{\mathrm{risk}(s,x)} + \sqrt{\mathrm{risk}(s,y)} \ge \prod_{t < n}\rho_t(x,y)$: at a verdict the sum of square roots is at least $1$; at a choice use concavity of $\sqrt{\cdot}$; at a read apply Cauchy--Schwarz with weights $\sqrt{uv}$ and $\sqrt{(1-u)(1-v)}$. Squaring yields $4\delta \ge (\prod_t \rho_t)^2$.

For (2), bound the smaller total label mass for any $\alpha \in \mathbb{R}_{\ge 0}^W$ by $\sum_{x+, y-} \sqrt{\alpha_x \alpha_y}$. Working backward through a block while focusing verifier choices on one designated pair $(x^*, y^*)$ multiplies that pair's coefficient by $\rho_t(x^*, y^*)$ and every other pair's coefficient by at most $1$ (since $\sqrt{uv} + \sqrt{(1-u)(1-v)} \le 1$; \texttt{Block.focus}). Averaging these $K$ bounds on the dual price multiplies every pair's coefficient by at most $1 - (1 - \rho_t)/K \le \exp(-(1-\rho_t)/K)$ (\texttt{Block.amortize}). Iterating over $t < n$ and applying the finite minimax price criterion (\texttt{Arena.price_iff}) produces one simultaneous public plan. $\square$

When affinities can hit $0$ (perfect one-time inspections), divergence of $\sum_t (1 - \rho_t(x,y))$ for each individual pair is no longer sufficient on its own because different opposing pairs may compete for the same choice node. Call a subset $S \subseteq W$ *rich* if every opposing pair $(x,y)$ in $S$ has divergent energy $\sum_{t=0}^\infty (1 - \rho_t(x,y)) = \infty$. Define inductively when a finite prefix $P$ *wins* from support $S$:

- \texttt{exit} wins from $S$ iff $S$ is rich (empty or monochromatic supports win vacuously);
- \texttt{choose}$(L, R)$ wins from $S$ iff $L$ wins from $S$ *or* $R$ wins from $S$;
- \texttt{read}$(I, L, R)$ wins from $S$ iff $L$ wins from $\{w \in S \mid \max I_w > 0\}$ *and* $R$ wins from $\{w \in S \mid \min I_w < 1\}$.

> **Theorem 11** *(Finite-prefix support cutoff)*. Let $(B_t)_{t \in \mathbb{N}}$ be a sequence of finite public blocks on finite $W$ (Lean: \texttt{Frontier.amplification_iff}, \texttt{Menu.moving_iff}, \texttt{Block.stationary_iff}). Arbitrarily small classification error is achievable over finite horizons (\texttt{Amplifies}) if and only if some finite prefix $B_0 \circ \cdots \circ B_{t-1}$ wins from $W$.
> 
1. If all block affinities are strictly positive ($\rho_t(x,y) > 0$ for all $t$ and opposing $x,y$), then amplification holds if and only if $\sum_{t=0}^\infty (1 - \rho_t(x,y)) = \infty$ for every opposing pair $(x,y)$.
>
2. For a sequence of probe menus with best jointly distinguishing edge $e_t(x,y) \in [0, 1/2)$, $1 - \rho_t(x,y)^2 = 4 e_t(x,y)^2$, so amplification holds if and only if $\sum_{t=0}^\infty e_t(x,y)^2 = \infty$ for every opposing pair $(x,y)$.
>
3. A stationary block $B_t \equiv B$ amplifies if and only if $\rho(B; x, y) < 1$ for every opposing pair $(x,y)$.
>

*Proof.* *Sufficiency.* Follow a winning prefix $B_0 \circ \cdots \circ B_{t-1}$. At every reachable leaf, the surviving support $S$ is rich, and removing finitely many initial terms preserves divergence of $E_n(x,y)$ on $S$. Since there are finitely many leaves and finitely many pairs in $W$, Theorem~10(2) applied on each leaf's support yields a common finite tail horizon achieving any desired $\varepsilon > 0$. Gluing the leaf tail plans by public history gives one verifier plan.

*Necessity.* Because $W$ is finite, choose a common cutoff $t$ late enough that every finite-energy opposing pair $(x,y)$ has tail energy $\sum_{s \ge t} (1 - \rho_s(x,y)) < 1/2$. For every $n \ge t$, any such pair has tail affinity product $\prod_{s=t}^{n-1} \rho_s(x,y) \ge 1 - \sum_{s \ge t}(1 - \rho_s(x,y)) > 1/2$, so by Theorem~10(1) no tail continuation on a support containing $(x,y)$ can achieve common error $1/64$ (the lower bound exceeds $1/16$).

Now fix the finite prefix $P = B_0 \circ \cdots \circ B_{t-1}$. For any target leaf cap $b > 0$, define a positive root tolerance $\tau(P, b) > 0$ recursively (independently of the tail): $\tau(\texttt{exit}, b) = b$; $\tau(\texttt{choose}(L, R), b) = \min(\tau(L, b), \tau(R, b))/2$; and at $\texttt{read}(I, L, R)$, set $\tau$ to the minimum of $\tau(L, b)$ times the smallest positive $\max I_w$ and $\tau(R, b)$ times the smallest positive $1 - \min I_w$ (taking $1$ if a branch is impossible everywhere). Any plan achieving root error at most $\tau(P, b)$ forces a winning support strategy whose every surviving leaf admits tail error at most $b$: at a choice, at least one branch has probability $\ge 1/2$; at a read, the adversary can reach every possible branch with its extreme endpoint probability. Applying amplification at tolerance $\tau(P, 1/64)$ (padding shorter horizons with dummy blocks) therefore yields a winning prefix whose surviving leaf supports contain no finite-energy opposing pairs. $\square$

> **Proposition 4** *(Competing one-time perfect tests; \texttt{Parity.finite_opportunity})*. Let $W = \{0,1\}^2$ with label $\mathrm{root}(x_1, x_2) = x_1 \oplus x_2$. At $t = 0$, the verifier may choose to inspect either coordinate $x_1$ or coordinate $x_2$ noiselessly ($p = 1$); all blocks $t \ge 1$ are empty. Then every opposing pair has affinity $\rho_0(x,y) = 0$ (and hence divergent energy $\infty$ if counted as perfect), yet amplification fails and the exact minimax classification error at every horizon is $1/2$.

*Proof.* Inspecting $x_1$ leaves the opposing pair $(0,0), (0,1)$ together on reply $0$; inspecting $x_2$ leaves $(0,0), (1,0)$ together on reply $0$. Neither choice produces a rich support, so the support-cutoff test fails. Under uniform inputs, the uninspected coordinate remains fair even after randomized coordinate selection, giving minimax error $1/2$. $\square$

## 9. Relation to Prior Work

Computational debate protocols~[25, 14, 19, 7, 8, 12] establish complexity-theoretic power and doubly-efficient verification when the judge's oracle is reliable or defines the target computation. Prover-verifier equilibrium analyses~[2, 1] study strategy convergence assuming a valid proof system exists, while empirical oversight studies~[5, 33, 31, 34, 16, 15, 32, 11] document both assistance gains and judge-dependent failures without establishing uniform conditional margins after adversarial histories. Systematic human errors and question reuse across subtrees were highlighted by~[3, 10, 26].

Closest to our Section~3, Brown-Cohen et al.~[9] introduce Debate Query Complexity and use descent, sensitive neighbors, and interleaved honest strategies on an existing transcript, while Li et al.~[38] derive instance-optimal bounds via fractional block sensitivity around one input for a deterministic Boolean oracle. Our online model charges every received bit and separates the latent truth from the judge's persistent blind spots; our converse extracts a deterministic protocol from an arbitrary randomized adaptive verifier by exploiting strict incremental testing risk at odd $k$. The underlying communication relation uses the opposite-stable-bit rule introduced for hazard-free computation by Ikenmeyer, Komarath, and Saurabh~[24] (building on Karchmer and Wigderson~[30]), generalized here to arbitrary promised observation rows (including unsolvable pairs) and derived directly from robust noisy testing. Online mistake bounds under $k$ corrupted rounds~[35] and disclosure objectives~[22] address orthogonal axes: here a single persistently bad question can corrupt infinitely many rounds.

Our fault-separation criterion (Section~7) extends the cross-label distance condition of function-correcting codes~[36] to nonsystematic encodings, world-dependent budgets, and arbitrary fault-support families, differing from independent per-query noise~[18, 21] and fixed corrupted responses~[39] by allowing fresh history-dependent response laws at persistent blind locations. Our risk-region reductions and referral tariffs (Section~5) sit in the lineage of experiment comparison~[4], optimal rejection~[13], minimax capacity testing~[23], and dominant-experiment composition~[28], adding backward interval repair and single-report gluing. Our time-varying affinity bounds (Section~8) build on Kakutani's product dichotomy~[29], convex robust tests under conditional constraints~[20, 27], adversarial/sequential testing~[6, 41, 17, 42, 40], and Byzantine sensor networks~[43, 37], adding the finite-prefix support cutoff needed when pairs compete for perfect actions. Detailed per-paper comparisons and verified links appear in \texttt{LITERATURE.md}.

## 10. Limitations and Open Problems

1. **Honest prescription and incentives.** We assume the honest side executes a prescribed deterministic function of its observation and public history. Whether training procedures converge to honest play---especially when the honest advocate lacks knowledge of the judge's blind spots---is outside our model.
2. **Uncharged offline computation.** The verifier has free access to the public candidate table and comparison rules. Designing computationally efficient verifiers that approach the $m \ge k + C_v$ threshold on structured problem families remains open.
3. **Conditional vs.\ marginal reliability.** Our upper bounds rely on conditional accuracy in $[p, 1]$ after every public history on intact entries. As Proposition~3 shows via the echo judge, marginal accuracy alone is insufficient; empirically certifying conditional reliability of human or neural judges under adversarial transcripts is an open problem.
4. **Near-optimal and even-$k$ exact thresholds.** Theorem~1 gives an exact characterization at the strict odd-$k$ testing optimum $R_k$, while Theorem~2 provides a packing lower bound for $\delta \in (R_k, R_{k-1})$. Pinning down the exact communication complexity of $\varepsilon$-suboptimal robust testing at arbitrary $\delta$ remains open.
5. **Infinite worlds under moving menus.** The finite-prefix support cutoff (Theorem~11) uses finiteness of $W$ to pick a uniform cutoff time $t$ across all finite-energy pairs; extending this characterization to infinite world spaces requires additional compactness or topology assumptions.

## Appendix A. Machine-Checked Verification in Lean~4

All definitions, lemmas, and theorems in this paper are formalized in Lean~4.33.0 (\texttt{leanprover/lean4:v4.33.0}) against pinned public Mathlib~\texttt{v4.33.0} (commit \texttt{db584cd6d46c92f209a44c0f1c829460d327499d}). Every module is compiled with \texttt{moreLeanArgs = ["--trust=0"]} in \texttt{lakefile.toml}, and \texttt{Audit.lean} inspects the complete import closure of \texttt{Debate} by defining module (covering private, generated, and auxiliary constants), rejecting any custom axiom or non-standard axiom dependency.

Running \texttt{./run.sh} from the paper directory checks source integrity (zero \texttt{sorry}, \texttt{admit}, \texttt{native_decide}, \texttt{unsafe}, \texttt{implemented_by}, \texttt{extern}, or custom \texttt{axiom}), compiles the library under \texttt{--trust=0}, and executes \texttt{lake env lean --trust=0 Audit.lean}. The verified audit outputs:

```text
Debate: 32 modules, 1659 declarations, 936 theorems;
axioms [Quot.sound, Classical.choice, propext]
```

Source inspection across all 32 library modules counts 101 explicit \texttt{theorem} commands and 280 explicit \texttt{lemma} commands (including \texttt{private} and \texttt{@[simp]} declarations); the 936 kernel theorem constants include generated auxiliaries.

## Appendix B. Lean~4 Module and Theorem Map

All constants reside in namespace \texttt{Debate.} and are imported via \texttt{Debate.lean}.

| Topic | Modules (\texttt{Debate/*.lean}) | Key entry points |
| --- | --- | --- |
| Public games \ | prices | \texttt{Game}, \texttt{Channel}, \texttt{Value}, \texttt{Exact} | \texttt{Arena.meets_iff}, \texttt{Arena.price_iff}, \texttt{Dispute.complete}, \texttt{all_budgets} |
| Testing \ | access | \texttt{Vote}, \texttt{Trial}, \texttt{Access}, \texttt{Dialogue} | \texttt{Limited.lower}, \texttt{Trial.score_risk}, \texttt{Dispute.sharp}, \texttt{phase} |
| Communication \ | KW | \texttt{KW}, \texttt{Capacity}, \texttt{Star}, \texttt{Gate}, \texttt{Commitment} | \texttt{Dispute.kw_iff}, \texttt{kw_full}, \texttt{KW.fibre}, \texttt{KW.cover}, \texttt{KW.send}, \texttt{Packing.tradeoff}, \texttt{Search.kw}, \texttt{Tree.minimax} |
| Partial info \ | witness | \texttt{Partial}, \texttt{Witness} | \texttt{Can.one_lower}, \texttt{Spot.label_control}, \texttt{control_kw}, \texttt{control_odd}, \texttt{honest_help}, \texttt{Witness.comparison}, \texttt{silent}, \texttt{semantic}, \texttt{kw}, \texttt{informed_odd}, \texttt{informed}, \texttt{strict_odd}, \texttt{review_gap} |
| Pair \ | selective risk | \texttt{Costs}, \texttt{Referral}, \texttt{Examples} | \texttt{Pair.repair}, \texttt{Dispute.reduction}, \texttt{selective}, \texttt{selective_value} |
| Uniform sampling | \texttt{Spot}, \texttt{Uniform} | \texttt{Spot.tests}, \texttt{Spot.review}, \texttt{Single.project}, \texttt{Single.sharp} |
| Fault separation | \texttt{Distance}, \texttt{Bias}, \texttt{Boundary}, \texttt{Threshold} | \texttt{Fault.union_iff}, \texttt{distance_iff}, \texttt{one_fault}, \texttt{Judge.emits_iff}, \texttt{obstruction}, \texttt{Block.stationary_iff} |
| Moving schedules | \texttt{Signal}, \texttt{Amplification}, \texttt{Energy}, \texttt{Frontier}, \texttt{Faults} | \texttt{Block.focus}, \texttt{amortize}, \texttt{converse}, \texttt{exponential}, \texttt{cut_lower}, \texttt{amplification_iff}, \texttt{Menu.moving_iff} |
| Countergames | \texttt{Countergames}, \texttt{Dependence} | \texttt{Parity.finite_opportunity}, \texttt{Spot.moving_spot}, \texttt{Echo.exact}, \texttt{Dispute.certainty} |

*Complete map of the 32 Lean~4 modules in \texttt{Debate*

## References

[1] S.~Adam-Day and L.~Hammond. Neural interactive proofs. In *Proc.\ ICLR 2025*. <https://proceedings.iclr.cc/paper_files/paper/2025/file/d55b8d2f6f6e6d130cbda350ff2a123c-Paper-Conference.pdf>

[2] C.~Anil, G.~Zhang, Y.~Wu, and R.~Grosse. Learning to give checkable answers with prover-verifier games. *arXiv:2108.12099*, 2021. <https://arxiv.org/pdf/2108.12099>

[3] B.~Barnes. Debate update: Obfuscated arguments problem. *AI Alignment Forum*, 2020. <https://www.alignmentforum.org/posts/PJLABqQ962hZEqhdB/debate-update-obfuscated-arguments-problem>

[4] D.~Blackwell. Equivalent comparisons of experiments. *Annals of Mathematical Statistics*, 24(2):265--272, 1953.

[5] S.~R.~Bowman, J.~Hyun, E.~Perez, E.~Chen, C.~Pettit, S.~Heiner, et al. Measuring progress on scalable oversight for large language models. *arXiv:2211.03540*, 2022. <https://arxiv.org/pdf/2211.03540>

[6] F.~G.~S.~L.~Brand\~{a}o, A.~W.~Harrow, J.~R.~Lee, and Y.~Peres. Adversarial hypothesis testing and a quantum Stein's lemma for restricted measurements. *arXiv:1308.6702*, 2013/2014. <https://arxiv.org/pdf/1308.6702>

[7] J.~Brown-Cohen, G.~Irving, and G.~Piliouras. Scalable AI safety via doubly-efficient debate. In *Proc.\ 41st ICML*, PMLR 235:4585--4602, 2024. <https://arxiv.org/pdf/2311.14125>

[8] J.~Brown-Cohen, G.~Irving, G.~Piliouras, L.~Chen, J.~Li, and Z.~Xun. Avoiding obfuscation with prover-estimator debate. *arXiv:2506.13609*, 2025/2026. <https://arxiv.org/pdf/2506.13609>

[9] J.~Brown-Cohen, G.~Irving, S.~C.~Marshall, I.~Newman, G.~Piliouras, and M.~Szegedy. Debate is efficient with your time. *arXiv:2602.08630*, 2026. <https://arxiv.org/pdf/2602.08630>

[10] M.~D.~Buhl, J.~Pfau, B.~Hilton, and G.~Irving. An alignment safety case sketch based on debate. *arXiv:2505.03989*, 2025. <https://arxiv.org/pdf/2505.03989>

[11] M.~V.~Carro, D.~A.~Mester, F.~Nieto, O.~A.~Stanchi, G.~E.~Bergman, G.~F.~G.~Marrafini, et al. Humans correct their judgments through debate, but weaker AI models do not. *arXiv:2610.28539*, 2026. <https://arxiv.org/pdf/2610.28539>

[12] L.~Chen, Y.~T.~Kalai, and Z.~Xi. How to avoid debate: Scalable AI safety via doubly-efficient interactive proofs. In *Proc.\ 43rd ICML*, PMLR 306, 2026. <https://proceedings.mlr.press/v306/chen26bc.html>

[13] C.~K.~Chow. On optimum recognition error and reject tradeoff. *IEEE Trans.\ Information Theory*, 16(1):41--46, 1970. <https://doi.org/10.1109/TIT.1970.1054406>

[14] A.~Condon, J.~Feigenbaum, C.~Lund, and P.~Shor. Random debaters and the hardness of approximating stochastic functions. *Chicago J.\ Theoretical Computer Science*, 1995(4), 1995. <https://cjtcs.cs.uchicago.edu/articles/1995/4/cj95-04.pdf>

[15] E.~Elasky, F.~Nakasako, and N.~Goyal. Debate helps weak judges reward stronger models. *arXiv:2605.27483*, 2026. <https://arxiv.org/pdf/2605.27483>

[16] J.~Engels, D.~D.~Baek, S.~Kantamneni, and M.~Tegmark. Scaling laws for scalable oversight. In *Advances in Neural Information Processing Systems 38 (NeurIPS 2025)*, 2025. <https://proceedings.neurips.cc/paper_files/paper/2025/file/8c3caae2f725c8e2a55ecd600563d172-Paper-Conference.pdf>

[17] M.~Fau\ss{}, A.~M.~Zoubir, and H.~V.~Poor. Minimax optimal sequential hypothesis tests for Markov processes. *arXiv:1811.04286*, 2018. <https://arxiv.org/pdf/1811.04286>

[18] U.~Feige, P.~Raghavan, D.~Peleg, and E.~Upfal. Computing with noisy information. *SIAM J.\ Computing*, 23(5):1001--1018, 1994.

[19] U.~Feige and J.~Kilian. Making games short. In *Proc.\ 29th ACM STOC*, pp.\ 506--516, 1997. <https://doi.org/10.1145/258533.258644>

[20] A.~Goldenshluger, A.~Juditsky, and A.~Nemirovski. Hypothesis testing by convex optimization. *Electronic J.\ Statistics*, 9(2):1645--1712, 2015 (*arXiv:1311.6765*). <https://arxiv.org/pdf/1311.6765>

[21] Y.~Gu, X.~Li, and Y.~Xu. Tight bounds for noisy computation of high-influence functions, connectivity, and threshold. *arXiv:2502.04632*, 2025. <https://arxiv.org/pdf/2502.04632>

[22] R.~Holland, L.~Zhu, and J.~Xue. When honesty is not enough in AI debate. *arXiv:2609.29189*, 2026. <https://arxiv.org/pdf/2609.29189>

[23] P.~J.~Huber and V.~Strassen. Minimax tests and the Neyman--Pearson lemma for capacities. *Annals of Statistics*, 1(2):251--263, 1973. <https://doi.org/10.1214/aos/1176342363>

[24] C.~Ikenmeyer, B.~Komarath, and N.~Saurabh. Karchmer--Wigderson games for hazard-free computation. In *Proc.\ 14th ITCS*, LIPIcs 251, 74:1--74:25, 2023. <https://doi.org/10.4230/LIPIcs.ITCS.2023.74>

[25] G.~Irving, P.~Christiano, and D.~Amodei. AI safety via debate. *arXiv:1805.00899*, 2018. <https://arxiv.org/pdf/1805.00899>

[26] G.~Irving. Dodging systematic human errors in scalable oversight. *AI Alignment Forum*, May 2025. <https://www.alignmentforum.org/posts/EgRJtwQurNzz8CEfJ/dodging-systematic-human-errors-in-scalable-oversight>

[27] A.~Juditsky and A.~Nemirovski. Hypothesis testing via affine detectors. *Electronic J.\ Statistics*, 10(2):2204--2242, 2016 (*arXiv:1604.02576*). <https://arxiv.org/pdf/1604.02576>

[28] P.~Kairouz, S.~Oh, and P.~Viswanath. The composition theorem for differential privacy. In *Proc.\ 32nd ICML*, PMLR 37:1376--1385, 2015. <https://proceedings.mlr.press/v37/kairouz15.html>

[29] S.~Kakutani. On equivalence of infinite product measures. *Annals of Mathematics*, 49(1):214--224, 1948.

[30] M.~Karchmer and A.~Wigderson. Monotone circuits for connectivity require super-logarithmic depth. *SIAM J.\ Discrete Mathematics*, 3(2):255--265, 1990. <https://doi.org/10.1137/0403021>

[31] Z.~Kenton, N.~Y.~Siegel, J.~Kram\'{a}r, J.~Brown-Cohen, S.~Albanie, J.~Bulian, et al. On scalable oversight with weak LLMs judging strong LLMs. *arXiv:2407.04622*, 2024. <https://arxiv.org/pdf/2407.04622>

[32] Z.~Kenton, L.~Janzer, R.~Greig, T.~H.~Teh, K.~Tyshchuk, J.~Brown-Cohen, et al. Debate training reduces reward hacking in RLAIF. *arXiv:2608.17776*, 2026. <https://arxiv.org/pdf/2608.17776>

[33] A.~Khan, J.~Hughes, D.~Valentine, L.~Ruis, K.~Sachan, A.~Radhakrishnan, et al. Debating with more persuasive LLMs leads to more truthful answers. In *Proc.\ 41st ICML*, PMLR 235, 2024. <https://proceedings.mlr.press/v235/khan24a.html>

[34] J.~H.~Kirchner, Y.~Chen, H.~Edwards, J.~Leike, N.~McAleese, and Y.~Burda. Prover-verifier games improve legibility of LLM outputs. *arXiv:2407.13692*, 2024. <https://arxiv.org/pdf/2407.13692>

[35] T.~Lechner, V.~Pathak, S.~Sabato, and R.~Urner. Towards a theory of learnability via debate. *arXiv:2611.17303*, 2026. <https://arxiv.org/pdf/2611.17303>

[36] A.~Lenz, R.~Bitar, A.~Wachter-Zeh, and E.~Yaakobi. Function-correcting codes. *IEEE Trans.\ Information Theory*, 69(9):5604--5618, 2023 (*arXiv:2102.03094*). <https://arxiv.org/pdf/2102.03094>

[37] Z.~Li, Y.~Mo, and F.~Hao. Distributed sequential hypothesis testing with Byzantine sensors. *IEEE Trans.\ Signal Processing*, 69:3044--3058, 2021. <https://zs-li.github.io/public/papers/tsp20.pdf>

[38] J.~Li, Z.~Xun, L.~Chen, and J.~Brown-Cohen. How to have a sensitive debate: An instance-optimal protocol for AI debate. *arXiv:2610.02557*, 2026. <https://arxiv.org/pdf/2610.02557>

[39] A.~Mazumdar and B.~Saha. Clustering with noisy queries. In *Advances in Neural Information Processing Systems 30 (NeurIPS 2017)*, 2017. <https://proceedings.neurips.cc/paper_files/paper/2017/file/db5cea26ca37aa09e5365f3e7f5dd9eb-Paper.pdf>

[40] E.~Modak, M.~Bakshi, B.~K.~Dey, and V.~M.~Prabhakaran. Sequential adversarial hypothesis testing. *arXiv:2511.10181*, 2025. <https://arxiv.org/pdf/2511.10181>

[41] M.~Naghshvar and T.~Javidi. Sequentiality and adaptivity gains in active hypothesis testing. *IEEE J.\ Selected Topics in Signal Processing*, 7(5):768--782, 2013 (*arXiv:1211.2291*). <https://arxiv.org/pdf/1211.2291>

[42] A.~Pensia, V.~Jog, and P.-L.~Loh. The sample complexity of simple binary hypothesis testing. In *Proc.\ 37th COLT*, PMLR 247, 2024. <https://proceedings.mlr.press/v247/pensia24a.html>

[43] X.~Ren, J.~Yan, and Y.~Mo. Binary hypothesis testing with Byzantine sensors: Fundamental trade-off between security and efficiency. *IEEE Trans.\ Signal Processing*, 66(6):1454--1468, 2018. <https://yilinmo.github.io/public/papers/tsp17.pdf>

`
