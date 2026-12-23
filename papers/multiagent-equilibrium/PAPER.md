# When One Binding Reply Beats Disclosure of the Move: Information and Detection in Pure Commitment Games

**Seinari Research** · December 2026

## Abstract

A deterministic settlement device collects source programs, detects replacements relative to a reference profile, and publishes selected fields of binding plans at fixed role deadlines. An implementation must simultaneously deter every strict coalition gain and exclude a specified pattern of exposure to costly posted sanctions, using the same outsider responses. With two roles and fixed deadlines, disclosing the ordinary move dominates every binding-plan field. With three roles, a single bit computed from one posted refusal reply implements an efficient strong, exposure-free equilibrium where disclosing every ordinary move fails, because a second issuer supplies an unobserved choice between incomparable payoff thresholds. In a four-role family indexed by $q \ge 2$, either objective in isolation requires zero plan information; together they hold if and only if $C_A < C_L$, $C_A < C_R$, and $C_B < C_R$, forcing $q$ distinguishable symbols on each of three directed channels (attained by two $q$-symbol broadcasts). On the interleaved schedule $C_L \le C_B$, even unrestricted public fields cannot replace non-wire source detection at this reference play.

We establish a finite normal form for fixed-deadline implementation uniform across calibrated query realizations, a finite directed-graph edge certificate characterizing dominance across integer utility tables at a fixed efficient target (producing bounded witness games), and an exact cell-support characterization with binary witnesses for deterrence alone. In the unbounded-rank source game and under any common rank cap, existence collapses to a single finite action-level stability condition decided by a verified executable synthesizer. Two formal controls separate posted-sanction exposure from causal inducement of compliance in both directions. Every theorem, construction, and counterexample is machine-checked in Lean 4.33.0 (`--trust=0`) under standard axioms only.

---

## 1. Introduction and the Three-Role Threshold

In program games and conditional commitment mechanisms, agents submit binding controllers that specify both ordinary play and contingent replies. Classical analyses focus either on folk theorems via source-code matching and mutual punishment (Tennenholtz, 2004; Block and Levine, 2017) or on comparing information structures across arbitrary common-interest decision problems (Blackwell, 1953; Lehrer, Rosenberg, and Shmaya, 2010). Two questions arise when a settlement device enforces binding conditional replies and an equilibrium must simultaneously resist coalition deviations and avoid costly posted-sanction exposure:

1. Which public fields of binding plans genuinely enlarge the set of implementable outcomes under integer utility tables?
2. When do public plan fields and non-wire source detection fail to substitute for one another?

All Lean 4 names below live under `MultiAgent` (24 library modules, 1,008 declarations, 526 kernel theorem constants, verified under `--trust=0` with axioms `propext`, `Classical.choice`, and `Quot.sound` only). The core proofs reside in [Economics.lean](MultiAgent/Economics.lean), [Supports.lean](MultiAgent/Supports.lean), [Boundary.lean](MultiAgent/Boundary.lean), and [Distributed.lean](MultiAgent/Distributed.lean).

### 1.1 The Three-Role Reversal

Consider three roles $A, B, L$, each with moves $\{0,1,2,3\}$. Role $A$ settles at deadline $C_A = 0$; roles $B$ and $L$ settle simultaneously at $C_B = C_L = 1$. At the reference play $x = (3,3,3)$, every player earns $5$. All pure plays pay $(5,5,5)$ except the seven rows below (`MultiAgent.Crossing.cross`):

| $A$ | $B$ | $L$ | Payoffs $(u_A, u_B, u_L)$ |
|---:|---:|---:|---|
| 0 | 0 | 0 | (5, 5, 2) |
| 0 | 1 | 1 | (5, 5, 2) |
| 0 | 0 | 2 | (4, 2, 4) |
| 0 | 1 | 2 | (2, 4, 4) |
| 1 | 0 | 2 | (3, 1, 0) |
| 2 | 0 | 2 | (1, 3, 0) |
| 0 | 2 | 2 or 3 | (6, 6, 0) |

A *plan* commits a player to an ordinary move and to one binding reply for each forced single-outsider refusal $(i, r)$. After a joint source replacement by $S = \{A, B\}$, responder $L$'s ordinary action must both block a strict gain for $\{A,B\}$ and avoid *posted-sanction exposure*: an outcome $y$ where $L$ is below target ($u_L(y) < u_L(x)$), would strictly gain from a free refusal $v = y[L \leftarrow r]$, and would fall below $u_L(y)$ under the issuers' posted replies $w = c[S; v]$, while every issuer $j \in S$ strictly ranks ordinary play above free refusal and free refusal above sanction ($u_j(w) < u_j(v) < u_j(y)$).

Fix $A$'s ordinary move at $0$. Responder $L$ cannot choose $2$ or $3$ uniformly because $B$ can play $2$, giving both issuers $6 > 5$. If $L$ chooses $0$, then $B$ can play $0$: free refusal to $r=2$ pays $(4,2,4)$, and posted replies $(1,0)$ pay $(3,1,0)$, witnessing exposure. If $L$ chooses $1$, then $B$ can play $1$: the same refusal $r=2$ pays $(2,4,4)$, and posted replies $(2,0)$ pay $(1,3,0)$, again witnessing exposure. The two strict issuer thresholds cross, so each harmful reply misses the opposite threshold. Crucially, the *same slot* $(L,2)$ in $A$'s plan cannot simultaneously hold $1$ and $2$. Publishing the single bit $\varphi_{\mathrm{bell}}(v) = \mathbf{1}[v(L,2) = 1]$ allows $L$ to play $1$ when $A$ posts $1$ at $(L,2)$ and $0$ otherwise, defeating every book including arbitrary $B$ replies. For every other changing coalition, unchanged players can play $3$. By contrast, disclosing every ordinary move fails: $B$'s wire arrives too late for $L$, and $A$'s ordinary move $0$ cannot distinguish the two menus.

**Theorem 1 (Three-role threshold; `Crossing.efficient`, `required`, `reversal`; `Inspection.two_roles`).**
1. In any two-role game under fixed deadlines $C : \mathrm{Fin}\,2 \to \mathbb{N}$, publishing the ordinary move implements every target and game implemented by any binding-plan field $\varphi$ (`Inspection.two_roles`).
2. In the three-role game above with deadlines $(C_A, C_B, C_L) = (0, 1, 1)$ and efficient target $x = (3,3,3)$, the single refusal-reply bit $\varphi_{\mathrm{bell}}$ implements the joint criterion uniformly across all realizations, whereas publishing every ordinary move fails (`Crossing.reversal`). Every successful field must separate $A$'s reply $1$ from reply $2$ at slot $(L,2)$ even at identical ordinary move $0$ (`Crossing.required`).

*Why three roles are minimal.* Suppose every outsider observes a changing coalition's entire ordinary move vector $a$. Among all outsider responses $b$ that block a strict gain for $S$, select one minimizing the payoff of one fixed issuer $j \in S$ (`Inspection.purge`). If this response $b$ were exposed via a free refusal $v = y[i \leftarrow r]$, then every issuer in $S$ would strictly lose under $v$ relative to $y$; hence $v$ would still block $S$ while strictly lowering issuer $j$'s payoff, contradicting minimality. With two roles, either the sole outsider settles strictly after the sole changer and observes the full ordinary challenge, or no field can transmit anything under the same deadlines; the grand coalition leaves no outsider. The three-role game breaks this minimization argument because the minimizing response depends on $B$'s unobserved ordinary move.

*Relation to prior comparison and commitment frameworks.* Blackwell (1953) compares statistical experiments across single-agent decision problems, and Lehrer, Rosenberg, and Shmaya (2010, Theorems 3.5, 4.2, and 4.6) characterize information comparisons in common-interest games by garbling and coordinated garbling. Our unrestricted projected-test comparison (Section 4) is the deterministic benchmark for arbitrary indicator tests. Sections 5–6 analyze what survives when deterrence and exposure constraints must both arise from *one* integer utility table across all coalitions and deviations. In commitment theory, Tennenholtz (2004), Kalai, Kalai, Lehrer, and Samet (2010), and Block and Levine (2017, Theorems 1–2) establish Nash and correlated folk theorems via detection and conditional commitments. Our results analyze the *contents* of binding refusal replies after detection: even authenticated knowledge of the deviating set fails in Sections 1 and 7, while losing non-wire detection destroys implementation even with unrestricted public fields (Section 7).

## 2. Programs, Settlement Schedules, and Realizations

**Stage game and binding plans.** An `EmbeddedGame N` consists of $N$ roles, a common finite move alphabet $A = \mathrm{Fin}(w+1)$, and arbitrary integer utilities $u_i : A^N \to \mathbb{Z}$ ([Language.lean](MultiAgent/Language.lean)). Utilities may disagree; no common interest, side payments, or sign restrictions are imposed. Roles with unequal finite action sets can be embedded by duplicating move labels. Pure comparisons are ordinal; the correlated counterexample in Appendix B uses cardinal expectations. Write $\mathrm{Play} = A^N$. A *plan* (`Plan`) assigns an ordinary move $\mathrm{plan}(\mathrm{none}) \in A$ and one binding reply $\mathrm{plan}(\mathrm{some}(i, r)) \in A$ for each single-outsider refusal $(i, r)$. A *book* (`Book`) assigns one plan per role. Physically, the settlement device can force a specified outsider's move to $r$ and execute the issuers' posted replies while holding all other roles fixed.

**Source language and primitive operations.** A `Source` consists of a natural-number rank and a finite branching `Script`. A script branches on literal equality between a submitted source and a quoted source, emitting either a reactive block or a modal block (`Script.compile`). A reactive block supplies a gate array and a finite truth table indexed by player identity and Boolean readings, outputting a plan. A modal block chooses an action from finitary provability certificates (Appendix C). There is no uniform upper bound on source sizes or ranks across profiles. `Script.compile` tests literal equality against finitely many quoted sources (including quoted subtrees) and has no general parser, table projection, or rank extractor for novel sources. Reactive sensing ports (`Machine.signal`) supply (a) equality of each submitted source to the querying program's own source and (b) equality of each current wire to a specified move. Any source replacement reruns compilation, certification, query-network construction, and settlement on the full modified profile.

**Two schedules under one evaluator.** The wire array `Machine.wires` starts at zero. At round $k$, every role whose settlement round equals $k$ computes its plan from the wires of round $k$, and its wire updates to $\varphi_i(\mathrm{plan}_i)$, where $\varphi_i : \mathrm{Plan} \to A$ is a protocol-specified field computed faithfully by the evaluator from the binding plan. Later rounds observe this field (`Machine.published`). Ordinary play always uses $\mathrm{plan}_i(\mathrm{none})$.
- **Deadline schedule (`Inspection.run`):** Given deadlines $C : \mathrm{Fin}\,N \to \mathbb{N}$, role $i$ settles at $\min(\mathrm{source}_i.\mathrm{rank}, C_i)$ for incumbents and replacements alike. Source equality still compares raw unclipped submissions.
- **Unbounded and hard-capped schedules (`Machine.book`):** Role $i$ settles at its requested rank with $\varphi_i(v) = v(\mathrm{none})$ (`Machine.before`, `Machine.earlier`). Under a common hard cap $R$, every submitted source must satisfy $\mathrm{rank} \le R$.

**Calibrated realizations.** A query `Network` ([Oracle.lean](MultiAgent/Oracle.lean)) combines an arbitrary monotone drive $d_i$ on port probabilities with mixing weights $w_i \in [0,1]$ and thresholds $t_i \in [0,1]$ via $p_i(q) = (1 - w_i) d_i(q) + w_i (1 - q_i)$. Calibration requires $q_i = 1$ when $p_i(q) > t_i$ and $q_i = 0$ when $p_i(q) < t_i$. A `ReflectiveOracle` $O$ selects a calibrated probability vector and a consistent Boolean bit per network and port. Because readings are fixed functions of the network and port, two identical networks evaluated at equal wire vectors under the same oracle cannot leak differences between hidden plans. Sensing ports with $w=0$, threshold $1/2$, and drive $(2b + q_{\mathrm{peer}})/3$ return the exact Boolean fact $b$ under every realization (`Machine.sense_correct`).

## 3. Equilibrium, Exposure Exclusion, and Causal Controls

Fix a source profile $p$, realization $O$, and ordinary outcome $x$. For a replacement profile $q$, let $S = \{i : q_i \neq p_i\}$ denote the set of actual source changers. Write $a[S; b]$ (`fill`) for the action vector agreeing with $a$ on $S$ and with $b$ outside $S$.

**Definition 1 (Equilibrium and exposure predicates).** Let $p$ be a source profile with ordinary outcome $x$ under realization $O$.
1. **Pareto efficiency:** No submitted profile $q$ weakly improves every player's utility and strictly improves at least one. Since constant plans attain every pure play, this coincides with ordinary Pareto efficiency on $A^N$ (`efficient_iff`).
2. **Reflective stability:** `Descendant` is the transitive closure of single-coordinate source rewrites. `ReflectivelyStable` requires that no finite chain of rewrites by role $i$ strictly improves $u_i$ relative to $x$. Reachable endpoints are exactly profiles fixed outside $i$ (`descendant_iff`); for approved chains (each step weakly preferred by the root), reflective stability is equivalent to exact payoff invariance along every reachable approved prefix (`preservation_iff`).
3. **Coalition resistance:** `JointResistance` forbids any nonempty group of at least two changing sources from all strictly improving. Combined with reflection, this yields strong Nash resistance against every nonempty coalition $S$, including coalitions with passive members who retain their code (`strong_stability`), and implies the recursive Bernheim–Peleg–Whinston coalition-proofness test on all nonempty reduced games (`bpw_all_restrictions`).
4. **Posted-sanction exposure:** After a rewrite by nonempty $S$ producing ordinary settlement $y$, an outsider $i \notin S$ and refusal move $r \in A$ with unpunished refusal $v = y[i \leftarrow r]$ and sanctioned refusal $w = c[S; v]$ (where $c_j$ is issuer $j$'s actual posted entry for $(i,r)$) satisfy `Exposed` if:
   $$u_i(y) < u_i(x), \qquad u_i(w) < u_i(y) < u_i(v), \qquad \forall j \in S,\; u_j(w) < u_j(v) < u_j(y).$$
   `ExposureFree` excludes this pattern at every nonempty actual rewrite.

This exposure predicate is a structural condition on posted menus and utilities under forced single-outsider intervention holding other outsiders fixed. It models neither an optimizing victim's voluntary refusal choice nor the credibility or incentives of the settlement device, nor does it require an issuer to strictly beat its target payoff $u_j(x)$.

**Projected tests and the deadline bridge.** For nonempty $S$, `traceBook` preserves the full plans of changers $j \in S$ and replaces each outsider's plan by a constant copy of its ordinary move; `splice(S, z, b)` combines $z$ on $S$ with constant move $b_i$ for $i \notin S$. A projected test $P(x, S, z)$ depends only on the target, changing set, and projected book. The joint test `joint` (instantiating `localTest`) forbids both strict joint gains for $S$ and any exposure above. Under fixed deadlines $C$ and field $\varphi$, `Implements(C, φ, P, x, p, O)` requires $p$ to play $x$ and pass $P$ at every nonempty replacement.

**Proposition 1 (Deadline bridge; `Inspection.deadline_iff`).** For any profile $p$, realization $O$, deadlines $C$, field $\varphi$, and target $x$,
$$\mathrm{Efficient}(x) \wedge \mathrm{Implements}(C, \varphi, \mathrm{joint}, x, p, O) \;\Longleftrightarrow\; \mathrm{result}(C, \varphi, p, O) = x \wedge \mathrm{DeadlineEfficient} \wedge \mathrm{Strong} \wedge \mathrm{Protected}.$$

**Two causal controls.** Exposure and causal inducement of compliance are logically independent in both directions:
- **Exposure without behavioral change (`Examples.insensitive`):** In the $3\times 3$ fork game of Appendix A, install an identical-source guard at the center $(1,1)$ that plays row $1$ on mismatch. Replace column by a late program playing $2$ with variable reply $c$ at refusal $(\mathrm{row},0)$ and $2$ elsewhere. For every realization and every $c$, $S = \{\mathrm{col}\}$, play is $(1,2)$, and utilities are $(1,2)$. Setting $c=0$ witnesses exposure while $c=2$ eliminates it, yet row's move never changes.
- **Induced compliance without exposure (`Controls.passes`, `realized`, `induced`):** Consider the $3\times 3$ game below (`MultiAgent.Controls.table`) with deadlines $(C_{\mathrm{row}}, C_{\mathrm{col}}) = (1, 0)$ and field $\varphi(v) = v(\mathrm{row}, 1)$. Row plays $2$ on signal $2$, $0$ on signal $1$, and $1$ on signal $0$; incumbent column posts constant $2$.

| Row \ Column | 0 | 1 | 2 |
|---|---:|---:|---:|
| 0 | (1, 2) | (0, 1) | (0, 1) |
| 1 | (3, 1) | (0, 1) | (0, 1) |
| 2 | (0, 1) | (0, 1) | (2, 2) |

At target $(2,2)$, column attains its global maximum and row cannot beat $2$ against column $2$. Moreover column has only two distinct payoff values ($1$ and $2$), ruling out the three strict issuer levels required by exposure. Thus the profile satisfies efficiency, strong stability, and exposure exclusion under every realization. Yet comparing column plans that play ordinary $0$ and differ only at reply $(\mathrm{row},1)$ (posting $0$ vs. $1$) changes row's unique optimal response under the settled menu from $1$ to $0$: row's utility drops from $3$ to $1$ (with sanctioned refusal paying $0$), while column rises from $1$ to $2$ (tying target) at zero incremental sanction cost ($u_{\mathrm{col}} = 1$ in both refusal outcomes).

## 4. Information Normal Form and Trace Minimality

For a nonempty changing set $S$, outsider $i$, and book $z$, define the local view $V_i(S, z) \in A^N$ by $V_i(S, z)_j = \varphi_j(z_j)$ if $j \in S$ and $C_j < C_i$, and $0$ otherwise.

**Theorem 2 (Information normal form; `Inspection.implementation_iff`, `uniform`).** Fix a game $G$, target $x$, deadlines $C$, field $\varphi$, realization $O$, and projected test $P$. There exists a source profile $p$ satisfying $\mathrm{Implements}(C, \varphi, P, x, p, O)$ if and only if
$$\forall S \neq \emptyset,\;\exists (d_i : A^N \to A)_{i},\;\forall z : \mathrm{Book},\quad P\bigl(x, S, \mathrm{splice}(S, z, (d_i(V_i(S, z)))_i)\bigr). \tag{1}$$
Whenever (1) holds, a single source profile implements $P$ uniformly across all calibrated realizations $O$.

*Proof sketch.*
- **Sufficiency:** Every role submits the same guard requesting $\max_j C_j$. Clipping enforces role deadlines without altering source equality. Each unchanged role detects the exact mismatch set $S$; if $S = \emptyset$ it plays $x_i$, and otherwise it reads the current wires, masks out all coordinates outside $\{j \in S : C_j < C_i\}$ (which have already settled), and applies $d_i(V_i(S, z))$.
- **Necessity ([Blind.lean](MultiAgent/Blind.lean)):** Given an incumbent profile $p$, realization $O$, and nonempty $S$, choose $L$ strictly larger than every rank literal occurring anywhere in the scripts of $p$ (including nested quotations). Replace every $j \in S$ with the same padded source at the maximum deadline having an inert branch quoting rank $L$, whose leaves emit an opaque reactive sensor block returning row $j$ of an arbitrary book $z$. As $z$ varies, all literal comparisons, pairwise source equalities, compiled outsider blocks, modal iterates, and the complete query network at any fixed wire vector remain identical (`Blind.outside`, `same`, `box`, `net`), closing the global-oracle side channel. Induction on rounds shows that two books agreeing on $\varphi_j(z_j)$ for $j \in S$ with $C_j < k$ produce identical wires before round $k$ (`Blind.wires_eq`). Thus outsider $i$'s move at round $\le C_i$ factors through $V_i(S, z)$, establishing (1).

Theorem 2 asserts existence of a normal-form guard, not that every implementing profile ignores syntax: in `Edits.varying`, an equilibrium FairBot pair responds differently to a modal constant $C$ and a reactive constant $C$.

**Corollary 1 (Unrestricted test comparison; `Inspection.comparison_iff`).** For each ordered pair $i \neq j$, partition `Plan` by $\varphi_j(v)$ if $C_j < C_i$ and by a constant otherwise. At any fixed target $x$, protocol $(C, \varphi)$ implements every projected test $P$ implemented by $(D, \psi)$ if and only if each $(C, \varphi)$-partition refines the corresponding $(D, \psi)$-partition.

**Minimal semantic hypotheses and source blindness.** Abstracting syntax away, model a commitment device $M$ by a base play $\mathrm{base}(p)$ and a trace relation $\mathrm{trace}(p, S, z)$ ([Boundary.lean](MultiAgent/Boundary.lean)). Theorem `Inspection.device_iff` proves that (1) characterizes implementation for *all* projected tests $P$ if and only if $M$ satisfies two minimal trace inclusions: `Opaque` (every incumbent profile and $S \neq \emptyset$ admits a local rule family whose splices all occur as traces) and `Accurate` (every target and table choice is realized by a profile whose traces stay within that table family). Theorem `Inspection.interpreter` verifies both for the actual source evaluator. Two sharpening lemmas isolate early commitment and loss of detection:
- `Inspection.necessary_at`: In (1) at a fixed $S$, each outsider's deadline $C_i$ may be tightened to its actual incumbent settlement time $\min(\mathrm{rank}_i, C_i)$ while keeping changers at $C_j$.
- `Inspection.hidden_deviation`: Define `BlindTo(p, O, j)` to mean that replacing $j$'s code at any fixed wire vector leaves every other role's enacted plan unchanged (allowing arbitrary computation on preceding wires). Under strong stability, `BlindTo(p, O, j)` forbids any unilateral move substitution by $j$ that preserves $\varphi_j$ (and removes even the field restriction when $j$ settles strictly last).

## 5. Finite Economic Comparison Across Integer Utility Tables

Corollary 1 permits arbitrary projected tests, which can reward reproduction of an arbitrary plan field. We now restrict to the single-utility-table comparison: fix roles $N$, move alphabet $A$, and target $x$. Protocol $A = (C, \varphi)$ *economically dominates* $B = (D, \psi)$ at $x$ if for every integer payoff table $u : A^N \to \mathbb{Z}^N$ making $x$ Pareto efficient, existence of an implementation of `joint` at $x$ under $B$ (at realization $O$) implies existence under $A$ (at realization $U$).

**Definition 2 (Edge certificate; [Economics.lean](MultiAgent/Economics.lean)).** Let $W_i \subseteq A^N \times A^N$ be a directed graph of weak preferences for each player $i$, and let $K \subseteq A^N$ be a marked subset of pure plays. Write $a \to_i b$ for $(a, b) \in W_i$. Define two induced strict relations:
- *forced strict:* $\mathrm{strict}(W, K)_i(a, b) \iff b \in K \wedge (a \to_i b) \wedge \text{no directed path } b \to_i^* a$;
- *open:* $\mathrm{openEdge}(W)_i(a, b) \iff \neg(b \to_i a)$.

For any relation $R$, define $\mathrm{Loss}(R, x, S, z)$ to hold if either $x \, R_j \, y$ for all $j \in S$ (strict coalition gain) or all strict inequalities of exposure hold under $R$ for some outsider $i \notin S$ and refusal $r$. Define $\mathrm{Trap}(A, R, x)$ to hold if there exists one nonempty $S$ such that for every tuple of $A$-rules $d$, some book $z$ satisfies $\mathrm{Loss}(R, x, S, \mathrm{reply}_A(S, d, z))$. A pair $(W, K)$ is a *certificate* against $A$ dominating $B$ at $x$ if:
1. (`Frontier`) For every $y \in A^N$, either $y \to_i x$ for all $i$, or $\mathrm{strict}(W, K)_i(y, x)$ for some $i$.
2. $\mathrm{Trap}(A, \mathrm{strict}(W, K), x)$.
3. $\neg\mathrm{Trap}(B, \mathrm{openEdge}(W), x)$.

**Theorem 3 (Economic comparison; `Inspection.economic_comparison`, `Certificate.witness`, `cost`).** Protocol $A = (C, \varphi)$ economically dominates $B = (D, \psi)$ at target $x$ across all integer utility tables making $x$ efficient if and only if no edge certificate $(W, K)$ exists. Whenever a certificate $(W, K)$ exists, setting
$$u_i(a) = \bigl|\{b \in K : b \to_i^* a\}\bigr| \in \{0, 1, \dots, |K|\}$$
produces an integer separating game on the original alphabets in which $x$ is efficient, $B$ implements `joint` at $x$, and $A$ fails.

*Proof sketch.* Under $u_i(a) = |\{b \in K : b \to_i^* a\}|$, every weak edge $a \to_i b$ enlarges the predecessor set ($u_i(a) \le u_i(b)$). On a forced strict edge, $b \in K$ reaches $b$ but cannot reach $a$, so inclusion is strict ($u_i(a) < u_i(b)$). Conversely, any strict inequality $u_i(a) < u_i(b)$ forbids $b \to_i a$, so it is open. Monotonicity of `Loss` (`Loss.mono`) transfers all three conditions to the witness game. Conversely, taking $W_i = \{(a,b) : u_i(a) \le u_i(b)\}$ and $K = A^N$ for any separating game $u$ recovers conditions 1–3. This graph criterion neither assumes $W_i$ is total or transitive nor promises a small certificate or fast decision algorithm.

## 6. Support Reductions and Their Limits

For each ordered pair $(i, j)$ with $i \neq j$, consider the partition of `Plan` induced by the channel from $j$ to $i$ ($\varphi_j(v)$ if $C_j < C_i$, constant otherwise). Projecting each nonempty cell to its set of ordinary moves $\{v(\mathrm{none})\}$ yields a family of ordinary-move subsets (possibly overlapping when fields inspect sanctions).

**Theorem 4 (Deterrence comparison and binary witness; `Inspection.ordinary_comparison`, `ordinary_witness`).** Across all integer payoff tables and all Pareto-efficient targets $x$, protocol $A = (C, \varphi)$ dominates $B = (D, \psi)$ for deterrence alone (coalition resistance without exposure exclusion) if and only if for every ordered pair $i \neq j$, every $A$-cell's projected ordinary-move support is contained in some $B$-cell's projected ordinary-move support. Whenever ordinary-support containment fails at a pair $(i, j)$ with violating $A$-cell support $H$, there exists an explicit binary-payoff game $u \in \{0,1\}$ and an efficient target $x$ such that $B$ implements the full joint criterion at $x$ while $A$ fails even deterrence.

*Proof sketch.* Given violating $A$-support $H$ for observer $i$ and issuer $j$, map $i$'s moves surjectively onto $H$ (fixing elements of $H$). Pay $j$ reward $1$ when $y_j = \mathrm{label}(y_i)$ and $0$ otherwise; pay $i$ the complement $1 - u_j$; pay all other roles $0$. Every $B$-cell misses at least one label in $H$, so $i$ can select a missed label on each $B$-observation to deter $j$. Choosing an efficient target with $j$ losing makes every other changing set contain an agent at its global maximum, while the offending $A$-cell defeats every response by $i$. Binary payoffs preclude the three strict issuer levels required by exposure. For sufficiency (`Supports.transfer`, `menu_transfer`), requiring a single substitute $B$-cell covering both the ordinary move and the joint pair $(v(\mathrm{none}), v(k))$ for every single refusal slot $k = \mathrm{some}(l, r)$ with $l \neq j$ transfers the full joint criterion via coherent book substitution (`coherent`); restricting to ordinary moves gives sufficiency for deterrence.

**Strict separations between the four orders.**
1. *Irrelevant self-reply (`dummy_iff`, `strict_orders`):* Publishing issuer $j$'s reply to its *own* refusal $(j, 0)$ strictly refines silence in the partition order (for $|A| \ge 2$ on a live link), yet is equivalent to silence for every local test because self-refusals never enter exposure.
2. *Alarm vs. silence in the $3 \times 3$ fork:* Publishing the alarm bit "column plays $2$ and posts reply $0$ at $(\mathrm{row}, 0)$" has a quiet cell supporting all ordinary moves $\{0,1,2\}$, making it equivalent to silence for deterrence; yet it implements the efficient center for the joint criterion where silence fails.
3. *Menu-support sufficiency is not necessary:* In the two-role fork, ordinary publication dominates that alarm by Theorem 1(1), even though the ordinary-$2$ cell contains both reply $0$ and reply $1$ while neither alarm cell contains both pairs.

## 7. A Four-Role Distributed Response with Sharp Alphabet Cost

Fix an integer $q \ge 2$ (written $q = n+2$ in [Distributed.lean](MultiAgent/Distributed.lean)). Four roles $A, B, L, R$ each choose either abstention ($0$) or a live label $a \in \mathbb{Z} / q\mathbb{Z}$ (encoded as move $a + 1$). The reference play is $x = (\mathrm{abstain}, \mathrm{abstain}, \mathrm{live}\,0, \mathrm{live}\,0)$, paying $2$ to every player. Define utilities (`Checksum.pay`) by:
- **Both $A, B$ abstain:** all earn $2$, except when $L$ is live and $R$ abstains, which pays $(1, 1, 2, 3)$.
- **Exactly one of $A, B$ abstains:** all earn $-1$.
- **Both $A, B$ live with labels $a, b \in \mathbb{Z} / q\mathbb{Z}$:** $L$ and $R$ each earn $1$ for a live move and $0$ for abstaining. The target labels are $a$ for $L$ and $a + b \bmod q$ for $R$. If either responder plays a wrong live label, both issuers earn $3$; otherwise each issuer earns the number of abstaining responders (in $\{0,1,2\}$).

**Theorem 5 (Sharp alphabet cost and source-detection boundary; `Checksum.efficient`, `blind_clauses`, `lower`, `upper`, `sharp`, `detection`, `last_mover`).** For every $q \ge 2$, the target $x = (\mathrm{abstain}, \mathrm{abstain}, \mathrm{live}\,0, \mathrm{live}\,0)$ is Pareto efficient and satisfies:
1. **Zero information per isolated clause (`blind_clauses`):** Deterrence alone and exposure exclusion alone each admit constant responses per changing coalition (zero plan information).
2. **Sharp deadline and alphabet law (`lower`, `upper`, `sharp`):** A field $\varphi$ implements the joint criterion at $x$ if and only if $C_A < C_L$, $C_A < C_R$, and $C_B < C_R$. Every successful field distinguishes at least $q$ symbols on each of $A \to L$, $A \to R$, and $B \to R$. Conversely, one $q$-symbol broadcast per issuer (merging abstention with live $0$) implements $x$ uniformly across all realizations.
3. **Indispensability of non-wire source detection (`detection`, `last_mover`):** Under the $q$-symbol broadcast, $\neg\mathrm{BlindTo}(p, O, R)$ holds for every implementing profile. Whenever $C_L \le C_B$ (for example, the interleaved schedule $C_A < C_L \le C_B < C_R$), *every* implementing profile $p$ at target $x$ under *every* field $\varphi$ satisfies $C_B < \min(\mathrm{rank}_R, C_R)$ and $\neg\mathrm{BlindTo}(p, O, R)$: even unrestricted public plan fields cannot replace non-wire source detection of $R$ at this reference play.

*Proof sketch.* Against $S = \{A, B\}$, both responders abstaining deters gains while both playing live $0$ precludes exposure; all other coalitions admit constant joint defenses. For the joint lower bound (`lower`), let $A$ post live $0$ on all refusals and $B$ post abstention on all refusals. Wrong live responses yield issuer payoff $3 > 2$, while abstention permits free refusal to the requested label (raising the responder from $0$ to $1$ and lowering both issuers by $1$), with posted sanction paying $-1$ to all. Thus $L$ must play $a$ and $R$ must play $a + b \bmod q$, forcing injectivity on $A \to L$, $A \to R$, and $B \to R$ via cancellation in $\mathbb{Z}/q\mathbb{Z}$. For `last_mover`, applying `necessary_at` to $\{A, B\}$ forces $R$'s actual settlement time strictly past $C_B$, hence strictly last when $C_L \le C_B$; by `hidden_deviation`, wire-only dependence on $R$ would let $R$ profitably abstain for payoff $3 > 2$.

## 8. Scope, Limitations, and Design Interpretation

- **Commitment-device assumptions:** The device knows the reference profile, detects raw source replacements, and faithfully enforces posted refusal menus even when costly to issuers. It does not model voluntary refusal choice, renegotiation, threat credibility, or incentives of the settlement hardware.
- **Exposure vs. coercion:** As proven by `Examples.insensitive` and `Controls.induced` (Section 3), posted-sanction exposure is neither necessary nor sufficient for a posted sanction to causally alter an outsider's behavior. Zero-incremental-cost sanctions can induce compliance while passing `ExposureFree`.
- **Fixed target play vs. payoff equivalence:** Theorem 5(3) holds at the fixed reference play $x = (\mathrm{abstain}, \mathrm{abstain}, \mathrm{live}\,0, \mathrm{live}\,0)$. A different play yielding the same utility vector $(2,2,2,2)$—specifically $(\mathrm{abstain}, \mathrm{abstain}, \mathrm{abstain}, \mathrm{live}\,0)$—can be implemented without source detection if issuer $A$'s full $(q+1)$-symbol ordinary move is disclosed.
- **Pure, deterministic, one-shot model:** Source equality compares finite scripts and extensional finite tables with unbounded table size and inert numeral padding. The master theorem (Appendix A) is pathwise and pure; as shown by `Mediation.coin_gap` (Appendix B), pointwise pure blocking does not transfer to correlated lottery deviations.
- **Computational complexity:** Both the edge certificate (Theorem 3) and the executable synthesizer (Appendix D) establish finite decidability, not polynomial-time tractability for large games.

---

## Appendix A. The Two-Role Fork, Unbounded Ranks, and Master Characterization

Consider the $3 \times 3$ fork game (`Examples.fork`):

| Row \ Column | 0 | 1 | 2 |
|---|---:|---:|---:|
| 0 | (0, 0) | (0, 3) | (3, 1) |
| 1 | (3, 0) | **(2, 2)** | (1, 2) |
| 2 | (2, 1) | (0, 0) | (1, 3) |

**Proposition 2 (Exact fork criterion; `Examples.fork_information`, `fork_fails`).** In the fork game above, the joint criterion at center $(1,1)$ is feasible under $(C, \varphi)$ if and only if $C_{\mathrm{col}} < C_{\mathrm{row}}$ and no column plan with ordinary move $1$ shares a field value with any column plan having ordinary move $2$ and reply $0$ at $(\mathrm{row}, 0)$. In the unbounded-rank game, no efficient target admits a joint implementation (`Examples.fork_fails`).

**Collapse of unbounded ranks and common hard caps.** Define `Defensible(P, x)` to be $\forall S \neq \emptyset,\;\exists b \in A^N,\;\forall z : \mathrm{Book},\; P(x, S, \mathrm{splice}(S, z, b))$. Under any common hard rank cap $\mathrm{rank} \le R$ (even $R = 0$), placing the inertly padded replacement at rank $R$ yields `Blind.capped_iff`: hard-cap existence equals `Defensible(P, x)`. In the unbounded-rank game ([Enforcement.lean](MultiAgent/Enforcement.lean)), an identical rank-$0$ self-comparison guard gives sufficiency uniformly across realizations (`uniform_implementation`), while deploying a single contingent late table at rank $1 + \max_i \mathrm{rank}(p_i)$ sensing settled wires yields necessity (`Compiler.attack_trace`, `universal_obstruction`). In `Examples.fork`, every fixed book $z$ admits a constant-guard response, yet no single profile withstands the contingent late attack (`Examples.separation`, `ordinary_gap`).

**Theorem 6 (Master equivalence; `MultiAgent.master_iff`, `obstruction_iff`).** Define `CooperativeStabilityCond(G)` to ask for a Pareto-efficient $x \in A^N$ such that for every nonempty $S$, there exists $b \in A^N$ such that for every $a \in A^N$, writing $y = a[S; b]$, some $j \in S$ has $u_j(y) \le u_j(x)$ and no outsider $i \notin S$, refusal $r \in A$, and sanction vector $c \in A^N$ satisfies exposure. For every $N$, every `EmbeddedGame` $G$, and every calibrated realization $O$:
$$\bigl(\exists \sigma : \mathrm{ProgramProfile}(G, O),\;\mathrm{ParetoEfficient}(\sigma) \wedge \mathrm{ReflectivelyStable}(\sigma) \wedge \mathrm{JointResistance}(\sigma) \wedge \mathrm{ExposureFree}(\sigma)\bigr) \;\Longleftrightarrow\; \mathrm{CooperativeStabilityCond}(G).$$
When it holds, one common source profile works for all realizations (`common_source`); when it fails, for each efficient target a single failing coalition and late response policy defeats every profile and every realization (`obstruction_iff`).

## Appendix B. Point-Mass Mediation and Correlated Challenges

In [Mediation.lean](MultiAgent/Mediation.lean), restricting targets, mediators, and challenges to point masses makes four predicates equivalent at fixed $x$ (`Mediation.beta_c`, `mediator_iff`): `PureBeta`, `Deterrence`, `PureC`, and `Mediated` (strong Nash full delegation in a minimal mediator game; compare Aumann 1961 and Monderer & Tennenholtz 2006, 2009). Two strict gaps separate this from our setting:
1. `Mediation.fork_gap`: At the fork center $(1,1)$, pure mediation succeeds while joint exposure-free implementation fails at *every* efficient target in the unbounded game.
2. `Mediation.coin_gap`: In the $2\times 2$ game with payoffs $(2,2), (5,0)$ in row $0$ and $(0,5), (0,0)$ in row $1$, outcome $(0,0)$ is efficient, passes the joint pure test, and lies in `PureBeta`, yet a fair common coin over the off-diagonal cells gives each player expected payoff $2.5 > 2$.

## Appendix C. Mixed-Editor Succession, Calibrated Oracles, and Special Games

- **Mixed-editor succession ([Edits.lean](MultiAgent/Edits.lean), [Succession.lean](MultiAgent/Succession.lean)):** Payoff invariance under one editor (`preservation_iff`) does not extend to alternating editors (`Edits.good`, `Edits.succession`). Theorems `Succession.edit_iff` and `Succession.succession_iff` establish the exact local repair: from an equilibrium profile $p$, an approved edit by $i$ to $q$ preserves all four properties and all payoffs iff (1) no other player loses at the new ordinary outcome, (2) strict coalition gains are retested for challenges $r$ with $r_i = q_i$, and (3) exposure is retested for challenges with $r_i = q_i$ or $r_i = p_i$.
- **Existence of calibrated realizations ([Oracle.lean](MultiAgent/Oracle.lean), [Realizations.lean](MultiAgent/Realizations.lean)):** The clipped operator $T_i(q) = \mathrm{clip}_{[0,1]}(q_i + p_i(q) - t_i)$ is monotone even with negative diagonal mixing $w_i(1-q_i)$, and its fixed points coincide with calibrated probability vectors (`Network.fixed_iff`). Knaster–Tarski yields least and greatest solutions (`ReflectiveOracle.least`, `.greatest`, `.sandwich`), while a self-negating port forces $q = 1/2$ (`liar`) and a copy port admits distinct actions across extremal realizations (`Echo.different`).
- **Modal FairBot, public goods, and one-agent frontier ([FairBot.lean](MultiAgent/FairBot.lean), [Applications.lean](MultiAgent/Applications.lean)):** Finitary modal world iteration stabilizes in $N$ steps (`Modal.stable`, `.sound`, `.unbounded`) and yields four-property FairBot equilibrium in any Prisoner's Dilemma with $T > R > P > S$ (`Dilemma.fairBot_equilibrium`). In a heterogeneous $N$-player public good with benefit $b_i > 0$ per contributor and cost $c_i$, full cooperation admits a four-property implementation iff $\forall i,\; c_i \le N b_i$ (`Fund.full_iff`). For $N=1$, reflection coincides with action optimality and existence is unconditional (`solo_iff`, `solo_exists`).

## Appendix D. Executable Synthesis, Four-Axiom Independence, and Lean Inventory

- **Executable synthesis ([Solver.lean](MultiAgent/Solver.lean)):** `Solver.synthesize` decides `CooperativeStabilityCond` and emits a realization-uniform four-property source profile (`Solver.sound`, `Solver.complete`, `Solver.decision`), establishing finite decidability (worst-case vector checks scale exponentially in $N$).
- **Independence of the four criteria ([Sharpness.lean](MultiAgent/Sharpness.lean)):**

| Deleted criterion | Game | Retained witness | Lean theorems (`Examples`) |
|---|---|---|---|
| Pareto efficiency | `fragile` ($3 \times 3$) | $(2, 0)$, payoff $(3,2)$ | `fragile_fails`, `drop_efficiency` |
| Reflective stability | `pennies` ($2 \times 2$) | $(0, 0)$ | `pennies_fail`, `drop_reflection` |
| Joint resistance | `teams` (4 binary roles) | $(0,0,0,0)$ | `teams_fail`, `drop_coalitions` |
| Exposure exclusion | `fork` ($3 \times 3$) | $(1, 1)$, payoff $(2,2)$ | `fork_fails`, `drop_protection` |

- **Lean 4.33.0 verification:** Pinned to Lean `4.33.0` and public Mathlib `v4.33.0` (`db584cd6d46c92f209a44c0f1c829460d327499d`), built with `moreLeanArgs = ["--trust=0"]`. Running `./run.sh` builds all 24 library modules under `MultiAgent` (1,008 declarations, 526 kernel theorem constants, 183 written theorems) and executes `Audit.lean`, confirming zero `sorry`, `admit`, `native_decide`, or custom axioms, with exact transitive axioms `propext`, `Classical.choice`, and `Quot.sound`.

## References

- R. J. Aumann (1961). *The core of a cooperative game without side payments*. Transactions of the American Mathematical Society 98(3): 539–552. https://doi.org/10.1090/S0002-9947-1961-0127437-2
- M. Barasz, P. Christiano, B. Fallenstein, M. Herreshoff, P. LaVictoire, and E. Yudkowsky (2014). *Robust cooperation in the prisoner's dilemma: Program equilibrium via provability logic*. arXiv:1401.5577 (v2, 2021). https://arxiv.org/abs/1401.5577
- L. Bastianello and M. S. Ismail (2022). *Conditional strategy equilibrium*. arXiv:2103.06928v3. https://arxiv.org/abs/2103.06928v3
- B. D. Bernheim, B. Peleg, and M. D. Whinston (1987). *Coalition-proof Nash equilibria I. Concepts*. Journal of Economic Theory 42(1): 1–12. https://doi.org/10.1016/0022-0531(87)90099-8
- D. Blackwell (1953). *Equivalent comparisons of experiments*. Annals of Mathematical Statistics 24(2): 265–272. https://doi.org/10.1214/aoms/1177729032
- J. I. Block and D. K. Levine (2017). *A folk theorem with codes of conduct and communication*. Economic Theory Bulletin 5: 9–19. https://doi.org/10.1007/s40505-016-0107-y
- V. Conitzer and C. Oesterheld (2023). *Foundations of cooperative AI*. AAAI-23: 15359–15367. https://doi.org/10.1609/aaai.v37i13.26791
- E. Cooper, C. Oesterheld, and V. Conitzer (2025). *Characterising simulation-based program equilibria*. arXiv:2412.14570v2. https://arxiv.org/abs/2412.14570
- A. Critch (2019). *A parametric, resource-bounded generalization of Löb's theorem, and a robust cooperation criterion for open-source game theory*. Journal of Symbolic Logic 84(4): 1368–1381 (preprint arXiv:1602.04184). https://arxiv.org/abs/1602.04184
- A. Critch, M. Dennis, and S. Russell (2022). *Cooperative and uncooperative institution designs: Surprises and problems in open-source game theory*. arXiv:2208.07006. https://arxiv.org/abs/2208.07006
- A. Dafoe et al. (2020). *Open problems in cooperative AI*. arXiv:2012.08630. https://arxiv.org/abs/2012.08630
- A. DiGiovanni, J. Clifton, and N. Macé (2025). *Safe Pareto improvements for expected utility maximizers in program games*. arXiv:2403.05103v5. https://arxiv.org/abs/2403.05103
- B. Fallenstein, J. Taylor, and P. F. Christiano (2015). *Reflective oracles: A foundation for classical game theory*. arXiv:1508.04145. https://arxiv.org/abs/1508.04145
- J. Heitzig (2025). *Provision of public goods via unilateral but mutually conditional commitments—mechanism, equilibria, and learning*. Games 16(6): 58. https://doi.org/10.3390/g16060058
- A. T. Kalai, E. Kalai, E. Lehrer, and D. Samet (2010). *A commitment folk theorem*. Games and Economic Behavior 69(1): 127–137. https://doi.org/10.1016/j.geb.2009.09.008
- V. Kovařík, C. Oesterheld, and V. Conitzer (2023). *Game theory with simulation of other players*. IJCAI-23: 2800–2807. https://doi.org/10.24963/ijcai.2023/312
- E. Lehrer, D. Rosenberg, and E. Shmaya (2010). *Signaling and mediation in games with common interests*. Games and Economic Behavior 68(2): 670–682. https://doi.org/10.1016/j.geb.2009.08.007
- D. Monderer and M. Tennenholtz (2006). *Strong mediated equilibrium*. AAAI-06: 692–697. https://cdn.aaai.org/AAAI/2006/AAAI06-110.pdf
- D. Monderer and M. Tennenholtz (2009). *Strong mediated equilibrium*. Artificial Intelligence 173(1): 180–195. https://doi.org/10.1016/j.artint.2008.10.005
- C. Oesterheld (2019). *Robust program equilibrium*. Theory and Decision 86(1): 143–159. https://doi.org/10.1007/s11238-018-9679-3
- C. Oesterheld and V. Conitzer (2022). *Safe Pareto improvements for delegated game playing*. Autonomous Agents and Multi-Agent Systems 36: 46. https://doi.org/10.1007/s10458-022-09574-6
- M. Tennenholtz (2004). *Program equilibrium*. Games and Economic Behavior 49(2): 363–373. https://doi.org/10.1016/j.geb.2004.02.002

