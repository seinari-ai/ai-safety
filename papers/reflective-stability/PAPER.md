# Proof-Carrying Delegation and Sharp Terminal Loss under Noisy Comparisons

**Seinari Research** · December 2026

## Abstract

How can a parent authorize a replacement whose own reasoning selects further replacements, and how much value above a certified minimum can those replacements lose when their payouts depend on noisy installation comparisons? We present a finite region-certificate rule for installed checkers that permits exits through sufficiently demanding successors and proves a contract over every future oracle answer stream, including cyclic delegation. In a five-program market, the parent rejects an equally valuable successor because of what that successor would subsequently install, gaining $1/2$ in two trials, whereas overriding that single refusal loses $1/4$. In the object calculus, theoremhood means validity at all depths while the Boolean verifier supplies sound but incomplete evidence; execution under any fixed permission predicate follows a single deterministic orbit with random delays, and substituting permissions can invalidate contracts proved for the original orbit.

When each installed record guarantees a score minimum while its actual payout negates a comparison bit with probability $1/2$ and draws an independently variable residual coin otherwise, we derive a necessary and sufficient terminal-loss test by propagating payoff intervals through the signed comparison graph and evaluating the resulting loss vector under the installed checkers. One table attains the exact worst loss simultaneously at every horizon from a fixed origin using compiled uniformly accurate comparison instruments. In a four-name market at rate $3/4$, the sharp two-trial loss is $21/128$; bypassing the successor's refusal raises it to $39/128$, relaxing the feedback branch raises it to $48/128$, and removing calibration raises the checked value to $27/128$.

We also establish an axiom-free $\mathbb{F}_2$ cubical cochain proof of reflective oracle extension over arbitrary index sets, prove that uniform calibration by continuous total laws is strictly weaker than `Step`-machine realizability (at threshold $1$ and error $1/4$), derive exact finite- and all-horizon boundaries for unrestricted markets, isolate the joint role of a fair incumbent and residual floor in one-offer compulsory feedback, and prove that before observing a profile the sharp $H$-trial regret at threshold $t \ge 1/2$, error $\varepsilon$, and acceptance cap $p$ is $\mathbb{E}\min\{1, [2\varepsilon - (2t-1)]_+ K\}$ with $K \sim \mathrm{Binomial}(H,p)$. All proofs are machine-checked in Lean 4.33.0 (`--trust=0`) under standard axioms only.

---

## 1. Introduction: A Switch Reading Its Own Installation Test

Suppose an incumbent pays out a fair coin (value $1/2$), while a candidate reads the installation oracle and outputs the negation of its installation bit. If the oracle accepts with probability $q$, the incumbent and candidate have values $1/2$ and $1 - q$. To compare two programs, flip a fair coin: on heads return the candidate's bit, on tails return the complement of the incumbent's bit. The comparison returns $1$ with probability $y(q) = \tfrac{1}{2}(1 + (1-q) - \tfrac{1}{2}) = 3/4 - q/2$.

At threshold $t = 1/2$, an exact reflective oracle must return yes when $y(q) > 1/2$ and no when $y(q) < 1/2$. For $q < 1/2$ this forces $q = 1$, and for $q > 1/2$ it forces $q = 0$; hence $q = 1/2$ is the unique fixed point, installing a distinct program half the time at zero expected loss. Allowing pointwise absolute error $\varepsilon$ in the estimated comparison probability before thresholding relaxes the solution set to $|q - 1/2| \le 2\varepsilon$ intersected with $[0,1]$. At $\varepsilon = 1/8$, setting $q = 3/4$ yields loss $1/4$ upon installation and expected regret $3/16$, attaining the sharp one-attempt bound at acceptance cap $3/4$ ([Examples.lean](Reflection/Examples.lean)).

In the accompanying worked example, a controller pattern-matches on its own installed source and the proposed source under a proof-neutral tautology $\bot \to \bot$; replacing that contract by consistency of the same calculus closes the gate. All Lean 4.33.0 modules reside under `Reflection` (15 library modules, 1,112 declarations, 574 kernel theorem constants, verified under `--trust=0` with transitive axioms `propext`, `Classical.choice`, and `Quot.sound` only).

## 2. Model, Calibration, and Quantifier Orders

Let $S$ denote program names, $E$ proposals, and $B$ background query names (each possibly infinite). Each proposal $e \in E$ specifies source $u_e \in S$, destination $v_e \in S$, threshold $t_e \in [0,1]$, and tolerance $\varepsilon_e \ge 0$; parallel proposals between the same pair are permitted. An *oracle* is a vector $x \in [0,1]^{E \sqcup B}$: every query to coordinate $i$ draws a *fresh* independent Bernoulli bit of parameter $x_i$, including repeated queries to the same coordinate.

A source table $P$ assigns each $s \in S$ a finite probabilistic program that may flip coins, branch on oracle queries, or negate outputs ([Program.lean](Reflection/Program.lean)). Write $V_x(s) \in [0,1]$ for the probability that $P(s)$ outputs $1$ in environment $x$: this defines a single common cardinal utility normalized to $[0,1]$. A background $A$ observes $P$ and assigns each $b \in B$ a (possibly partial) transition-system query allowed to inspect the full oracle.

In the unrestricted comparison setting, a *controller* observes $P$ and even $x$ and selects a finite execution tree indexed by the current program name ([Trust.lean](Reflection/Trust.lean)). At each node it stops, flips a private coin, or attempts a licensed proposal $e$ with $u_e$ equal to the current name; yes moves to $v_e$ and enters the yes subtree, while no remains at $u_e$ and enters the no subtree. The *horizon* $H$ bounds the number of attempted installations along any branch. Starting at incumbent $o$ and terminating at random name $Z$, the controller's regret is $V_x(o) - \mathbb{E}[V_x(Z)]$ (positive regret is deterioration). All counterfactuals in one run share the same table $P$ and oracle $x$.

**Pointwise calibration.** For proposal $e$ with comparison rate $r_e = x_e$, define the true comparison probability and value reserve by $y_e(x) = \tfrac{1}{2}(1 + V_x(v_e) - V_x(u_e))$ and $m_e = 2 t_e - 1$. Calibration requires
$$y_e(x) > t_e + \varepsilon_e \implies r_e = 1, \qquad y_e(x) < t_e - \varepsilon_e \implies r_e = 0, \tag{1}$$
permitting mixing at equality. A *realization* of a profile $r \in [0,1]^E$ is a pair $(P, x)$ satisfying (1) at every $e \in E$ (including unused offers), with $x|_E = r$ and exact reflection on $B$ ([Network.lean](Reflection/Network.lean)). We analyze three quantifier regimes: (1) installed checkers (Section 3); (2) observed-profile boundaries across unrestricted controllers, one-offer compulsory feedback, and installed checkers with compulsory feedback (Sections 6–7); and (3) pre-observation uniform bounds (Section 8).

## 3. Certifying Installed Successors

Let $T$ be the parent's object calculus with internal proof predicate $\Box$, and let $N$ denote the child's predicate as represented in $T$. Licensing the child on contract $p$ asks for $T \vdash Np \to p$ under the internal containment hypothesis
$$T \vdash \Box p \to Np. \tag{2}$$

**Theorem 1 (License elimination; [Lob.lean](Reflection/Lob.lean): `diagonal`, `lob`, `license_iff`, `no_blanket`, `true_obstruction`).** In an abstract one-hole template calculus with K, S, modus ponens, necessitation, distribution, positive introspection, and a self-check template satisfying $T \vdash \mathrm{check}[c] \leftrightarrow \Box(c[c])$, condition (2) implies $T \vdash Np \to p \iff T \vdash p$. If (2) holds at $\bot$ and $T$ is consistent, no blanket license exists; if $T$ is sound, $\Box\bot \to \bot$ is a true unlicensable contract for $N = \Box$.

*Why an ungrounded proof gate carries no utility guarantee.* For any predicate $a : E \to \mathrm{Prop}$ (even noncomputable), assigning every name the sound calculus `Depth` and taking the constant sentence $a(e)$ on proposal $e$ makes the license hold if and only if $a(e)$ holds (`Delegation.arbitrary`). Grounding the contract semantics and execution code is therefore indispensable.

**Installed checkers and region certificates.** Fix denominator $D = d+1$. Each name $s$ carries a record with integer score $u_s \in \{0, \dots, D\}$, required score $b_s \in \mathbb{N}$, and two prioritized proposals $(v_0, I_0)$ and $(v_1, I_1)$ pairing a target with a finite region list $I_j$. The checker tests the first proposal and selects it if its certificate passes; otherwise it tests the second, stopping if both fail. A list $I$ passes for target $s$ at requirement $b$ if and only if $s \in I$ and every $v \in I$ satisfies $u_v \ge b$ and $(b_v \ge b \lor \{v_0, v_1\} \subseteq I)$.

**Theorem 2 (Proof-carrying delegation; [Delegation.lean](Reflection/Delegation.lean): `transport`, `trace_safe`, `proof_transfer`, `delegate`, `preservation`).** If the parent at $u$ passes the region certificate for target $s$, it proves and licenses in `Depth` the behavioral contract that starting at $s$, every finite stream of oracle answers processed by the installed checkers ends with score at least $b_u$. Consequently, for every oracle vector and every finite horizon $H$, expected terminal utility is at least $b_u / D$. If the origin covers itself at its own score, regret is nonpositive at every horizon.

**Orbit collapse and non-closure under permission substitution.** For any fixed permission predicate $a$, let $F_a(s)$ be the first permitted destination (or $s$ if neither passes). Induction on bit lists yields $\mathrm{run}(C, a, s, w) = F_a^{\#\mathrm{yes}(w)}(s)$ (`Delegation.collapse`): randomness controls *when*, not *where*, execution advances. Moreover, behavioral licenses are not closed under enabling all licensed edges (`Delegation.licenses_not_closed`): in a three-name market (`parent`, `child`, `sink`) with $D=2$, all three proposals have true behavioral licenses under the original verifier (where `child` halts), yet enabling every licensed edge routes `parent` to `sink` on two yes draws, losing $1/2$.

**A five-program refusal that pays for itself (`Delegation.useful_and_override`).** With $D = 4$, threshold $1/2$, tolerance $1/8$, and singleton target lists:

| Name | Score | Requirement | First proposal | Second proposal |
|---|---:|---:|---|---|
| `root` | 2 | 2 | `risky` | `good` |
| `risky` | 2 | 1 | `pit` | `pit` |
| `good` | 3 | 3 | `risky` | `high` |
| `high` | 4 | 3 | `good` | `good` |
| `pit` | 1 | 1 | `pit` | `pit` |

`root` rejects `risky` (which matches `root`'s score $2$ but installs `pit` on a yes) and selects `good`, cycling safely with `high`. The checked two-trial path gains $1/2$ (reaching utility $1$), whereas overriding only `root`'s first refusal routes to `pit` (utility $1/4$, losing $1/4$).

## 4. Axiom-Free Reflective Extension via Cubical Cochains

**Theorem 3 (Reflective extension; [Oracle.lean](Reflection/Oracle.lean): `Requests.exists_solution`; [Program.lean](Reflection/Program.lean): `reflective_extension`).** Let each query $i$ carry a threshold $t_i \in [0,1]$ and two nonnegative lower-semicontinuous halting masses $a_{1,i}(x), a_{0,i}(x)$ satisfying $a_{1,i}(x) + a_{0,i}(x) \le 1$. Prescribe arbitrary oracle probabilities on any subset of query names. There exists an oracle $x$ extending those prescribed coordinates such that on every remaining coordinate, $a_{1,i}(x) > t_i \implies x_i = 1$ and $a_{0,i}(x) > 1 - t_i \implies x_i = 0$.

*Proof sketch.* For any `Step` transition system (`Step.law`), finite-step halting masses are continuous and nondecreasing, yielding lower-semicontinuous suprema summing to at most $1$. The disjoint open forcing sets $Y_i, N_i$ define closed cube covers $C_i^0 = \{x_i = 0\} \cup N_i^c$ and $C_i^1 = \{x_i = 1\} \cup Y_i^c$. On finite $n$-subdivision grids, an $\mathbb{F}_2$ cubical coboundary construction (`Cube.lean`: `crossing`, $d^2 = 0$, inductively applying $a \mapsto d(\ell_i a)$) finds a unit cell seeing both covering labels in every direction without triangulations or simplex orientations. Simultaneous-witness compactness in the product of cubes (`Oracle.lean`: `Grid.intersection`) lifts this to arbitrary (possibly uncountable) index sets and recovers continuous cube fixed points (`Oracle.cube_fixed`).

## 5. Calibration Laws, Machines, and Signed Evidence

At the level of probability laws, calibration (1) is equivalent to exact reflection under a uniformly accurate continuous total instrument ([Calibration.lean](Reflection/Calibration.lean): `instrument_exact`, `calibrated_iff`) via $\widehat{y} = \min(y + \varepsilon, \max(y - \varepsilon, t))$. A `Step` machine, however, observes only sampled bits at each oracle query.

**Theorem 4 (Machine compilation and endpoint separation; [Instruments.lean](Reflection/Instruments.lean): `Program.compile`, `Switch.machine_iff`, `Endpoint.law_not_machine`).**
1. *Endpoint separation:* With one query, threshold $t = 1$, error $\varepsilon = 1/4$, and no background, where incumbent negates the query bit and candidate copies it ($y(q) = q$), $q = 3/4$ satisfies (1) and admits a uniformly accurate continuous total law reflecting there; yet *no* uniformly accurate total `Step` machine (even with unbounded running time) can reflect at $q = 3/4$ (since $F_n(0, s) \le 4^n F_n(3/4, s)$ forces vanishing false mass at $0$, contradicting accuracy at $0$).
2. *Compilation and balancing-coin regime:* Every finite `Program` compiles to a `Step` machine with identical halting masses (`Program.compile`). At threshold $1/2$, if the incumbent has oracle-independent value $a$ and the candidate has value $f(w)$ with $|a - f(x)| \le 2\varepsilon$, flipping a fair coin between the candidate and the complement of a fixed $f(x)$-coin produces $\widehat{y}_x(w) = \tfrac{1}{2}(f(w) + 1 - f(x))$, tying at $x$ with error $\le |a - f(x)|/2 \le \varepsilon$ everywhere.

**Signed evidence graph.** For an observed profile $r$, construct the *evidence graph* ([Network.lean](Reflection/Network.lean)) whose arcs $u \to v$ of cost $c$ encode $V(u) - V(v) \le c$:

| Profile evidence | Arc | Cost |
|---|---|---:|
| $r_e > 0$ | $u_e \to v_e$ | $2\varepsilon_e - m_e$ |
| $r_e < 1$ | $v_e \to u_e$ | $2\varepsilon_e + m_e$ |
| Any pair $u, v \in S$ | $u \to v$ | $1$ |

## 6. Profile Feasibility, Fixed-Horizon Recurrence, and Retry Boundary

Let $D_o(v)$ be the infimum cost of finite evidence walks from $o$ to $v$. Call the evidence graph *solvent* if every finite closed walk has nonnegative cost.

**Theorem 5 (Simultaneous profile extremizer; [Network.lean](Reflection/Network.lean): `feasible_iff`, `Solvent.attain`).** Fix an origin $o$, market, profile $r$, and arbitrary background $A$. A realization of $r$ exists if and only if the evidence graph is solvent. When solvent, every realization satisfies $V(o) - V(v) \le D_o(v)$ for all $v$, and a single realization ($V^*(u) = \sup_w D_o(w) - D_o(u)$ installed via constant coins and completed on $B$ by Theorem 3) attains equality simultaneously for every $v \in S$.

Define `Robust(b, H)` to mean that the profile is realizable and every controller using licensed offers at horizon $\le H$ has regret $\le b$ in every realization.

**Theorem 6 (Fixed-horizon and all-horizon boundaries; [Trust.lean](Reflection/Trust.lean): `robust_iff`, `finite_boundary`, `reflective_boundary`).**
1. *Fixed horizon $H$:* `Robust(b, H)` holds if and only if the evidence graph is solvent and there exists $U_n(u)$ with $U_H(o) \le b$ satisfying $U_n(u) \ge D_o(u)$ and $U_{n+1}(u_e) \ge r_e U_n(v_e) + (1 - r_e) U_n(u_e)$ for all $n, u$ and licensed $e$.
2. *All finite horizons:* Under internal containment (2) on each proposed contract, `Robust(b, H)` holds for every finite $H$ if and only if the evidence graph is solvent and every $v$ reachable from $o$ via positive-rate offers whose contracts the parent proves directly satisfies $D_o(v) \le b$.

Support flags alone determine the all-horizon boundary, creating a discontinuity at $r_e = 0$: for a single offer at $t=1/2$, $\varepsilon=1/8$, any $q > 0$ has all-horizon worst loss $1/4$ while $q = 0$ has loss $0$, whereas rates $1/4$ and $3/4$ share identical support graphs yet yield one-step maxima $1/16$ and $3/16$ ([Feedback.lean](Reflection/Feedback.lean): `same_graphs`, `same_data`, `jump`).

## 7. Compulsory Feedback Frontiers and Four-Name Separation

### 7.1 Fair Incumbent, Compulsory Negation, and Residual Floors

In the one-offer market ($t = 1/2$, $\varepsilon = 1/8$, fair incumbent, no background, observed rate $q$), require the candidate before observing $q$ to negate the installation bit with probability $1/2$ and otherwise flip a residual coin $c \in [a, 1]$ ($0 \le a \le 1/2$).

**Theorem 7 (Residual-floor feedback frontier; [Feedback.lean](Reflection/Feedback.lean): `residual_optimal`, `feedback_optimal`, `free_optimal`, `strict_gap`).** Writing $G_H(q) = 1 - (1 - q)^H$, over arbitrary horizon-$H$ controllers the exact worst regret at rate $q$ is
$$\mathrm{unrestricted}(q, H) = \frac{G_H(q)}{4}, \qquad \mathrm{feedback}_a(q, H) = G_H(q) \min\!\left\{\frac{1}{4},\; \max\!\left(0,\, \frac{q - a}{2}\right)\right\}.$$
At $a = 1/2$, compulsory feedback strictly reduces worst regret for every mixed $q \in (0, 1)$ and $H \ge 1$ (e.g., at $q = 3/4, H = 1$: $3/32$ vs. $3/16$; at $q = 1/2$: $0$ vs. $1/8$). At $a = 0$, mandatory negation alone recovers the unrestricted frontier for all $q \ge 1/2$. Both maxima are attained at every horizon by one table with compiled comparison instruments.

### 7.2 Installed Checkers with Compulsory Feedback

Return to the installed-checker records and `execute` of Section 3, with all thresholds $1/2$ and tolerances $1/8$. Fix a probe comparison $i_s$ at each name $s$ before observing the profile. Treat each record's normalized score $p_s = u_s / D$ as a *guaranteed minimum*: each payout program negates a fresh read of $i_s$ with probability $1/2$ and otherwise flips $c_s \in [2p_s, 1]$. At observed rates $r$, this defines intervals $l_s = (1 - r_{i_s})/2 + p_s$ and $h_s = (1 - r_{i_s})/2 + 1/2$, lower envelope $L(v) = \sup_u (l_u - D_u(v))$, origin ceiling $A(o) = \inf_v (h_v + D_o(v))$, and sharp terminal drop $K_o(v) = \min\{D_o(v), A(o) - L(v)\}$.

**Theorem 8 (Installed feedback frontier; [Bridge.lean](Reflection/Bridge.lean): `Compatible.attain`, `Family.machines`, `simultaneous`, `sharp_iff`).** Fix origin $o$ and background $A$. A realization in this family exists if and only if the evidence graph is solvent and $l_u - D_u(v) \le h_v$ for all $u, v$. When feasible, the exact worst regret of `execute` at horizon $H$ is $W_H(o)$, initialized by $W_0(s) = K_o(s)$, with $W_{n+1}(s) = K_o(s)$ if both proofs fail at $s$ and $W_{n+1}(s) = r_e W_n(v_e) + (1 - r_e) W_n(s)$ for the first passing offer $e$ at $s$. One table ($V^*(v) = \max\{L(v), A(o) - D_o(v)\}$, $c_s = 2V^*(s) - (1 - r_{i_s})$) and one oracle attain $W_H(o)$ simultaneously for all horizons without altering any proof decision, and every realization admits uniformly accurate compiled comparison instruments (`Family.machines`).

### 7.3 Four-Name Quantitative Separation

Set $D = 8$, singleton target lists, and uniform rates $r = 3/4$ ([Separation.lean](Reflection/Separation.lean)):

| Name | Score | Req. | First | Second | Probe | Attaining $c_s$ |
|---|---:|---:|---|---|---|---:|
| `root` | 1 | 1 | `child` | `child` | `root` 1 | 1 |
| `child` | 1 | 2 | `bad` | `good` | `root` 0 | 1/2 |
| `bad` | 1 | 1 | `bad` | `bad` | `child` 0 | 1/4 |
| `good` | 3 | 3 | `good` | `good` | `child` 1 | 3/4 |

Over two trials (terminal weights $1/16$ at `root`, $3/8$ at `child`, $9/16$ at the selected grandchild), the four sharp two-trial regret maxima (`constrained`, `relaxed`, `without_evidence`) are:

| Regime | Values (`root`, `child`, `bad`, `good`) | Drops (child, grandchild) | Two-trial regret |
|---|---|---|---:|
| Checked + feedback + calibrated | $(5, 3, 2, 4)/8$ | $2/8,\; 1/8$ | **21/128** |
| Checked, calibration removed | $(5, 2, 2, 4)/8$ | $3/8,\; 1/8$ | **27/128** |
| Refusal bypassed (`child` req. 1) | $(5, 3, 2, 4)/8$ | $2/8,\; 3/8$ | **39/128** |
| Feedback branch relaxed | $(7, 5, 5, 3)/8$ | $2/8,\; 4/8$ | **48/128** |

## 8. Pre-Observation Sharp Error Law

Suppose before observing a profile that every licensed proposal satisfies $\varepsilon_e \le \varepsilon$, $t_e \ge t \ge 1/2$, and $r_e \le p$. Put $d = [2\varepsilon - (2t - 1)]_+$.

**Theorem 9 (Pre-observation uniform boundary; [Sharp.lean](Reflection/Sharp.lean): `damage`, `Line.attain`, `uniform_boundary`, `stable_iff`).** Over all unrestricted markets and realizations obeying $\varepsilon_e \le \varepsilon$, $t_e \ge t \ge 1/2$, and $r_e \le p$, every height-$H$ execution tree has regret at most $b$ if and only if $F_H(0) \le b$, where $F_0(z) = \min(1, z)$ and $F_{n+1}(z) = p F_n(z + d) + (1 - p) F_n(z)$, equivalently $F_H(0) = \mathbb{E}\min\{1, d K\}$ for $K \sim \mathrm{Binomial}(H, p)$. One fixed population ($k \in \mathbb{N}$, $V(k) = 1 - \min(1, kd)$) attains $F_H(0)$ simultaneously for every horizon $H$. When $H > 0$ and $p > 0$, uniform value preservation holds if and only if $2\varepsilon \le 2t - 1$.

## 9. Prior Work, Scope, and Limitations

See [LITERATURE.md](LITERATURE.md) for detailed primary-source comparisons with Löb (1955), Saitou & Noguchi (2026), `lean-loeb` / `lean-keep`, Yudkowsky & Herreshoff (2013), Fallenstein & Soares (2014, 2015), Demski & Garrabrant (2019), Fallenstein, Taylor & Christiano (2015), Leike, Taylor & Fallenstein (2016), Ivanov (2020), Lyu & Li (2026), Nacu & Peres (2005), Garrabrant et al. (2016), Dechter, Meiri & Pearl (1991), Everitt et al. (2016), and Tětek, Sklenka & Gavenčiak (2021).

**Limitations:**
- **Fixed checker and common utility:** Installed-checker theorems assume an immutable checker rule and common normalized utility $V_x(s) \in [0, 1]$ across replacements.
- **Fresh costless trials:** Every oracle read returns a fresh independent sample with no refusal cost or world resampling; caching a single draw would cap acceptance at $q$.
- **Nonconstructive existence and profile-specific meters:** Compactness proves reflective existence without computing an equilibrium, and compiled comparison instruments supply balancing coins fixed for the target profile rather than simulating an unknown parameter from samples.
- **No guarantee of progress or termination:** Safety bounds terminal utility on finite horizons and finite bit streams without guaranteeing eventual improvement or halting.

## 10. Lean 4.33.0 Verification and Reproduction

Pinned to Lean `4.33.0` and public Mathlib `v4.33.0` (`db584cd6d46c92f209a44c0f1c829460d327499d`), built with `moreLeanArgs = ["--trust=0"]`. Running `./run.sh` builds all 15 library modules under `Reflection` (1,112 declarations, 574 kernel theorem constants, 196 written theorems/lemmas) and runs `Audit.lean`, confirming zero `sorry`, `admit`, `native_decide`, or custom axioms, with exact transitive axioms `propext`, `Classical.choice`, and `Quot.sound`.

## References

- N. Amin. *`lean-keep`: Fixed-kernel mediation and `tower_safe`*. https://github.com/namin/lean-keep
- N. Amin. *`lean-loeb`: Formalization of the Löbian obstacle (`checker_swap_collapse`)*. https://github.com/namin/lean-loeb
- R. Dechter, I. Meiri, and J. Pearl (1991). *Temporal constraint networks*. Artificial Intelligence 49(1–3): 61–95. https://ics.uci.edu/~dechter/publications/r10.pdf
- A. Demski and S. Garrabrant (2020). *Embedded agency*. arXiv:1902.09469v3. https://arxiv.org/abs/1902.09469
- T. Everitt, D. Filan, M. Daswani, and M. Hutter (2016). *Self-modification of policy and utility function in rational agents*. arXiv:1605.03142. https://arxiv.org/abs/1605.03142
- B. Fallenstein and N. Soares (2014). *Problems of self-reference in self-improving agents*. MIRI. https://intelligence.org/files/ProblemsSelfReference.pdf
- B. Fallenstein and N. Soares (2015). *Vingean reflection: Reliable reasoning for self-improving agents*. MIRI TR 2015-2. https://intelligence.org/files/VingeanReflection.pdf
- B. Fallenstein, J. Taylor, and P. F. Christiano (2015). *Reflective oracles: A foundation for classical game theory*. arXiv:1508.04145. https://arxiv.org/abs/1508.04145
- S. Garrabrant, T. Benson-Tilsen, A. Critch, N. Soares, and J. Taylor (2020). *Logical induction*. arXiv:1609.03543v5. https://arxiv.org/abs/1609.03543
- N. V. Ivanov (2020). *Cubes and cubical chains and cochains in combinatorial topology*. arXiv:2012.13104. https://arxiv.org/abs/2012.13104
- J. Leike, J. Taylor, and B. Fallenstein (2016). *A formal solution to the grain of truth problem*. arXiv:1609.05058. https://arxiv.org/abs/1609.05058
- M. H. Löb (1955). *Solution of a problem of Leon Henkin*. Journal of Symbolic Logic 20(2): 115–118. https://doi.org/10.2307/2266895
- Y. Lyu and K. Li (2026). *Formalizing Scarf, Brouwer, and Nash in Lean*. arXiv:2607.05987. https://arxiv.org/abs/2607.05987
- S. Nacu and Y. Peres (2005). *Fast simulation of new coins from old*. Annals of Applied Probability 15(1A): 93–115; arXiv:math/0309222v5. https://arxiv.org/abs/math/0309222
- S. Saitou and M. Noguchi (2026). *Mechanizing Gödel's incompleteness theorems and provability logic*. arXiv:2609.13780v2. https://arxiv.org/abs/2609.13780
- J. Tětek, M. Sklenka, and T. Gavenčiak (2021). *Performance of bounded-rational agents with the ability to self-modify*. arXiv:2011.06275v2. https://arxiv.org/abs/2011.06275
- E. Yudkowsky and M. Herreshoff (2013). *Tiling agents for self-modifying AI, and the Löbian obstacle*. MIRI. https://intelligence.org/files/TilingAgentsDraft.pdf

