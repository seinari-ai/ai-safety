# Bayesian Simple Security Games: Prior Art and Priority Verification

Literature verification completed December 22, 2026. Primary sources were inspected directly at the URLs and repository revisions listed below.

## 1. Origin of the Open Problem

- **Vincent Conitzer** (2026), *Open problem: Computing Bayes–Nash equilibrium in simple security games*, `arXiv:2610.08796` (v1 submitted June 1, 2026; v2 revised November 21, 2026; originally posed during the Fall 2015 Simons Institute program *Economics and Computation*).
  - URLs: [Abstract](https://arxiv.org/abs/2610.08796), [PDF](https://arxiv.org/pdf/2610.08796).
  - Defines an explicitly enumerated Bayesian simple security game: a set of targets $T$ ($m = |T| \ge 1$), integer defender resources $r \le |T|$, a set of attacker types $\Theta$ with an explicit prior distribution, defender utilities $u^0_1(t) \le u^1_1(t)$ (type-independent), and attacker utilities $u^0_2(\theta, t) \ge u^1_2(\theta, t)$ (type-dependent). The defender chooses a subset of $r$ targets and the attacker, after observing $\theta$, chooses a single target simultaneously.
  - Highlights the complexity inversion relative to two-player normal-form games: while Stackelberg mixed strategies are polynomial-time in normal form and Nash equilibrium is PPAD-complete, in Bayesian simple security games computing an optimal Stackelberg mixed strategy is NP-hard (joint work with Li, Korzhyk, and Parr), whereas a complicated equilibrium-following procedure appeared fast in practice without a proven polynomial-time bound. Version v2 also notes that in generic instances equilibria appear to satisfy interchangeability.

- **Google DeepMind `formal-conjectures`** (2026), `FormalConjectures/Arxiv/2610.08796/BayesianSecurityGames.lean`, pinned commit `3d02c2c4c126f5d28a9d70ca5cda6fddc3779894` (Apache-2.0).
  - URL: [BayesianSecurityGames.lean](https://github.com/google-deepmind/formal-conjectures/blob/3d02c2c4c126f5d28a9d70ca5cda6fddc3779894/FormalConjectures/Arxiv/2610.08796/BayesianSecurityGames.lean).
  - Formalizes Conitzer's question in Lean 4.35.0 over rational payoffs and priors (`GameInput`), representing defender mixed strategies by marginal coverage vectors $x \in [0,1]^m$ with $\sum_j x_j = r$ and attacker strategies by per-type target distributions (`EquilibriumOutput`), including explicit best-response constraints on zero-prior types. Uses `ComplexityTheory.IsPolyTime` (`TM2ComputableInPolyTime` on canonical `BitstringEncoding`, where rationals are encoded by reduced numerator and positive denominator).
  - Our formalization in `BSG/Solution.lean` proves this exact theorem statement (`Arxiv.«2610.08796».exists_isPolyTime_bayesNash`) verbatim without importing the conjecture file.

## 2. Priority: Kintali's November 2026 Pen-and-Paper Solutions

Mathematical priority for proving polynomial-time exact rational Bayes–Nash equilibrium computation belongs to **Shiva Kintali**, who released three pen-and-paper manuscripts in November 2026:

1. **Shiva Kintali** (November 20, 2026), *Exact Equilibria in Bayesian Simple Security Games in Deterministic $\tilde{O}(L^{7/2})$ Bit Time*.
   - URL: [SecurityGames7by2.pdf](https://shivakintali.github.io/papers/SecurityGames7by2.pdf).
   - Proves exact Bayes–Nash equilibrium computation in deterministic $\tilde{O}(L^{7/2})$ indexed bit operations for explicitly listed rational inputs of bit length $L$, outputting a rational target distribution per attacker type and a rational lottery over at most $m$ pure defenses.
2. **Shiva Kintali** (November 23, 2026), *A polynomial time algorithm for computing exact equilibria in Bayesian simple security games*.
   - URL: [SecurityGames.pdf](https://shivakintali.github.io/papers/SecurityGames.pdf).
   - Gives a deterministic $\tilde{O}(L^4)$ bit-operation algorithm and a Las Vegas $\tilde{O}(L^{10/3})$ algorithm (or $\tilde{O}(L^3)$ when the numbers of types and targets are within constant factors).
3. **Shiva Kintali** (November 24, 2026), *A Polynomial-Time Algorithm for Exact Equilibria in Bayesian Simple Security Games*.
   - URL: [SecurityGames-short.pdf](https://shivakintali.github.io/papers/SecurityGames-short.pdf).
   - Gives a streamlined deterministic $L^{O(1)}$ bit-operation proof using a finite allocation market, parametric quota sweeps, small quote menus with blocking-bid refinement against a full-market reference allocation, and determinant-based linear-system exact recovery.

### Exact Comparison: Our Lean 4 Proof vs. Kintali (November 2026)

| Dimension | Kintali (Nov 20/23/24, 2026) | This work (`BSG`, Lean 4.35.0) |
|---|---|---|
| **Priority & verification** | First pen-and-paper proofs (Nov 20–24, 2026); informal manuscripts. | First complete machine-checked Lean 4 proof (`--trust=0`, `leanchecker`), compiled down to Mathlib `TM2ComputableInPolyTime`. |
| **Complexity bound** | Explicit tight exponents: $\tilde{O}(L^{7/2})$ / $\tilde{O}(L^4)$ deterministic, $\tilde{O}(L^{10/3})$ Las Vegas, and simplified $L^{O(1)}$. | Proves polynomial bit time (`IsPolyTime`) uniformly on `BitstringEncoding`; does not optimize the polynomial degree. |
| **Defender output** | Explicit rational lottery over at most $m$ pure $r$-target defenses (via interval-splitting / fractional-part cut points). | Rational coverage marginals $x \in [0,1]^m$ with $\sum_j x_j = r$, matching `formal-conjectures` verbatim. |
| **Degeneracies & edge cases** | Separates $r \in \{0,m\}$, $m_+ \le r$, zero-gain targets, and zero-prior types in pre/post-processing. | Uniformly regularizes coverage ($y_j = x_j + u_j/A$) and attacker slopes ($b_{ij} + 1/A$), eliminating boundary and flat-payoff case splits inside the solver; zero-prior types normalized at the end (`ProfileExact.lean`). |
| **Budget search** | Parametric quota sweep in the auxiliary allocation market. | Monotonicity-free binary search (`Bisect.lean`) on a uniform threshold grid $k/(AD)-1 \in [-1, A]$, coupled with a one-sided nested-cut comparison (`Transport.lean`, `Response.lean`) whose $u_j/A$ terms cancel identically upon summation (`Near.lean`). |
| **Exact rational recovery** | Determinant / Cramér-style feasibility bound via linear programming / linear system testing. | Self-contained division-free Faddeev–LeVerrier recurrence for $j!\,[X^j]\operatorname{adj}(I + X C C^\top)$ (`RecoverMatrix.lean`, `RecoverBounds.lean`) over $n+1$ pigeonhole slack intervals (`Recover.lean`), handling rank-deficient tight systems directly with no LP solver dependency. |

## 3. Related Open Problem: `EconCSLib` Exact-Real RAM Formulation

- **EconCSLib contributors** (2026), `EconCSLib/OpenProblem/New/BayesianSecurityGames/Problem.lean`, commit `343df1d29c8339bb51f633c035992c53131f04cf` (Apache-2.0).
  - URL: [Problem.lean](https://github.com/gametheoryinlean/EconCSLib/blob/343df1d29c8339bb51f633c035992c53131f04cf/EconCSLib/OpenProblem/New/BayesianSecurityGames/Problem.lean).
  - Formulates `BayesianSecurityGameExactRealRAMQuestion`: inputs are arbitrary real numbers (`RealSecurityGame.realInput : List ℝ`), the machine model is a fixed `ExactRealController` word/real RAM using field arithmetic and comparisons, the step-cost bound is polynomial in `scalarCount` $= 3 + k + 2m + 2km$ (independent of rational bit lengths), and the output is an explicit sparse lottery over pure $r$-target subsets (`SparseEquilibriumProfile`).
  - **Status relative to our proof: open.** Both our price-mesh precision $N$ (exponential in bit length $L$) and our denominator-clearing integer separation (`Recover.lean`, `RecoverBounds.lean`) inherently depend on rational bit complexity and do not yield a strongly polynomial or exact-real-RAM algorithm.

## 4. Background Security-Game, Equilibrium, and Formalization Literature

- **Kiekintveld, Jain, Tsai, Pita, Ordóñez, and Tambe** (2009), *Computing optimal randomized resource allocations for massive security games*, AAMAS 2009, pp. 689–696. Introduced the modern Stackelberg security game formulation and compact marginal coverage representations.
- **Paruchuri, Pearce, Marecki, Tambe, Ordóñez, and Kraus** (2008), *Playing games for security: An efficient exact algorithm for solving Bayesian Stackelberg games*, AAMAS 2008, pp. 895–902. [PDF](http://www.ifaamas.org/Proceedings/aamas08/proceedings/pdf/paper/AAMAS08_0057.pdf). Studied Bayesian Stackelberg security games (DOBSS MILP formulation).
- **Conitzer and Sandholm** (2006), *Computing the optimal strategy to commit to*, ACM EC 2006, pp. 82–90; and **von Stengel and Zamir** (2010), *Leadership games with convex strategy sets*, *Games and Economic Behavior*, 69(2), 446–457. Established polynomial-time solvability of Stackelberg mixed strategies in two-player normal-form games.
- **Korzhyk, Conitzer, and Parr** (2010), *Complexity of computing optimal Stackelberg strategies in security resource allocation games*, AAAI 2010, pp. 805–810; and **Letchford and Conitzer** (2013), *Solving security games on graphs via marginal probabilities*, AAAI 2013, pp. 591–597. [PDF](https://cdn.aaai.org/ojs/8688/8688-13-12216-1-2-20201228.pdf). Established via the Birkhoff–von Neumann theorem that when each defender resource covers a single target, any marginal coverage vector $x \in [0,1]^m$ with $\sum_j x_j = r$ is implementable as a sparse distribution over pure $r$-target allocations in polynomial time.
- **Korzhyk, Conitzer, and Parr** (2011), *Security games with multiple attacker resources*, IJCAI 2011, pp. 273–279. Proved polynomial-time Nash equilibrium computation for a non-Bayesian security game variant where the attacker has multiple resources (bounding phases by $6|T|$).
- **Xu** (2016), *The mysteries of security games: Equilibrium computation becomes combinatorial algorithm design*, ACM EC 2016, pp. 497–514. Unified complexity results across security-game schedule structures.
- **Daskalakis, Goldberg, and Papadimitriou** (2009), *The complexity of computing a Nash equilibrium*, *SIAM J. Comput.*, 39(1), 195–259; **Chen, Deng, and Teng** (2009), *Settling the complexity of computing two-player Nash equilibria*, *J. ACM*, 56(3), Article 14; and **Etessami and Yannakakis** (2010), *On the complexity of Nash equilibria and other fixed points*, *SIAM J. Comput.*, 39(6), 2531–2597. Established PPAD-completeness of two-player normal-form Nash equilibria and FIXP-completeness of exact multi-player equilibria.
- **Anthropic `formal-math`** (2026), `eth/proof/machines/ToTuring`, commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b` (Apache-2.0). [Repository](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/eth/proof/machines/ToTuring). Provides the `Groundwork.PolyT` polynomial-time fragment calculus and compiler to Mathlib's multi-stack Turing machines (`TM2`), which we adapt to Lean 4.35.0 via `ToTuring.patch` and connect to `ComplexityTheory.IsPolyTime` (`BitstringEncoding`) in `BSG/BitIO.lean`, `BSG/BitCodec.lean`, and `BSG/BitMachine.lean`.
