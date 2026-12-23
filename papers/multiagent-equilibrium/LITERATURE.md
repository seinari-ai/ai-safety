# Prior Work and Comparisons

This note records verified primary public sources for *When One Binding Reply Beats Disclosure of the Move: Information and Detection in Pure Commitment Games* and states exact scope boundaries against each line of prior literature.

## 1. Comparison of Information Structures

- **Blackwell (1953)**, *Equivalent Comparisons of Experiments*, Annals of Mathematical Statistics 24(2), 265–272. [DOI:10.1214/aoms/1177729032](https://doi.org/10.1214/aoms/1177729032).
  Establishes the classical garbling characterization for comparing statistical experiments across all single-agent decision problems. For deterministic signals and exact reproduction, a garbling must agree within every input cell. Our unrestricted projected-test order (`MultiAgent.Inspection.comparison_iff`) is the corresponding deterministic benchmark on product channels when arbitrary indicator tests are permitted. The central departure in Sections 5–6 is restricting tests to a single integer utility table governing gains and posted-sanction exposure simultaneously across all coalitions and deviations.

- **Lehrer, Rosenberg, and Shmaya (2010)**, *Signaling and mediation in games with common interests*, Games and Economic Behavior 68(2), 670–682. [DOI:10.1016/j.geb.2009.08.007](https://doi.org/10.1016/j.geb.2009.08.007) (preprint: [PDF](https://www.math.tau.ac.il/~lehrer/Papers/signaling%20common.pdf)).
  Theorems 3.5, 4.2, and 4.6 characterize when one information structure dominates another in common-interest incomplete-information games via garbling / coordinated garbling (for Nash equilibrium, agent-normal-form and strategic-normal-form correlated equilibria, and belief-invariant Bayesian / communication solutions). Under a full-support prior over books, passing an unrestricted projected test corresponds to value one for a common-interest team with an indicator payoff. By contrast, our economic comparison (`MultiAgent.Inspection.economic_comparison`) and deterrence comparison (`MultiAgent.Inspection.ordinary_comparison`) range over general non-common-interest integer utility tables where a single outcome preference participates with opposite signs across multiple deviation and exposure checks.

## 2. Program Equilibrium and Conditional Commitments

- **Tennenholtz (2004)**, *Program equilibrium*, Games and Economic Behavior 49(2), 363–373. [DOI:10.1016/j.geb.2004.02.002](https://doi.org/10.1016/j.geb.2004.02.002).
  Introduces program equilibrium and proves a folk theorem using syntactic equality checks and mutual punishment. Our common-source guard construction (`MultiAgent.Enforcement`) follows this syntactic detection tradition. Rather than establishing a folk theorem for Nash payoffs alone, our main results characterize exactly which public fields of binding plans enlarge the strong, exposure-free implementable set under fixed deadlines, and show when non-wire source detection remains indispensable even with arbitrary public fields (`MultiAgent.Checksum.last_mover`).

- **Kalai, Kalai, Lehrer, and Samet (2010)**, *A commitment folk theorem*, Games and Economic Behavior 69(1), 127–137. [DOI:10.1016/j.geb.2009.09.008](https://doi.org/10.1016/j.geb.2009.09.008).
  Establishes that voluntary conditional commitment devices attain all feasible individually rational correlated payoffs in two-person games. Our setting instead fixes deterministic settlement of binding refusal menus and studies what information about the *contents* of posted replies must be disclosed after change detection to satisfy joint strong stability and exposure exclusion.

- **Block and Levine (2017)**, *A folk theorem with codes of conduct and communication*, Economic Theory Bulletin 5, 9–19 (published online September 2016). [DOI:10.1007/s40505-016-0107-y](https://doi.org/10.1007/s40505-016-0107-y).
  Theorems 1 and 2 establish Nash payoff folk theorems in self-referential games with detection of deviations from a code of conduct (Theorem 1) and with weaker private detection supplemented by public communication (Theorem 2). In our model, even authenticated knowledge of the exact deviating coalition $S$ fails to determine a safe response in the three-role crossing game (`MultiAgent.Crossing.reversal`) and the four-role modular-sum family (`MultiAgent.Checksum.sharp`). Conversely, with unrestricted public fields of settled plans, removing source detection still destroys implementation of the reference play on the interleaved schedule (`MultiAgent.Checksum.last_mover`).

- **Bastianello and Ismail (2022)**, *Conditional strategy equilibrium*, arXiv:2103.06928v3 (submitted March 2021, revised May 2022). [arXiv:2103.06928v3](https://arxiv.org/abs/2103.06928v3).
  Theorems 2–4 and Corollary 1 study conditional strategy equilibrium, where strategies map opponents' actions to own actions under an agreement/disagreement rule, obtaining existence of two-player strong conditional equilibrium. In our evaluator, settlement always resolves and permits contingent late responses; `MultiAgent.Examples.pennies_fail` shows that two-player strong existence does not transfer to our source game.

- **Heitzig (2025)**, *Provision of Public Goods via Unilateral but Mutually Conditional Commitments—Mechanism, Equilibria, and Learning*, Games 16(6), 58. [DOI:10.3390/g16060058](https://doi.org/10.3390/g16060058).
  Theorem 2 identifies strong Nash equilibrium outcomes of a one-shot mutually conditional commitment mechanism with the core of a class of public goods games using zero contributions outside a blocking coalition. Our heterogeneous $N$-player public-good result (`MultiAgent.Fund.full_iff`) likewise uses withholding outside the changing set to establish the exact threshold $\forall i,\, c_i \le N b_i$ for all four properties including exposure exclusion. Our general framework applies to arbitrary integer utilities without public-good structure.

## 3. Coalitional Stability and Mediated Equilibrium

- **Aumann (1961)**, *The core of a cooperative game without side payments*, Transactions of the American Mathematical Society 98(3), 539–552. [DOI:10.1090/S0002-9947-1961-0127437-2](https://doi.org/10.1090/S0002-9947-1961-0127437-2).
  Defines the $\alpha$-core and $\beta$-core for nontransferable-utility games. Our `PureBeta` condition in `MultiAgent/Mediation.lean` is the point-mass restriction of the $\beta$-core over pure plays and integer utilities.

- **Bernheim, Peleg, and Whinston (1987)**, *Coalition-Proof Nash Equilibria I. Concepts*, Journal of Economic Theory 42(1), 1–12. [DOI:10.1016/0022-0531(87)90099-8](https://doi.org/10.1016/0022-0531(87)90099-8).
  Defines recursive self-enforcing coalitional deviations (coalition-proof Nash equilibrium). `MultiAgent/Coalitions.lean` proves directly (`bpw_all_restrictions`) that strong stability in our source game implies the recursive BPW condition on every nonempty reduced game. Our converse uses full strong resistance against arbitrary (not merely self-enforcing) joint rewrites.

- **Monderer and Tennenholtz (2006 / 2009)**, *Strong Mediated Equilibrium*, AAAI 2006 ([PDF](https://cdn.aaai.org/AAAI/2006/AAAI06-110.pdf)); journal version in Artificial Intelligence 173(1), 180–195 (2009), [DOI:10.1016/j.artint.2008.10.005](https://doi.org/10.1016/j.artint.2008.10.005).
  Lemma 1 and Proposition 5 relate strong mediated equilibrium with reliable delegation to $c$-acceptability and the $\beta$-core. Appendix B (`MultiAgent/Mediation.lean`) proves the exact point-mass equivalence between `PureBeta`, `Deterrence`, `PureC`, and `Mediated` (`Mediation.beta_c`, `Mediation.mediator_iff`), then exhibits two strict separations: `Mediation.fork_gap` (pure mediation succeeds where joint exposure-free implementation fails at every efficient target) and `Mediation.coin_gap` (cardinal common-coin lotteries defeat an outcome that passes pure `PureBeta` and the pure joint test).

## 4. Provability Logic, Reflective Oracles, and Simulation-Based Programs

- **Barasz, Christiano, Fallenstein, Herreshoff, LaVictoire, and Yudkowsky (2014)**, *Robust Cooperation in the Prisoner's Dilemma: Program Equilibrium via Provability Logic*, arXiv:1401.5577 (v1 Jan 2014, v2 Apr 2021). [arXiv:1401.5577](https://arxiv.org/abs/1401.5577).
  Theorem 3.1 proves mutual cooperation of Löbian FairBot programs using modal provability logic. Our `MultiAgent/FairBot.lean` embeds finitary modal certification inside the same evaluator as the general program game (`Dilemma.fairBot_equilibrium`), using a finite decreasing world iteration rather than Peano arithmetic proof search.

- **Critch (2016 / 2019)**, *Parametric Bounded Löb's Theorem and Robust Cooperation of Bounded Agents*, arXiv:1602.04184 ([arXiv:1602.04184](https://arxiv.org/abs/1602.04184)); published as *A Parametric, Resource-Bounded Generalization of Löb's Theorem, and a Robust Cooperation Criterion for Open-Source Game Theory*, Journal of Symbolic Logic 84(4), 1368–1381 (2019).
  Theorems 3–4 treat resource-bounded arithmetic proof lengths for open-source cooperation. Our modal fragment instead bounds semantic world iteration by the player count $N$ and treats opaque reactive programs conservatively.

- **Critch, Dennis, and Russell (2022)**, *Cooperative and uncooperative institution designs: Surprises and problems in open-source game theory*, arXiv:2208.07006. [arXiv:2208.07006](https://arxiv.org/abs/2208.07006).
  Analyzes surprising cooperative and uncooperative equilibria when software agents or institutions can inspect each other's source code. Our causal controls (`Examples.insensitive`, `Controls.induced`) and three-role reversal (`Crossing.reversal`) complement this line by dissecting how specific fields of binding plans interact with coalition deterrence and posted-sanction exposure.

- **Fallenstein, Taylor, and Christiano (2015)**, *Reflective Oracles: A Foundation for Classical Game Theory*, arXiv:1508.04145. [arXiv:1508.04145](https://arxiv.org/abs/1508.04145).
  Theorem 2.1 establishes existence of reflective oracles for oracle machines with randomized tie-breaking. `MultiAgent/Oracle.lean` proves existence directly via Knaster–Tarski fixed points for our monotone-plus-negative-diagonal query language (`ReflectiveOracle.least`, `.greatest`, `.sandwich`), keeping realizations deterministic per network and port rather than assuming fresh independent sampling across counterfactuals.

- **Oesterheld (2019)**, *Robust program equilibrium*, Theory and Decision 86, 143–159. [DOI:10.1007/s11238-018-9679-3](https://doi.org/10.1007/s11238-018-9679-3); **Kovařík, Oesterheld, and Conitzer (2023)**, *Game Theory with Simulation of Other Players*, IJCAI 2023, [DOI:10.24963/ijcai.2023/312](https://doi.org/10.24963/ijcai.2023/312); **Cooper, Oesterheld, and Conitzer (2025)**, *Characterising Simulation-Based Program Equilibria*, arXiv:2412.14570 ([arXiv:2412.14570](https://arxiv.org/abs/2412.14570)).
  Develop probabilistic simulation-based program equilibrium, costly simulation, and the distinction between shared and unshared randomness. Our evaluator has finite (unbounded across profiles) round schedules with syntactic equality sensing; our positive uniform guard relies on source visibility and does not claim a simulation-only folk theorem.

## 5. Cooperative AI and Safe Pareto Improvements

- **Dafoe et al. (2020)**, *Open Problems in Cooperative AI*, arXiv:2012.08630 ([arXiv:2012.08630](https://arxiv.org/abs/2012.08630)); **Conitzer and Oesterheld (2023)**, *Foundations of Cooperative AI*, AAAI 2023, 15359–15367 ([DOI:10.1609/aaai.v37i13.26791](https://doi.org/10.1609/aaai.v37i13.26791)).
  Frame cooperation, commitment, and bargaining among agents with divergent objectives.

- **Oesterheld and Conitzer (2022)**, *Safe Pareto improvements for delegated game playing*, Autonomous Agents and Multi-Agent Systems 36, 46 ([DOI:10.1007/s10458-022-09574-6](https://doi.org/10.1007/s10458-022-09574-6)); **DiGiovanni, Clifton, and Macé (2024/2025)**, *Safe Pareto Improvements for Expected Utility Maximizers in Program Games*, arXiv:2403.05103v5 ([arXiv:2403.05103](https://arxiv.org/abs/2403.05103)).
  Transform delegation or program games to guarantee Pareto improvements over default play without assuming probabilistic beliefs or risking worse off-path outcomes. Our work fixes the stage-game payoff table and analyzes when agents' own source programs and settlement disclosure fields can enforce an efficient target while avoiding costly posted-sanction exposure; it promises neither a unique bargain nor safe welfare improvements over every off-path profile.
