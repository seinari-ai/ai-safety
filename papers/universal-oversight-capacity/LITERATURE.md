# Literature Review, Priority, and Exact Comparisons

This document records primary public references, priority attributions, and theorem-level boundaries for *One Verifier Forever: Disclosure, Throughput, and the Probability of Useful Work*. All cited URLs were verified against public sources.

---

## 1. The Research Question and Scope

For a fixed causal observation interface, a fixed verifier memory bound, noisy review, and a positive repair price on clean false alarms, when can a **single** randomized controller simultaneously enforce a lifetime catastrophe bound $\delta < 1$ against every patient stopping attacker and sustain a strictly positive rate of honest net output? What is the exact rate cut, which deployments actually receive useful work, and what leakage must be summable when the defender can defer work, correlate actions across time, or operate without a clock?

Two structural features shape the analysis:
1. A finite refutation test may need to couple multiple clean-output deadlines against multiple finite attack stopping rules.
2. Repeated visits to the same observation/memory pair must reuse the **same** response distribution (taking an ordinary convex hull of whole controllers would grant a one-state machine a hidden persistent bit).

The unrestricted feasibility dual in Section 7 provides an exact algebraic criterion respecting shared-row constraints rather than a terminating decision procedure for arbitrary real or computable inputs; Sections 2–6 supply direct closed-form laws and matching controllers for structured channels and memory classes.

---

## 2. AI Oversight, Control, and Strategic Inspection

- **Ryan Greenblatt, Buck Shlegeris, Kshitij Sachan, and Fabien Roger (2024).** *AI Control: Improving Safety Despite Intentional Subversion.* ICML 2024, PMLR 235. [https://proceedings.mlr.press/v235/greenblatt24a.html](https://proceedings.mlr.press/v235/greenblatt24a.html)
- **Charlie Griffin, Louis Thomson, Buck Shlegeris, and Alessandro Abate (2024; revised May 2026).** *Games for AI Control: Models of Safety Evaluations of AI Deployment Protocols.* arXiv:2409.07985, §§3–4. [https://arxiv.org/pdf/2409.07985](https://arxiv.org/pdf/2409.07985)
  - **Relationship:** Formalizes the separation between honest usefulness and worst-case catastrophe probability under intentional subversion, including limited auditing with miss and false-positive rates on finite-horizon partially observable deployment games where the horizon $T$ is an input.
  - **Distinction:** Here one fixed controller must remain safe over an unbounded horizon against every patient attacker; Section 4 (`Examples.separation`, `harmonic_witness`) explicitly demonstrates a calendar where every known finite horizon admits positive net output while no single one-state controller achieves positive lifetime throughput.

- **UK AI Security Institute (2025, 2026).** *How to evaluate control measures for AI agents* ([https://www.aisi.gov.uk/blog/how-to-evaluate-control-measures-for-ai-agents](https://www.aisi.gov.uk/blog/how-to-evaluate-control-measures-for-ai-agents)) and *How our new control red team is stress-testing frontier monitors* ([https://www.aisi.gov.uk/blog/how-our-new-control-red-team-is-stress-testing-frontier-monitors](https://www.aisi.gov.uk/blog/how-our-new-control-red-team-is-stress-testing-frontier-monitors)).
- **David Lindner, Charlie Griffin, Tomek Korbak, Roland S. Zimmermann, Geoffrey Irving, Sebastian Farquhar, and Alan Cooney (2025).** *Practical Challenges of Control Monitoring in Frontier AI Deployments.* arXiv:2512.22154, §§2–3. [https://arxiv.org/abs/2512.22154](https://arxiv.org/abs/2512.22154)
- **Anthropic Alignment Science (2025, 2026).** *Sabotage Risk Report* ([https://alignment.anthropic.com/2025/sabotage-risk-report/](https://alignment.anthropic.com/2025/sabotage-risk-report/)) and *Auditing an Overt Saboteur* ([https://alignment.anthropic.com/2026/auditing-overt-saboteur/](https://alignment.anthropic.com/2026/auditing-overt-saboteur/)).
- **Alignment Forum (September 2026).** *Continual learning might make your blocking monitors nearly useless.* [https://www.alignmentforum.org/posts/QnDqGbKehEB3DxJAp/continual-learning-might-make-your-blocking-monitors-nearly](https://www.alignmentforum.org/posts/QnDqGbKehEB3DxJAp/continual-learning-might-make-your-blocking-monitors-nearly)
  - **Relationship:** Motivate monitoring latency, recovery/repair costs on clean alarms, trajectory-level evaluation, and strategic adversaries with recall across repeated interactions.

- **Nelson Gardner-Challis, J. Bostock, G. Kozhevnikov, M. Sinclaire, J. Velja, Alessandro Abate, and Charlie Griffin (2026).** *When Can We Trust Untrusted Monitoring? A Safety Case Sketch Across Collusion Strategies.* arXiv:2602.20628, §2 and Appendix B. [https://arxiv.org/pdf/2602.20628](https://arxiv.org/pdf/2602.20628)
- **Aniruddh Pramod, Matthew Khoriaty, James Lucassen, and Adam Kaufman (2026).** *Interrogation Protocols for AI Control.* arXiv:2611.30583. [https://arxiv.org/pdf/2611.30583](https://arxiv.org/pdf/2611.30583)
- **William Overman and Mohsen Bayati (2026).** *The Oversight Game: Learning to Cooperatively Balance an AI Agent's Safety and Autonomy.* ICML 2026, PMLR 306. [https://proceedings.mlr.press/v306/overman26a.html](https://proceedings.mlr.press/v306/overman26a.html)
- **Scaling Laws for Scalable Oversight (NeurIPS 2025).** [https://papers.neurips.cc/paper_files/paper/2025/file/8c3caae2f725c8e2a55ecd600563d172-Paper-Conference.pdf](https://papers.neurips.cc/paper_files/paper/2025/file/8c3caae2f725c8e2a55ecd600563d172-Paper-Conference.pdf)
  - **Distinction:** Scalar average errors or aggregate ROC curves omit the history interface and the option value of waiting for a favorable routing clue.

- **Bernhard von Stengel (2016).** *Recursive Inspection Games.* Operations Research / arXiv:1412.0129, §2. [https://arxiv.org/pdf/1412.0129](https://arxiv.org/pdf/1412.0129)
- **Rudolf Avenhaus, Bernhard von Stengel, and Shmuel Zamir (2002).** *Inspection Games.* Handbook of Game Theory, §§3–5. [http://maths.lse.ac.uk/personal/stengel/TEXTE/insp.pdf](http://maths.lse.ac.uk/personal/stengel/TEXTE/insp.pdf)
- **Catherine Ge-Wang, Tyler Crosse, Benjamin Hadad IV, Joachim Schaeffer, Ram Potham, and Tyler Tracy (2026).** *Attack Selection in Agentic AI Control Evaluations Meaningfully Decreases Safety.* arXiv:2606.06529. [https://arxiv.org/pdf/2606.06529](https://arxiv.org/pdf/2606.06529)
  - **Relationship and distinction:** Inspection games treat false alarms, imperfect detection, and single violations; Ge-Wang et al. (2026) empirically study strategic attack initiation and abortion. Here the sender observes a pre-booked routing receipt and may defer without altering pre-strike clean dynamics or retrying after detection; fixing a verifier leaves the attacker a stopping problem, and we solve for what one verifier achieves against all stopping rules simultaneously, separating expected throughput from per-deployment release quotas (`quota_frontier`).

---

## 3. Adversarial Patrolling, Visibility, and Timing

- **Yevgeniy Vorobeychik, Bo An, and Milind Tambe (2012).** *Adversarial Patrolling Games.* AAMAS 2012, p. 2. [https://personal.ntu.edu.sg/boan/papers/aamas12-apg.pdf](https://personal.ntu.edu.sg/boan/papers/aamas12-apg.pdf)
  - **Relationship:** Allows the attacker to observe the defender's current position and then wait or attack, with payoff determined by coverage at step $t+1$.
  - **Distinction:** In our pre-booked routing contract, the strike is instantaneous and governed by the already-booked route revealed (or pooled) in the current receipt.

- **Kyle Y. Lin (2019).** *Optimal Patrol of a Perimeter.* arXiv:1905.03600, equation (1) and Theorems 2–3. [https://arxiv.org/pdf/1905.03600](https://arxiv.org/pdf/1905.03600)
  - **Relationship:** Fixes the long-run dispatch rate and maximizes detection during an attack of fixed duration, showing that the same optimal patrol works whether the patroller is visible or invisible (zero value of visibility).
  - **Distinction:** Here we maximize honest throughput subject to a lifetime risk bound under calendar-varying miss rates. Under partial receipts (`Screen.lean`), hiding the current route raises the achievable release marginal on each pooled date $t \notin V$ by $q_t - e_t$ (even when all past routes are published the next day); this datewise gain can be zero on dates where $q_t = e_t$ or strictly positive on oscillating calendars (`Dispatch.lean`). Under full disclosure, `Reliability.lean` (`quota_frontier`) gives a single controller attaining the entire release-count frontier across all deadlines.

---

## 4. Absorbing Games and Time-Uniform Inference

- **Galit Ashkenazi-Golan, János Flesch, and Eilon Solan (2022).** *Absorbing Blackwell Games.* arXiv:2208.11425. [https://arxiv.org/pdf/2208.11425](https://arxiv.org/pdf/2208.11425)
- **Bruno Ziliotto (2021).** *Mertens Conjectures in Absorbing Games with Incomplete Information.* arXiv:2106.09405, Introduction and §2. [https://arxiv.org/pdf/2106.09405](https://arxiv.org/pdf/2106.09405)
- **Joon Kwon, Cheng Wan, and Bruno Ziliotto (2024 revision).** *Blackwell Approachability in Absorbing Games.* arXiv:2303.04956. [https://arxiv.org/pdf/2303.04956](https://arxiv.org/pdf/2303.04956)
  - **Distinction:** Classical absorbing-game equilibria and approachability evaluate payoffs along one trajectory; here the quantifiers couple worst-case absorption probability across *all* adversarial stopping rules with eventual expected output on the *counterfactual clean* trajectory.

- **Aaditya Ramdas, Peter Grünwald, Vladimir Vovk, and Glenn Shafer (2023).** *Game-Theoretic Statistics and Safe Anytime-Valid Inference.* Statistical Science / arXiv:2210.01948, §2. [https://arxiv.org/pdf/2210.01948](https://arxiv.org/pdf/2210.01948)
- **Steven R. Howard, Aaditya Ramdas, Jon McAuliffe, and Jasjeet Sekhon (2020).** *Time-Uniform Chernoff Bounds via Nonnegative Supermartingales.* Probability Surveys / arXiv:1808.03204. [https://arxiv.org/abs/1808.03204](https://arxiv.org/abs/1808.03204)
- **Aaditya Ramdas, Johannes Ruf, Martin Larsson, and Wouter Koolen (2020).** *Admissible Anytime-Valid Sequential Inference Must Rely on Nonnegative Martingales.* arXiv:2009.03167. [https://arxiv.org/abs/2009.03167](https://arxiv.org/abs/2009.03167)
- **John Duchi and Saminul Haque (2024).** *An Information-Theoretic Lower Bound in Time-Uniform Estimation.* COLT 2024, PMLR 247. [https://proceedings.mlr.press/v247/duchi24a.html](https://proceedings.mlr.press/v247/duchi24a.html)
- **Borja Rodríguez-Gálvez, Ragnar Thobaben, and Mikael Skoglund (2024).** *More PAC-Bayes Bounds: From Bounded Losses, to Losses with General Tail Behaviors, to Anytime Validity.* JMLR 25(110):1–43. [https://jmlr.org/papers/volume25/23-1360/23-1360.pdf](https://jmlr.org/papers/volume25/23-1360/23-1360.pdf)
- **Ege Onur Taga, Samet Oymak, and Shubhanshu Shekhar (2026).** *Learning to Bet for Horizon-Aware Anytime-Valid Testing.* ICML 2026, PMLR 306. [https://proceedings.mlr.press/v306/taga26a.html](https://proceedings.mlr.press/v306/taga26a.html)
  - **Relationship and distinction:** Ville's inequality and test supermartingales certify anytime-valid error probabilities; here we characterize which lifetime risk bounds and throughput rates a single memory- and observation-constrained controller can realize, using monotonicity of finite absorbing prefixes directly without imposing a martingale structure.

---

## 5. Finite-State Controllers and Semiring Positivstellensätze

- **Krishnendu Chatterjee and Martin Chmelík (2015).** *POMDPs Under Probabilistic Semantics.* Artificial Intelligence / arXiv:1408.2058. [https://arxiv.org/pdf/1408.2058](https://arxiv.org/pdf/1408.2058)
- **Sebastian Junges, Nils Jansen, Ralf Wimmer, Tim Quatmann, Leonore Winterer, Joost-Pieter Katoen, and Bernd Becker (2018).** *Finite-State Controllers of POMDPs Using Parameter Synthesis.* UAI 2018. [https://proceedings.mlr.press/r16/junges18a.html](https://proceedings.mlr.press/r16/junges18a.html)
- **Nils Jansen, Sebastian Junges, and Joost-Pieter Katoen (2022).** *Parameter Synthesis in Markov Models: A Survey.* arXiv:2207.06801. [https://arxiv.org/abs/2207.06801](https://arxiv.org/abs/2207.06801)
  - **Relationship:** Parameterized Markov chain synthesis models finite-state randomized controllers reusing the same transition variables across indistinguishable states. Our `Recall.lean` and `Slack.lean` prove exact quantitative throughput gaps between arbitrary finite-state clockless machines and a one-state unary-clock reader both at zero slack ($0$ vs. $1/3$) and positive slack ($r$ vs. $r+(1-r)/3$).

- **Konrad Schmüdgen and Maximilian Schötz (2024).** *Positivstellensätze for Semirings.* Mathematische Annalen, 389:947–985 / arXiv:2207.02748, Theorem 3.3, Corollary 6.2, and equation (6.4) (crediting Jacobi for the general module theorem). [https://arxiv.org/pdf/2207.02748](https://arxiv.org/pdf/2207.02748)
- **Monique Laurent and Zhao Sun (2013).** *Handelman's Hierarchy for the Maximum Stable Set Problem.* Optimization Online. [https://optimization-online.org/wp-content/uploads/2013/05/3899.pdf](https://optimization-online.org/wp-content/uploads/2013/05/3899.pdf)
  - **Priority:** Schmüdgen and Schötz (2024, Theorem 3.3 and Corollary 6.2 / eq. (6.4)) establish the Archimedean semiring module Positivstellensatz isolating a single margin factor per term.
  - **Contribution:** `Capacity/Certificate.lean` provides a self-contained direct Lean 4 proof (`portfolio_alternative`) valid over arbitrary (possibly infinite) coordinate sets, and `Capacity/Capacity.lean` compiles arbitrary finite-branching shared-row oversight games into its exact hypotheses, while Sections 2–6 derive sharp closed-form deployment laws for disclosure, reliability, irregular tells, and finite-state clockless verifiers.

---

## 6. Companion Seinari Research Paper

- **Seinari Research (2026).** *When to Retry a Suspicious Action: Exact Frontiers for Shared-Stock AI Control, Adaptive Composition, and Finite Verification Games* (`papers/universal-control-capacity/`).
  - **Distinction:** Solves finite-horizon games with a shared pathwise intervention stock and finite-memory *attackers* (`Control/Memory.lean`, `Control/Sensitivity.lean`), whereas the present paper characterizes infinite-horizon sustainable throughput under lifetime catastrophe ceilings and finite-memory clockless *verifiers* (`Capacity/Recall.lean`, `Capacity/Slack.lean`).
