# Prior Work and Comparisons

This note records verified primary public sources for *Proof-Carrying Delegation and Sharp Terminal Loss under Noisy Comparisons* and states exact scope boundaries against each line of prior literature.

## 1. Provability Logic, Löb's Theorem, and Self-Modifying Delegation

- **Löb (1955)**, *Solution of a problem of Leon Henkin*, Journal of Symbolic Logic 20(2), 115–118. [DOI:10.2307/2266895](https://doi.org/10.2307/2266895).
  Establishes the classical provability-logic rule ($\Box(\Box p \to p) \to \Box p$). Our `Reflection/Lob.lean` formalizes an abstract one-hole template calculus yielding `license_iff`, `no_blanket`, and `true_obstruction`, instantiated by the sound `Depth` model.

- **Saitou and Noguchi (2026)**, *Mechanizing Gödel's Incompleteness Theorems and Provability Logic*, arXiv:2609.13780v2 (September 2026), Proposition 2.9 and Theorem 2.21. [arXiv:2609.13780](https://arxiv.org/abs/2609.13780).
  Mechanizes abstract and arithmetized forms of Gödel's incompleteness theorems and provability logic in Lean. Our `Lob.lean` targets self-substitution templates for delegation licenses rather than arithmetic coding of syntax.

- **`lean-loeb` and `lean-keep`** ([github.com/namin/lean-loeb](https://github.com/namin/lean-loeb), `checker_swap_collapse`; [github.com/namin/lean-keep](https://github.com/namin/lean-keep), `tower_safe`).
  `lean-loeb` formalizes the successor-containment obstruction (`checker_swap_collapse`) showing that internally believing a successor at least as strong ($\Box \sigma \to C\sigma$) and trusting it in the abstract ($C\sigma \to \sigma$) yields inconsistency; `lean-keep` proves reachable-state invariance (`tower_safe`) through fixed-kernel mediation where higher gates authorize replacements of lower validators while preserving object invariants and gate soundness. In our `Delegation.lean`, the concrete checker stays fixed while local scores, requirements, proposals, and region lists vary; we specialize the invariant to a transferable score guarantee allowing exits to sufficiently demanding checkers, and then compute the sharp terminal loss above that certified guarantee under noisy comparisons (`Bridge.lean`, `Separation.lean`).

- **Yudkowsky and Herreshoff (2013)**, *Tiling Agents for Self-Modifying AI, and the Löbian Obstacle*, MIRI draft ([PDF](https://intelligence.org/files/TilingAgentsDraft.pdf)); **Fallenstein and Soares (2014)**, *Problems of Self-Reference in Self-Improving Agents*, MIRI ([PDF](https://intelligence.org/files/ProblemsSelfReference.pdf)); **Fallenstein and Soares (2015)**, *Vingean Reflection: Reliable Reasoning for Self-Improving Agents*, MIRI Technical Report 2015-2, §§3–6 ([PDF](https://intelligence.org/files/VingeanReflection.pdf)); **Demski and Garrabrant (2019)**, *Embedded Agency*, arXiv:1902.09469v3, §4 ([arXiv:1902.09469](https://arxiv.org/abs/1902.09469)).
  Formulate the Löbian obstacle, procrastination, theory-change trust, and Vingean delegation without predicting a stronger successor's action. Our certificate avoids predicting a successor's next choice even on cycles because the same trusted checker rule governs every exit; trust in arbitrary stronger proof systems, progress, and termination remain outside our theorem.

## 2. Reflective Oracles and Cubical Fixed-Point Theorems

- **Fallenstein, Taylor, and Christiano (2015)**, *Reflective Oracles: A Foundation for Classical Game Theory*, arXiv:1508.04145, Theorem 2.1, §3, and Appendix B ([arXiv:1508.04145](https://arxiv.org/abs/1508.04145)); **Leike, Taylor, and Fallenstein (2016)**, *A Formal Solution to the Grain of Truth Problem*, arXiv:1609.05058, Definition 2 ([arXiv:1609.05058](https://arxiv.org/abs/1609.05058)).
  Introduce reflective oracles with independent repeated queries, existence, extension, the liar query, utility comparisons, and two-halting-mass forcing conditions. At the law level, existence also follows classically from Fan–Glicksberg. Our formalization (`Cube.lean`, `Oracle.lean`, `Program.lean`) gives a direct axiom-free $\mathbb{F}_2$ cubical cochain crossing proof and simultaneous-witness compactness over arbitrary index sets without limit-computability claims.

- **Ivanov (2020)**, *Cubes and cubical chains and cochains in combinatorial topology*, arXiv:2012.13104, Theorems 7.6–7.7 ([arXiv:2012.13104](https://arxiv.org/abs/2012.13104)); **Lyu and Li (2026)**, *Formalizing Scarf, Brouwer, and Nash in Lean*, arXiv:2607.05987 ([arXiv:2607.05987](https://arxiv.org/abs/2607.05987)).
  Ivanov develops finite cubical crossing and pivot-parity results via cubical chains/cochains; Lyu and Li formalize Scarf-to-Brouwer on simplices in Lean. Our `Cube.lean` formalizes the $\mathbb{F}_2$ cubical cochain crossing directly without triangulations or simplex orientations, then lifts to arbitrary product cubes via compactness (`Oracle.lean`).

## 3. Calibration, Bernoulli Factories, and Logical Induction

- **Nacu and Peres (2005)**, *Fast simulation of new coins from old*, Annals of Applied Probability 15(1A), 93–115; arXiv:math/0309222v5 ([arXiv:math/0309222](https://arxiv.org/abs/math/0309222)).
  Characterizes Bernoulli factories and links simulation from coin flips to polynomial/analytic structure. Our threshold-1 endpoint obstruction (`Endpoint.law_not_machine` in `Instruments.lean`) is a finite-path support argument in this tradition ruling out even unbounded-time `Step` machines, whereas our positive machine compilation (`Switch.machine_iff`, `Bridge.Family.machines`) supplies a balancing coin fixed for the target profile rather than simulating an unknown parameter from samples alone.

- **Garrabrant, Benson-Tilsen, Critch, Soares, and Taylor (2016)**, *Logical Induction*, arXiv:1609.03543v5, Theorems 4.3.3 and 4.12.4 ([arXiv:1609.03543](https://arxiv.org/abs/1609.03543)).
  Establishes recurring calibration and asymptotic self-trust along a sequence of logical inductors. By contrast, our model takes pointwise absolute probability error $\varepsilon_e$ before thresholding as an explicit input across every oracle.

## 4. Difference-Constraint Extrema and Bounded Self-Modification Loss

- **Dechter, Meiri, and Pearl (1991)**, *Temporal constraint networks*, Artificial Intelligence 49(1–3), 61–95, Theorem 3.1 and Corollary 3.2, p. 69 ([PDF](https://ics.uci.edu/~dechter/publications/r10.pdf)).
  Establishes negative-cycle feasibility and simultaneous earliest/latest assignments for finite simple temporal networks (difference constraints). Anchoring at the incumbent identifies the latest assignment with the finite distance extremizer in Section 6. Our contribution extends this to bounded infinite populations, realizes the extremizer with background oracle completion (`Network.lean`) and fixed-tree sharpness (`Trust.lean`), and—in Theorem 5b (`Bridge.lean`)—realizes the anchored interval extremizer by compulsory-feedback payout programs that preserve every installed proof decision and admit compiled uniformly accurate comparison instruments.

- **Everitt, Filan, Daswani, and Hutter (2016)**, *Self-Modification of Policy and Utility Function in Rational Agents*, arXiv:1605.03142, Theorem 16 ([arXiv:1605.03142](https://arxiv.org/abs/1605.03142)); **Tětek, Sklenka, and Gavenčiak (2021)**, *Performance of Bounded-Rational Agents With the Ability to Self-Modify*, arXiv:2011.06275v2, Theorem 7 ([arXiv:2011.06275](https://arxiv.org/abs/2011.06275)).
  Everitt et al. analyze safety of realistic policy modification under modification independence; Tětek et al. bound deterioration under initial discounted optimization error by $\min(\varepsilon / \gamma^{t-1}, 1/(1-\gamma))$. In our model, each proposal undergoes a fresh noisy comparison against the incumbent under one normalized utility and risk is measured by terminal expected value, yielding the exact truncated-binomial law $\mathbb{E}\min\{1, [2\varepsilon - (2t-1)]_+ K\}$ (`Sharp.lean`).
