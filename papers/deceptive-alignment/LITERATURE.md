# Prior Work and Verified Literature Comparison

All primary references below were verified directly against their public sources (arXiv, PMLR, NeurIPS proceedings, and course notes) on 22 December 2026. This document records exact bibliographic details, primary URLs, verified theorem or section locations, and technical comparisons with our formalization (`Scheming`).

## 1. Deceptive Alignment, Scheming, and AI Control

- **E. Hubinger, C. van Merwijk, V. Mikulik, J. Skalse, and S. Garrabrant (2019).** *Risks from Learned Optimization in Advanced Machine Learning Systems.* arXiv:1906.01820 (v3, Dec 2021). [https://arxiv.org/abs/1906.01820](https://arxiv.org/abs/1906.01820)
  - *Relevant content:* §§4.2–4.5 formalize the conceptual dynamics of mesa-optimization, deceptive alignment, instrumental conformity during training, and distributional shift between training and deployment.
  - *Comparison:* Our framework formalizes an idealized finite behavioural counterpart in which an inner continuation payoff generates a best-response mask layer (`Scheming.inner_phase`, `Scheming.response_iff`) and training/deployment histograms induce exact violation counts (`Scheming.shift`, `Scheming.hidden_shift`). Unlike Hubinger et al.'s qualitative analysis of learned optimizers, we stipulate the prior, opportunity set, and recognition capacity as inputs and derive exact finite sample--query frontiers.

- **J. Carlsmith (2023).** *Scheming AIs: Will AIs fake alignment during training in order to get power?* arXiv:2311.08379 (v3, Nov 2023). [https://arxiv.org/abs/2311.08379](https://arxiv.org/abs/2311.08379)
  - *Relevant content:* §§2.3 and 4.2–4.3 distinguish goal-guarding incentives, simplicity/inductive-bias priors, and counting/multiplicity arguments for why deceptive models might or might not be selected.
  - *Comparison:* In our model, the continuation-value inequality $g < pV$ encodes the instrumental conformity threshold, the prior code-length gap $a - d_i$ controls the simplicity advantage, and the binomial layer multiplicity $\binom{M}{r_i}$ (or surviving subset counts $Z_i$) governs posterior mass (`Scheming.multiplicity`, `Scheming.frontier`). We show quantitatively that even when every aligned hypothesis outranks every surviving deceptive hypothesis, multiplicity can leave majority posterior mass on deception (e.g., $14/15$ in the batch example and $23/35$ at the $n=19$ boundary).

- **R. Greenblatt, B. Shlegeris, K. Sachan, and F. Roger (2024).** *AI Control: Improving Safety Despite Intentional Subversion.* arXiv:2312.06942 (v5, Jul 2024). [https://arxiv.org/abs/2312.06942](https://arxiv.org/abs/2312.06942)
  - *Relevant content:* Introduces the AI Control paradigm for evaluating safety protocols (auditing, deferring, monitoring) against red-team policies capable of intentional subversion under limited audit budgets.
  - *Comparison:* Greenblatt et al. evaluate empirical control protocols on coding benchmarks using trusted/untrusted model hierarchies and randomized auditing budgets. Our work analyzes an exact deterministic black-box setting where training data and audit queries are co-designed, proving that the order of training optimization versus auditing—and the routing granularity of verifiable diagnostics—fundamentally changes minimum sample costs and retry overhead.

- **E. Hubinger et al. (2024).** *Sleeper Agents: Training Deceptive LLMs that Persist Through Safety Training.* arXiv:2401.05566 (v3, Jan 2024). [https://arxiv.org/abs/2401.05566](https://arxiv.org/abs/2401.05566)
- **A. Meinke, B. Schoen, J. Scheurer, M. Balesni, R. Shah, and M. Hobbhahn (2024).** *Frontier Models are Capable of In-context Scheming.* arXiv:2412.04984 (v2, Jan 2025). [https://arxiv.org/abs/2412.04984](https://arxiv.org/abs/2412.04984)
- **R. Greenblatt, C. Denison, B. Wright, F. Roger, M. MacDiarmid, S. Marks, J. Treutlein, T. Belonax, J. Chen, and D. Duvenaud (2024).** *Alignment faking in large language models.* arXiv:2412.14093 (v2, Dec 2024). [https://arxiv.org/abs/2412.14093](https://arxiv.org/abs/2412.14093)
- **M. Phuong, R. S. Zimmermann, Z. Wang, D. Lindner, V. Krakovna, S. Cogan, A. Dafoe, L. Ho, and R. Shah (2025).** *Evaluating Frontier Models for Stealth and Situational Awareness.* arXiv:2505.01420 (v4, Jul 2025). [https://arxiv.org/abs/2505.01420](https://arxiv.org/abs/2505.01420)
  - *Comparison:* These empirical studies motivate conditionally defective policies and evaluation-aware behaviour. None supplies our numerical parameters; our results are exact structural characterizations of a stipulated finite behavioural model rather than empirical measurements of language models.

## 2. Hidden Behaviour, Backdoors, and Evaluation Side Channels

- **S. Goldwasser, M. P. Kim, V. Vaikuntanathan, and O. Zamir (2022).** *Planting Undetectable Backdoors in Machine Learning Models.* arXiv:2204.06974 (v2, Nov 2024). [https://arxiv.org/abs/2204.06974](https://arxiv.org/abs/2204.06974)
  - *Verified statements:* Informal Theorems 2.1 and 2.2 establish black-box undetectable backdoors from one-way functions (digital signatures) and white-box undetectable backdoors from worst-case lattice assumptions.
  - *Comparison:* Their barriers are computational, relying on cryptographic hardness against polynomial-time detectors. Our auditor is computationally unbounded and faces an exact information-theoretic and query-depth constraint over a specified binary channel.

- **I. Santos-Grueiro (2026).** *When Evaluation Becomes a Side Channel: Regime Leakage and Structural Mitigations for Alignment Assessment.* arXiv:2602.08449 (v3, Feb 2026). [https://arxiv.org/abs/2602.08449](https://arxiv.org/abs/2602.08449)
  - *Verified statement:* Theorem 3.1 (Information--Risk Bound) bounds the policy risk gap for a loss bounded by $B$ in terms of mutual information / regime leakage $I(A; R)$ between assessment and deployment regimes.
  - *Comparison:* Santos-Grueiro studies leakage from the evaluation environment to an adaptive agent. In our setting, each policy in the class is fixed across queries, verifiable type diagnostics are explicitly permitted (and coarsened via $\pi : I \to B$), and we derive exact finite sample--query characterizations and routing penalties rather than mutual-information upper bounds.

- **V. Srivastava (2026).** *Fundamental Limits of Black-Box Safety Evaluation: Information-Theoretic and Computational Barriers from Latent Context Conditioning.* arXiv:2602.16984 (Feb 2026). [https://arxiv.org/abs/2602.16984](https://arxiv.org/abs/2602.16984)
  - *Verified statements:* Theorem 4.1 gives a passive evaluator lower bound of $(\delta L/4)(1-\varepsilon)^m$ under rare trigger probability $\varepsilon$; Theorem 5.1 proves adaptive evaluator hardness under worst-case expected error; Theorem 6.1 proves i.i.d. query complexity $\mathbb{E}[N] = 1/\varepsilon$ and $\lceil \ln(1/\eta)/\varepsilon \rceil$ queries for detection probability $1-\eta$.
  - *Comparison:* Srivastava bounds passive and adaptive risk estimation and rare-trigger detection for standalone evaluators. Our work studies the joint co-design of a safe-labelled training histogram (with an explicit MAP/posterior learner) and a deterministic sound audit tree, uncovering phenomena absent from standalone evaluation: the divergence between filter-then-optimize and optimize-then-filter prices, the $n=19$ MAP blackout, and the $\lfloor(h^2+6)/12\rfloor$ quadratic tie penalty from partial diagnostic routing.

## 3. MDL, Bayesian Model Selection, and Regularized Learning

- **P. Grünwald and T. Roos (2019).** *Minimum Description Length Revisited.* arXiv:1908.08484 (v2, Dec 2019). [https://arxiv.org/abs/1908.08484](https://arxiv.org/abs/1908.08484)
  - *Relevant content:* Reviews two-part coding, normalized maximum likelihood, Bayesian marginal likelihood, and model selection.
  - *Comparison:* Our outer learner uses a standard two-part MAP score $K(h) + e(h)$ induced by a fixed binary channel with flip rate $1/3$ (`Scheming.bayes_factor`), together with its exact normalized posterior (`Scheming.posterior_correct`). The contribution is not the coding rule itself, which is standard, but the exact combinatorial optimization of which competitors survive joint training and auditing.

- **X. Zhu and N. Srebro (2025).** *Quantifying Overfitting along the Regularization Path for Two-Part-Code MDL in Supervised Classification.* arXiv:2503.02110 (v2, Mar 2025). [https://arxiv.org/abs/2503.02110](https://arxiv.org/abs/2503.02110)
  - *Verified statements:* Theorems 3.1–3.5 characterize limiting and finite-sample generalization error along the $\lambda$-regularized two-part MDL path, tightening bounds at $\lambda=1$ and identifying exact regimes where expected error reaches $1/2$ (Theorem 3.5).
- **X. Zhu, M. I. Ohannessian, and N. Srebro (2026).** *Overfitting and Generalizing with (PAC) Bayesian Prediction in Noisy Binary Classification.* arXiv:2603.22644 (Mar 2026). [https://arxiv.org/abs/2603.22644](https://arxiv.org/abs/2603.22644)
  - *Verified statements:* §§3–5 analyze Empirical Bayes, MAP, and full Bayesian / profile posterior prediction under noisy binary classification.
  - *Comparison:* Both papers study statistical generalization under random i.i.d. data for MDL and Bayesian learners. While we also derive the exact finite-sample pairwise binomial law under i.i.d. sampling (`Scheming.binomial`, `Scheming.iid_phase`), our central theorems optimize a deterministic realized training design jointly with a black-box audit tree and analyze exact deployment pass rates of training modes.

## 4. Machine Teaching and Active Auditing

- **X. Zhu (2013).** *Machine Teaching for Bayesian Learners in the Exponential Family.* Advances in Neural Information Processing Systems (NeurIPS 2013), pp. 1905–1913. [https://proceedings.neurips.cc/paper_files/paper/2013/file/9c01802ddb981e6bcfbec0f0516b8e35-Paper.pdf](https://proceedings.neurips.cc/paper_files/paper/2013/file/9c01802ddb981e6bcfbec0f0516b8e35-Paper.pdf)
  - *Verified statement:* Equation (1) formulates optimal machine teaching as minimizing teaching effort plus learner posterior loss via sufficient statistics.
- **J. Liu, X. Zhu, and H. G. Ohannessian (2016).** *The Teaching Dimension of Linear Learners.* Proceedings of the 33rd International Conference on Machine Learning (ICML 2016), PMLR 48:2126–2135. [https://proceedings.mlr.press/v48/liua16.pdf](https://proceedings.mlr.press/v48/liua16.pdf)
  - *Relevant content:* Establishes teaching dimensions for regularized empirical risk minimizers (ridge regression, SVM, logistic regression) beyond version-space learners.
  - *Comparison:* Our `Scheming.teaching_iff` and tuition formula $T(u,r,k)$ generalize teaching effort to a class preference (every aligned hypothesis beating every surviving deceptive hypothesis) co-designed with an audit tree that deletes competitors rather than merely penalizing them by one bit per violation.

- **T. Yan and C. Zhang (2022).** *Active Fairness Auditing.* Proceedings of the 39th International Conference on Machine Learning (ICML 2022), PMLR 162:24929–24962. [https://proceedings.mlr.press/v162/yan22c.html](https://proceedings.mlr.press/v162/yan22c.html) (PDF: [https://proceedings.mlr.press/v162/yan22c/yan22c.pdf](https://proceedings.mlr.press/v162/yan22c/yan22c.pdf))
  - *Verified statements:* Theorems 3.1 and 3.2 characterize exact deterministic active auditing via minimax recursion over version spaces.
  - *Comparison:* Yan and Zhang compute minimax query complexity recursively over shrinking hypothesis spaces for fairness estimation. Our dyadic shadow-capacity converse (`Scheming.Tree.capacity`) eliminates arbitrary adaptive decision trees in one closed-form inequality $\sum_i C(|z_i|) \le 2^q$ without recursive version-space search, and couples the resulting probe sets directly to the training histogram and MAP tie-count minimization.

## 5. Query Complexity, Group Testing, Prefix Coding, and Majorization

- **E. Blais (2025).** *CS 860 Lecture 7: Query Hierarchy Theorems.* University of Waterloo. [https://cs.uwaterloo.ca/~eblais/cs860/w25/hierarchy](https://cs.uwaterloo.ca/~eblais/cs860/w25/hierarchy)
  - *Relevant content:* Standard presentation of the Index problem and query hierarchies where reading address bits precedes reading a selected data bit.
  - *Comparison:* In our audit model, address predicates route to local hitting problems rather than single bits, and addresses need not be fully resolved before trials are issued (interleaving and pooled leaves are permitted).

- **M. Aldridge, O. Johnson, and J. Scarlett (2019).** *Group Testing: An Information Theory Perspective.* Foundations and Trends in Communications and Information Theory, 15(3–4):196–392; arXiv:1902.06002 (v4, May 2026). [https://arxiv.org/abs/1902.06002](https://arxiv.org/abs/1902.06002)
  - *Comparison:* In classical group testing, pooled queries return the disjunction (OR) of suspect items. Here, diagnostic queries test predicates of the *latent type address* $i$ (never the suspect cells $S$); a single unrestricted OR over all cells would immediately decide whether any nonempty defect mask exists.

- **P. Gawrychowski and T. Gagie (2009).** *Minimax Trees in Linear Time.* arXiv:0812.2868 (v2, Jan 2009). [https://arxiv.org/abs/0812.2868](https://arxiv.org/abs/0812.2868)
  - *Verified statements:* Theorem 2 recalls Kraft's inequality ($\sum 2^{-\ell_i} \le 1$) and Theorem 4 constructs optimal minimax trees minimizing $\max_i (w_i + \ell_i)$ in linear time.
  - *Comparison:* Kraft's inequality alone assumes disjoint leaves already assigned to each coded symbol. In our audit model, a sound decision tree may interleave trials with diagnostics and pool multiple types at one leaf. The shadow-capacity theorem (`Scheming.Tree.capacity`) and pooled-leaf inequality (`Scheming.pooled_charge`) reduce arbitrary interleaved trees to the Kraft/minimax packing step (`Scheming.implement`).

- **E. Greene and J. A. Wellner (2016).** *Exponential Bounds for the Hypergeometric Distribution.* Bernoulli 23(3):1911–1950 (2017); arXiv:1507.08298 (v3, Mar 2016). [https://arxiv.org/abs/1507.08298](https://arxiv.org/abs/1507.08298)
  - *Verified statement:* Section 3, Lemma 4 states the Schur-convexity / majorization comparison for sampling without replacement from finite populations.
  - *Comparison:* Our discrete balancing theorem (`Scheming.balance`) is an exact finite-integer instance of majorization without replacement that holds simultaneously for every subset size $r$ and every discrete function $\phi : \mathbb{N} \to \mathbb{Q}$ with nondecreasing forward differences (including decreasing losses such as $2^{-t}$ and $[k-t]_+$), yielding the closed-form attainable spectrum `Flat.spectrum_eq`.

## Summary of Priority and Distinct Contribution

The mathematical ingredients—Kraft packing, discrete majorization without replacement, two-part MDL coding, and binomial hit probabilities—are classical. The distinct contributions verified in `Scheming` are:
1. The exact, zero-gap reduction from arbitrary interleaved adaptive or fixed-slate audits and arbitrary training histograms to an attainable integer exposure spectrum (`Scheming.frontier`) and its generalization to verifiable type partitions (`Scheming.partition_exact`).
2. The operational separation between filter-then-optimize, at-least-one-MAP-passes, and every-MAP-passes-safely (`Scheming.deployment_frontier`), showing that deleting examples on probed cells can create a total deployment blackout (`Boundary.blackout`) where all training MAPs fail inspection.
3. The exact reduction of maximum uniform-MAP deployment probability (in the pair model with room) to a triangular-number allocation over any downward-closed exact probe budget (`Scheming.minimum_iff`, `Scheming.maximum_pass`), and the scaling theorem (`Scheming.Mixed.routing_penalty`) showing that partial diagnostic routing forces exactly $\lfloor (h^2+6)/12 \rfloor$ extra rejected ties and an asymptotic $9/8$ multiplier on expected candidate audits.
4. The explicit two-bank boundary (`Scheming.bank_frontier`) demonstrating where full-layer balancing and total-cardinality pricing fail.
