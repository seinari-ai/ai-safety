# Literature Review, Priority, and Exact Comparisons

This document records primary public references, priority attributions, and theorem-level boundaries for *When to Retry a Suspicious Action: Exact Frontiers for Shared-Stock AI Control, Adaptive Composition, and Finite Verification Games*. All cited URLs were verified against public sources.

---

## 1. AI Control, Resampling, and Deployment Economics

- **Aryan Bhatt, Cody Rushing, Adam Kaufman, Tyler Tracy, Vasil Georgiev, David Matolcsi, Akbir Khan, and Buck Shlegeris (2025).** *Ctrl-Z: Controlling AI Agents via Resampling.* arXiv:2504.10374, §3.2 and Fig. 4. [https://arxiv.org/abs/2504.10374](https://arxiv.org/abs/2504.10374) ([PDF](https://arxiv.org/pdf/2504.10374))
  - **Relationship:** Supplies the motivating scored resampling mechanism on multi-step agent tasks (BashBench), where up to two fresh untrusted proposals are generated, the lower-scoring candidate is selected or execution defers to a trusted model, and an auditing rule operates alongside. Their headline empirical result (58% to 7% attack success at 5% honest performance cost) reflects their full protocol suite and red-team policies on BashBench.
  - **Distinction:** Our `Control/Retry.lean` models the explicit two-candidate minimum-score selection and trusted substitution as a scored batch interpreter with a binary public alarm gate and a pathwise hard reservation stock $k$, while omitting human auditing, trajectory rollback, incrimination from inner retry scores, and multi-action cumulative harm. Their empirical numbers do not supply the history-conditional moments required by our envelope.

- **Ryan Greenblatt, Buck Shlegeris, Kshitij Sachan, and Fabien Roger (2024).** *AI Control: Improving Safety Despite Intentional Subversion.* ICML 2024 / arXiv:2312.06942. [https://arxiv.org/abs/2312.06942](https://arxiv.org/abs/2312.06942) ([PDF](https://arxiv.org/pdf/2312.06942))
  - **Relationship:** Introduces the empirical AI control evaluation paradigm (code backdooring on APPS, trusted monitoring, defer-to-trusted, and auditing protocols) and the safety-versus-usefulness tradeoff under intentional subversion.
  - **Distinction:** Evaluates concrete protocols empirically on a coding benchmark; our results establish exact game-theoretic frontiers for a specified binary-alarm shared-stock contract and four canonical verification games.

- **Charlie Griffin, Louis Thomson, Buck Shlegeris, and Alessandro Abate (2024).** *Games for AI Control: Models of Safety Evaluations of AI Deployment Protocols.* arXiv:2409.07985, §§3–4, Prop. 4.1, and Appendix A. [https://arxiv.org/abs/2409.07985](https://arxiv.org/abs/2409.07985) ([PDF](https://arxiv.org/pdf/2409.07985))
  - **Relationship:** Formalizes partially observable AI deployment games with honest usefulness and worst-case safety, using behavioral Blue policies and memoryless Red policies in the main dynamic-programming model (Prop. 4.1 evaluates memoryless threshold policies against a fixed memoryless attack rate).
  - **Distinction:** In our shared-stock theorem (`Resample.lean`, `Retry.lean`), the monitor threshold engine is fixed, while the controller can arbitrarily correlate history-dependent allocation decisions across jobs and the attacker has full recall over public history with a single strategically timed payload. In `Memory.lean` and `Sensitivity.lean`, we also explicitly separate once-drawn finite-memory deterministic tables from fresh-coin stationary attacks.

- **Mikhail Terekhov, Zhen Ning David Liu, Caglar Gulcehre, and Samuel Albanie (2026).** *Control Tax: The Price of Keeping AI in Check.* ICLR 2026. [https://proceedings.iclr.cc/paper_files/paper/2026/file/c8c352e9ff2c3eb8511c6a996cbd77b1-Paper-Conference.pdf](https://proceedings.iclr.cc/paper_files/paper/2026/file/c8c352e9ff2c3eb8511c6a996cbd77b1-Paper-Conference.pdf)
  - **Relationship:** Quantifies the operational and financial cost ("control tax") of integrating monitoring and auditing into AI deployment pipelines, showing diminishing safety returns and budget-allocation tradeoffs across monitors and attack rates.
  - **Distinction:** Studies monitor selection and financial/compute auditing budgets empirically and theoretically across classifier tiers; our shared-stock theorem derives the exact safety-usefulness frontier under a hard pathwise intervention reserve and shows that below the stock ceiling the marginal honest usefulness cost per unit of safety is constant ($H_s = \sum_i f_i w_i / d_i$), independent of stock size and job order.

---

## 2. Inspection Games, Scheduling, and Sequential Testing

- **Bernhard von Stengel (2016).** *Recursive Inspection Games.* Operations Research / arXiv:1412.0129, Theorem 1, equations (4)–(8). [https://arxiv.org/abs/1412.0129](https://arxiv.org/abs/1412.0129) ([PDF](https://arxiv.org/pdf/1412.0129))
  - **Relationship:** Solves a general recursive inspection game over $N$ periods with $k$ inspections. Setting one violation, unit reward, and zero extra penalty gives $s=\binom{N}{k}$ and $t=\binom{N-1}{k}$, so inspector payoff is $-(N-k)/N$ and the first-period inspection probability is $k/N$.
  - **Distinction:** Our `Control/Oversight.lean` (`weak_verifier`) recovers the corresponding detection probability $dk/N$ against full-history stopping with imperfect conditional detection $d$. In the shared-stock resampling game (`Resample.lean`), monitoring the original action is free and enabling only consumes a stock unit *when an alarm arrives*; setting $f_i = 1$, $b_i = 1$, and constant $d_i = d$ specializes $C_N(k)$ back to $dk/N$.

- **Vassili N. Kolokoltsov, Oleg A. Malafeyev, and coauthors (2013).** *Dynamic Competitive Systems with Applications in Inspection Games* (reviewing Avenhaus and Canty, *Playing for Time*, pp. 3–4). arXiv:1306.4219. [https://arxiv.org/abs/1306.4219](https://arxiv.org/abs/1306.4219) ([PDF](https://arxiv.org/pdf/1306.4219))
  - **Relationship:** Documents classical inspection-game models incorporating both false alarms and missed detections.
  - **Distinction:** Our contribution is the simultaneous two-sided certificate coupling a pathwise alarm-contingent reservation stock $k$ with expected honest replacement loss $B$, realized in a scored two-retry interpreter and uniform over a conditional envelope.

- **James R. Jackson (1955) / Walter Böhm.** *Scheduling a Production Line to Minimize Maximum Tardiness* (earliest-due-date rule; see W. Böhm, *Scheduling Theory*, Chapter 2, Theorem 2.5.2). [https://statmath.wu.ac.at/~boehm/book/chapter2.pdf](https://statmath.wu.ac.at/~boehm/book/chapter2.pdf)
  - **Priority:** Jackson owns the earliest-due-date (EDD) sorting rule minimizing maximum lateness / completion-plus-tail time.
  - **Contribution:** `Control/Order.lean` proves the exact reduction of the single-unit shared-stock reciprocal ceiling $C_s(1)^{-1} = \max_j \left(\sum_{i<j} f_i/d_i + 1/d_j\right)$ to Jackson's objective with processing time $f_j/d_j$ and delivery tail $(1-f_j)/d_j$ (due date $-(1-f_j)/d_j$), showing that sorting by descending $(1-f_j)/d_j$ dominates every permutation simultaneously at every loss allowance $B$.

- **Abraham Wald and Jacob Wolfowitz (1948).** *Optimum Character of the Sequential Probability Ratio Test.* Annals of Mathematical Statistics, 19(3):326–339. [https://doi.org/10.1214/aoms/1177730197](https://doi.org/10.1214/aoms/1177730197)
  - **Relationship:** Establishes optimality of the SPRT for minimizing expected sample size under fixed error constraints for simple hypotheses.
  - **Distinction:** In our `Debate.lean` and `Sensitivity.lean` (§3), the resource is a hard cap of $n$ challenges with no reward for unused checks, so a full-length likelihood-ratio test (with fair tie-breaking) is optimal against reactive conditional-accuracy adversaries (`Debate.mimic_bound`, `check_bound`).

---

## 3. Finite Games, Ordered-Field Minimax, and Verified Solvers

- **John von Neumann (1928).** *Zur Theorie der Gesellschaftsspiele.* Mathematische Annalen, 100:295–320. [https://doi.org/10.1007/BF01448847](https://doi.org/10.1007/BF01448847)
- **Thomas S. Ferguson.** *Game Theory*, Part II, §§2–4 (optimal strategies, Shapley–Snow basic solutions, linear programming). [https://fanchung.ucsd.edu/152/fergusonII.pdf](https://fanchung.ucsd.edu/152/fergusonII.pdf)
- **Andrew Chi-Chih Yao (1977).** *Probabilistic Computations: Toward a Unified Measure of Complexity.* 18th IEEE FOCS, pp. 222–227. [https://doi.org/10.1109/SFCS.1977.24](https://doi.org/10.1109/SFCS.1977.24)
- **Komei Fukuda and Alain Prodon (1996).** *Double Description Method Revisited.* Combinatorics and Computer Science, LNCS 1120:91–111. [https://doi.org/10.1007/3-540-61576-8_77](https://doi.org/10.1007/3-540-61576-8_77); and **Komei Fukuda**, *Polyhedral Computation*, Lemma 2.9. [https://www.lab2.kuis.kyoto-u.ac.jp/~avis/courses/pc/2010/notes/lec5.pdf](https://www.lab2.kuis.kyoto-u.ac.jp/~avis/courses/pc/2010/notes/lec5.pdf)
  - **Relationship:** Once finite behavioral covers are fixed, `Master.minimax` is classical finite minimax (von Neumann 1928; Yao 1977). The positive/negative slope pairing in `Projection.lean` is closely related to Fourier–Motzkin elimination and the double-description method (Fukuda & Prodon 1996).
  - **Distinction:** `Projection.lean` carries normalized attack samplers directly, allows redundant crossings without asserting extremality, uses a chord inequality for the convex maximum of affine functions, and reconstructs both players' samplers by back-substitution in any ordered field.

- **Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (2026).** *A Lean Formalization of Finite Zero Sum Minimax via Sion's Theorem.* Hexagon 2609.00148v1, Theorems 5.1–5.2 and §7. [https://hexagonmath.org/pdf/2609.00148v1](https://hexagonmath.org/pdf/2609.00148v1)
  - **Relationship:** Formalizes real-valued finite zero-sum minimax in Lean 4 via Sion's minimax theorem on compact convex simplices; witnesses are existential.
- **EconCSLib.** `Minimax.minimax` blueprint (ordered-field minimax in Lean). [https://gametheoryinlean.github.io/blueprint/math/math_minimax_ordered_field_minimax.html](https://gametheoryinlean.github.io/blueprint/math/math_minimax_ordered_field_minimax.html)
  - **Relationship:** Establishes ordered-field minimax existence in Lean via reduction to a zero-value game on $I \oplus J \oplus \mathrm{Unit}$ and the theorem of the alternative. Ordered-field generality and existence of field-valued optimal vectors are prior results.
- **Filip Marić, Mirko Spasić, and René Thiemann.** *An Incremental Simplex Algorithm with Unsatisfiable Core Generation.* Archive of Formal Proofs (Isabelle/HOL). [https://isa-afp.org/entries/Simplex.html](https://isa-afp.org/entries/Simplex.html)
  - **Relationship:** Verifies an executable incremental rational simplex solver in Isabelle/HOL, providing a general route to verified LP feasibility for matrix games.
  - **Distinction:** Our `Projection.lean` / `Master.lean` executes directly over $\mathbb{Q}$ inside Lean to produce both optimal samplers (`Sweep.attack`, `Sweep.recover`), serving as a compact verified construction, while `Bench.lean` explicitly demonstrates that an unverified rational simplex tableau is orders of magnitude faster on 9 test games (e.g., 1.77 ms vs. 8.36 s on the $11\times 6$ balanced audit game).

---

## 4. Comparison of Experiments, Information Theory, and Adaptive Composition

- **David Blackwell (1953).** *Equivalent Comparisons of Experiments.* Annals of Mathematical Statistics, 24(2):265–272. [https://doi.org/10.1214/aoms/1177729032](https://doi.org/10.1214/aoms/1177729032); and **Omer Tamuz**, *Information and Experiments*, Theorem 3.1. [https://www.tamuz.caltech.edu/teaching/info.pdf](https://www.tamuz.caltech.edu/teaching/info.pdf)
  - **Relationship:** Blackwell's theorem characterizes dominance across *all* decision problems via garbling. Here, a protocol class, endpoint score, and information pattern are fixed; equal capacities need not imply Blackwell equivalence. Instead, `Joint.scalar_law` classifies the exact two-bit endpoint objectives for which two scalar capacities determine the joint value under adaptive interleaving.

- **Claude E. Shannon (1948, 1959).** *A Mathematical Theory of Communication*, Bell System Technical Journal 27:379–423, §§12–13 and Theorem 11. [https://www.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf](https://www.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf); and *Coding Theorems for a Discrete Source With a Fidelity Criterion*, IRE National Convention Record, 1959. [https://gwern.net/doc/cs/algorithm/information/1959-shannon.pdf](https://gwern.net/doc/cs/algorithm/information/1959-shannon.pdf)
  - **Relationship:** Only the operational achievability-plus-converse structure is analogous. Our "capacity" is a one-game worst-case score in $[0,1]$, not mutual information, bit rate, or asymptotic channel coding rate.

- **Andrew Drucker (2012).** *Improved Direct Product Theorems for Randomized Query Complexity.* Computational Complexity / arXiv:1005.0644, §6.1, Lemma 6.1 (pp. 16–17). [https://arxiv.org/abs/1005.0644](https://arxiv.org/abs/1005.0644) ([PDF](https://arxiv.org/pdf/1005.0644))
  - **Priority (explicit reduction):** The positive *value* upper bound in `Joint.composition` follows from Drucker's supermartingale gambling argument (adding the drift hypothesis used in the proof on pp. 16–17, which is omitted from the displayed arXiv v2 lemma statement). Specifically: under the product of local hard priors, at any positive-mass transcript the posterior factors across devices; setting each coordinate's fortune to the optimal posterior local value with remaining queries yields a supermartingale for any coordinatewise nondecreasing multilinear extension $\bar{F}$ (equivalently, decomposing $\bar{F}$ into weighted upper level sets). Averaging over initial coins and matching via serial play proves the value identity.
  - **What is new here:** Drucker's argument evaluates unconstrained locally optimal continuations and yields neither a structural pruning of the submitted interleaved tree nor an installation-size bound. Our `Joint.extract`, `Joint.extraction`, and `Joint.extraction_weight` transform any given interleaved tree $T$ under any product prior into a *single* pair of local trees $(L, R)$ that simultaneously dominates $T$ for *every* increasing readout $F$ while satisfying $W(L) \le W(T)$, $W(R) \le W(T)$, and $W(L)+W(R) \le W(T)+c$ under arbitrary nonnegative integer instruction prices (and $\mathrm{nodes}(L)+\mathrm{nodes}(R) \le \mathrm{nodes}(T)+1$). Moreover, `Joint.scalar_law` proves the exact converse against all candidate scalar decoders $g$, and the shared-stock resampling theorem (`Resample.lean`) escapes the independent-fortune reduction altogether because one strategic strike and one shared stock couple all jobs.

- **Abel Molina and John Watrous (2012).** *Hedging Bets with Correlated Quantum Strategies.* Proc. R. Soc. A / arXiv:1104.1140, §4 ("Analysis for the classical setting"). [https://arxiv.org/abs/1104.1140](https://arxiv.org/abs/1104.1140) ([PDF](https://arxiv.org/pdf/1104.1140))
- **Abel Molina (2020).** *Optimal Quantum Strategies for Threshold Games.* arXiv:2008.07445, Introduction. [https://arxiv.org/abs/2008.07445](https://arxiv.org/abs/2008.07445) ([PDF](https://arxiv.org/pdf/2008.07445))
  - **Relationship:** Establish classical non-hedging for independent threshold tests as a contrast to quantum hedging. Our `Joint.extraction` strengthens the classical statement to a simultaneous, cost-bounded tree extraction valid for every monotone two-bit readout, and `Joint.scalar_law` proves necessity of monotonicity.

---

## 5. Debate, Amplification, Off-Switch Control, and Deception Auditing

- **Paul Christiano, Buck Shlegeris, and Dario Amodei (2018).** *Supervising Strong Learners by Amplifying Weak Experts.* arXiv:1810.08575. [https://arxiv.org/abs/1810.08575](https://arxiv.org/abs/1810.08575) ([PDF](https://arxiv.org/pdf/1810.08575))
  - **Relationship:** Studies oversight amplification via recursive decomposition; our `Oversight.lean` treats a fixed detection interface $d$ under strategic timing.

- **Geoffrey Irving, Paul Christiano, and Dario Amodei (2018).** *AI Safety via Debate.* arXiv:1805.00899, Theorem 1. [https://arxiv.org/abs/1805.00899](https://arxiv.org/abs/1805.00899) ([PDF](https://arxiv.org/pdf/1805.00899))
- **Jonah Brown-Cohen, Geoffrey Irving, and Georgios Piliouras (2024).** *Scalable AI Safety via Doubly-Efficient Debate.* ICML 2024 / arXiv:2311.14125, Theorem 6.2. [https://arxiv.org/abs/2311.14125](https://arxiv.org/abs/2311.14125) ([PDF](https://arxiv.org/pdf/2311.14125))
- **Jonah Brown-Cohen, Geoffrey Irving, Simon C. Marshall, Ilan Newman, Georgios Piliouras, and Mario Szegedy (2026).** *Debate is Efficient with Your Time.* arXiv:2602.08630. [https://arxiv.org/abs/2602.08630](https://arxiv.org/abs/2602.08630) ([PDF](https://arxiv.org/pdf/2602.08630))
  - **Relationship:** Irving et al. (2018) connect optimal debate to PSPACE; Brown-Cohen et al. (2024) analyze stochastic cross-examination ($3/5$ completeness, $2/5$ soundness, $O(K^2)$ queries under a $K$-Lipschitz condition); Brown-Cohen et al. (2026) introduce Debate Query Complexity and upper-bound it by $\log_2(s)+3$ for Boolean circuits of size $s$.
  - **Distinction:** In our `Debate.lean` and `Behavior.lean`, opposing explanations are already disclosed inputs and the judge pays only for subsequent binary challenges under a history-conditional accuracy floor $p \ge 1/2$. We solve the exact statistical game (`fallible_debate`), prove behavioral-kernel-to-tape realization equivalence (`behavior_value`), and in `Sensitivity.lean` quantify the exact drop under marginal reliability ($p$) and hidden persistent mistakes ($V_n = rp + (1-r)B_n$).

- **Nate Soares, Benja Fallenstein, Eliezer Yudkowsky, and Stuart Armstrong (2015).** *Corrigibility.* AAAI Workshop on AI and Ethics. [https://intelligence.org/files/Corrigibility.pdf](https://intelligence.org/files/Corrigibility.pdf)
- **Dylan Hadfield-Menell, Anca Dragan, Pieter Abbeel, and Stuart Russell (2017).** *The Off-Switch Game.* IJCAI 2017 / arXiv:1611.08219, equation (1) and Theorem 1. [https://arxiv.org/abs/1611.08219](https://arxiv.org/abs/1611.08219) ([PDF](https://arxiv.org/pdf/1611.08219))
  - **Relationship:** `Shutdown.bayes`, `defer_iff`, and `rational_premium` recover the one-shot Bayesian incentive comparison and exact deference premium of Hadfield-Menell et al. (2017). `Shutdown.robust` solves the adversarial unit-stakes game, and `Sensitivity.Switch.capacity` prices enlarging the enforceable command-response menu to include inversion. Self-modification and physical switch tampering (Soares et al. 2015) are outside this three-/four-action model.

- **Vishal Srivastava (2026).** *Fundamental Limits of Black-Box Safety Evaluation: Information-Theoretic and Computational Barriers from Latent Context Conditioning.* arXiv:2602.16984, Theorems 4.1, 5.1, 6.1. [https://arxiv.org/abs/2602.16984](https://arxiv.org/abs/2602.16984) ([PDF](https://arxiv.org/pdf/2602.16984))
  - **Relationship:** Establishes passive (Le Cam) and adaptive (Yao / hash-trigger) minimax lower bounds and cryptographic barriers for estimating deployment risk under rare latent triggers.
  - **Distinction:** Our `Deception.lean` solves a finite binary certification game with perfectly observable trigger hits and a benign-service obligation: reducing adaptive trees via the all-negative trace (`no_hit`) yields the exact service-detection frontier $1-(1-v)a$ (`service_iff`) and the exact hypergeometric balanced value $(1 + \binom{N-n}{d}/\binom{N}{d})^{-1}$ (`deception_audit`).

---

## 6. Companion Seinari Research Papers

- **Seinari Research (2026).** *Universal Oversight Capacity: Exact Sustainable Throughput Under a Single Verifier and Lifetime Risk Constraints* (`papers/universal-oversight-capacity/`, `Capacity/Capacity.lean` and `Capacity/Recall.lean`).
  - **Distinction:** Characterizes infinite-horizon sustainable honest throughput under a lifetime catastrophe ceiling, where `Capacity/Recall.lean` (`Recall.all_finite`) restricts the *verifier* to a finite randomized clockless automaton. Here the objective is finite-horizon strike detection (`Oversight.lean`, `Memory.lean`), where the memory bound constrains the *attacker* drawn once from a private law (with `Sensitivity.Fresh` quantifying fresh per-tick strike coins).

- **Seinari Research (2026).** *Debate with a Fallible Judge* (`papers/debate-amplification/`, `Debate/Dialogue.lean`, `Debate/Vote.lean`, `Debate/Costs.lean`).
  - **Distinction:** Accounts additionally for transcript length needed to transmit proposals ($2\lceil\log_2|W|\rceil+n$ turns) and arbitrary continuation games/risk vectors (`Dispute.reduction`), with the error-form recursion `bayes(p,n,a,b) = a+b - best(p,n,a,b)`. Here proposals arrive disclosed, and we formalize the explicit reactive counterplan, full behavioral-kernel realization equivalence (`Behavior.lean`), and marginal/hybrid persistent-error ceilings (`Sensitivity.lean`).
