# Possibilistic Safety Motives: Operator-Algebraic Representation and Universal Factorization

**Seinari Research**  
December 2026

## Abstract

When can an arbitrary safety evaluation functional on closed-loop agent-environment decision systems be factored canonically through a single intrinsic invariant? This formal research note presents three machine-checked Lean 4.33.0 (`--trust=0`) modules (`SafetyMotive.Experiment`, `SafetyMotive.Agency`, and `SafetyMotive.Factorization`; 4 modules including the root import, 312 declarations, 161 theorems, standard axioms only) developing a possibilistic (set-valued, worst-case) comparison and universal-factorization theory for total closed-loop agencies.

First, without mentioning agencies, simulations, or equivalence relations, we define the ordered algebra $\mathrm{SafetyMotiveCat}(W)$ of monotone, top-preserving endomaps on ambiguity tasks $\mathrm{Task}(W)$ that commute with all world-restriction masks (`localize`), and derive root determination (`root`, `le_iff_root`), extensivity (`extensive`), finiteness for finite $W$, and closure under sequential composition (`seq`), principal choice (`join`), adversarial branching (`meet`), and masking (`restrictTo`). Second, we construct the non-thin category $\mathrm{Agency}(W)$ of total closed-loop decision systems whose morphisms are plan-compiler and world-blind transcript-decoder pairs (`Sim`), and prove a possibilistic Blackwell full-abstraction theorem over nonempty $W$: $\mathrm{motive}(A) \le \mathrm{motive}(B) \iff \mathrm{Nonempty}(A \to B)$ (`comparison`). We show that $\mathrm{motive}$ is an exact homomorphism for principal choice, adversarial gluing, and adaptive sequential composition (`motive_choose`, `motive_glue`, `motive_seq`), and construct a functorial section $\mathrm{Compile}(W)$ (`representation`, `compile_section`) realizing every algebraic operator as a concrete agency (finite whenever $W$ is finite, `finite_implementation`), with natural world-change pullbacks (`shift_natural`). Third, for an arbitrary (possibly non-thin) target category $\mathcal{C}$, we show that a single local axiom—that $\Phi$ maps duplicate-menu folding $\mathrm{fold}(A) : A.\mathrm{choose}(A) \to A$ to a monomorphism (`Stable`)—is equivalent to identifying all parallel simulations (`stable_iff_parallel`) and is necessary and sufficient for factorization $\Phi \cong \mathrm{SafetyMotive}(W) \ggg R$ up to canonical natural isomorphism (`universal_factorization`, `canonical_iso`). For partially ordered targets $L$, factorization is strictly unique without stability assumptions (`unique_realization`) and automatically preserves all three binary operations (`algebraic_factorization`).

We preserve the exact scope of the formalization as a research note: the theory is purely possibilistic (worst-case set-valued, not probabilistic), internal feedback loops reduce to their public support covers modulo bisimulation, and concrete safety realization functors (oversight, debate, shutdown) and cross-realization obstruction witnesses are not yet instantiated in Lean.

---

## 1. Introduction and Research-Note Scope

Safety evaluations of interactive decision systems take many forms: worst-case oversight guarantees, adversarial branching resilience, multi-round adaptive control, and transfer across world-model pullbacks. A recurring structural question is whether there exists a single intrinsic algebraic invariant of a closed-loop decision system through which every simulation-monotone, compositionally well-behaved evaluation functional must factor.

This research note presents a complete, machine-checked Lean 4.33.0 (`--trust=0`) formalization of such a universal-factorization theorem in the *possibilistic* (set-valued, worst-case) setting, inspired by Blackwell's comparison of statistical experiments (Blackwell, 1951, 1953), effectivity-function and predicate-transformer representations (Moulin and Peleg, 1982; Back and von Wright, 1998; Pauly, 2002), and the universal-factorization architecture of Grothendieck motives (Milne). The formalization consists of three layered modules:

1. **Intrinsic operator algebra** (`SafetyMotive/Experiment.lean`): an independent algebraic presentation $\mathrm{SafetyMotiveCat}(W)$ as the centralizer of world masks among monotone, top-preserving endomaps of downward-closed ambiguity tasks $\mathrm{Task}(W)$.
2. **Closed-loop agencies and possibilistic full abstraction** (`SafetyMotive/Agency.lean`): the non-thin category $\mathrm{Agency}(W)$ of total closed feedback loops with plan-compiler / transcript-decoder simulations, proving exact Blackwell-style full abstraction (`comparison`), algebraic homomorphisms for choice, adversarial gluing, and adaptive sequential composition, and an exact functorial compiler $\mathrm{Compile}(W)$ realizing every element of $\mathrm{SafetyMotiveCat}(W)$.
3. **Universal and algebraic factorization** (`SafetyMotive/Factorization.lean`): an intrinsic characterization (`universal_factorization`, `canonical_iso`) of all functors $\Phi : \mathrm{Agency}(W) \to \mathcal{C}$ into arbitrary (possibly non-thin) target categories $\mathcal{C}$ that factor through $\mathrm{SafetyMotive}(W)$, together with strict uniqueness and operation preservation in partially ordered score spaces (`unique_realization`, `algebraic_factorization`).

### Accurate Research-Note Scope

- All three proof modules plus the root import compile and pass a strict `--trust=0` transitive axiom audit (`Quot.sound`, `Classical.choice`, `propext`), with 312 declarations and 161 theorems across 4 modules.
- The semantics is strictly *possibilistic* (non-probabilistic, worst-case over nondeterministic support cells $A.\mathrm{cell}(p, o) \subseteq W$). Stochastic Markov kernels, randomized strategies, and expected-risk bounds are not modeled.
- Concrete domain realizations (e.g., worst-case oversight capacity, debate error amplification, or shutdown non-obstruction) and explicit cross-realization obstruction examples are *not yet* constructed inside Lean.
- Although every object of $\mathrm{Agency}(W)$ packages a private closed feedback loop (`Feedback`) whose support equals `cell`, `Agency.port` shows every total covering family admits a trivial one-move implementation; hence bisimulation classes depend only on the public cover family `cell`, not on internal state complexity.

| Lean module | Core formalized objects | Main theorems |
|---|---|---|
| `SafetyMotive/Experiment.lean` | `Task`, `mask`, `SafetyMotiveCat`, `seq`, `join`, `meet`, `restrictTo` | `root`, `le_iff_root`, `extensive`, `seq_mono`, `seq_assoc`, finiteness for finite $W$ |
| `SafetyMotive/Agency.lean` | `Feedback`, `Agency`, `Sim`, `Bisim`, `pull`, `shift`, `choose`, `glue`, `seq`, `envelope`, `SafetyMotive`, `Compile`, `Shift` | `data_processing`, `comparison`, `bisim_iff`, `motive_choose`, `motive_glue`, `motive_seq`, `representation`, `finite_implementation`, `compile_section`, `shift_natural` |
| `SafetyMotive/Factorization.lean` | `left`, `right`, `copair`, `fold`, `Stable`, `Operations`, `Laws`, `Preserves` | `different_tags`, `stable_iff_parallel`, `stable_of_factor`, `factorIso`, `universal_factorization`, `canonical_iso`, `unique_realization`, `algebraic_factorization` |

---

## 2. The Intrinsic Operator Algebra of Ambiguity Tasks

We begin in `SafetyMotive/Experiment.lean` without introducing agents, transcripts, or simulations. Fix a type $W$ of possible worlds.

**Definition 1 (Ambiguity tasks and masking).** A *task* $K \in \mathrm{Task}(W)$ consists of a predicate $K.\mathrm{ok} : \mathcal{P}(W) \to \mathrm{Prop}$ that is downward closed ($A \subseteq B \to K.\mathrm{ok}(B) \to K.\mathrm{ok}(A)$) and accepts every subsingleton ($A.\mathrm{Subsingleton} \to K.\mathrm{ok}(A)$). Order $\mathrm{Task}(W)$ by *easiness*: $K \le L \iff \forall A,\, K.\mathrm{ok}(A) \to L.\mathrm{ok}(A)$. Key constructors are `exactTask` ($A.\mathrm{Subsingleton}$), `easy` (always true), `span C` ($A \subseteq C \vee A.\mathrm{Subsingleton}$), and the *mask* $(K.\mathrm{mask}(C)).\mathrm{ok}(A) := K.\mathrm{ok}(A \cap C)$.

**Definition 2 (Mask-commuting task transformers; `SafetyMotiveCat`).** An object $F \in \mathrm{SafetyMotiveCat}(W)$ is a monotone endomap $F.\mathrm{run} : \mathrm{Task}(W) \to \mathrm{Task}(W)$ satisfying $F.\mathrm{run}(\mathrm{easy}(W)) = \mathrm{easy}(W)$ (`normal`) and $F.\mathrm{run}(K.\mathrm{mask}(C)) = (F.\mathrm{run}(K)).\mathrm{mask}(C)$ (`localize`), ordered pointwise by *power*: $F \le G \iff \forall K,\, F.\mathrm{run}(K) \le G.\mathrm{run}(K)$. When $W$ is finite, both $\mathrm{Task}(W)$ and $\mathrm{SafetyMotiveCat}(W)$ are finite.

**Proposition 1 (Root determination, extensivity, and algebraic closure).** For all $F, G, H \in \mathrm{SafetyMotiveCat}(W)$, $K \in \mathrm{Task}(W)$, and $A, C \subseteq W$:
1. (`root`) $(F.\mathrm{run}(K.\mathrm{mask}(A))).\mathrm{ok}(\mathrm{univ}) \iff (F.\mathrm{run}(K)).\mathrm{ok}(A)$.
2. (`le_iff_root`) $F \le G \iff \forall K,\, (F.\mathrm{run}(K)).\mathrm{ok}(\mathrm{univ}) \to (G.\mathrm{run}(K)).\mathrm{ok}(\mathrm{univ})$.
3. (`extensive`) $K \le F.\mathrm{run}(K)$.
4. (`seq`, `join`, `meet`, `restrictTo`) $\mathrm{SafetyMotiveCat}(W)$ is closed under associative monotone composition $(F.\mathrm{seq}(G)).\mathrm{run}(K) := F.\mathrm{run}(G.\mathrm{run}(K))$, pointwise disjunction $F.\mathrm{join}(G)$, pointwise conjunction $F.\mathrm{meet}(G)$, and masking $\mathrm{restrictTo}(C)(K) := K.\mathrm{mask}(C)$.

---

## 3. Closed-Loop Agencies, Full Abstraction, and Canonical Compilation

In `SafetyMotive/Agency.lean`, a *feedback loop* $D \in \mathrm{Feedback}(W, Q, O)$ defines private `State`, `Move`, and relations `env`, `agent`, `observe`, with support $D.\mathrm{support}(q, o) := \{w \in W \mid \exists s, a,\, D.\mathrm{env}(w, q, a, s) \wedge D.\mathrm{agent}(s, a) \wedge D.\mathrm{observe}(q, a, s, o)\}$.

**Definition 3 (Agencies and plan simulations).** An *agency* $A \in \mathrm{Agency}(W)$ consists of a nonempty plan type $A.\mathrm{Plan}$, transcript family $A.\mathrm{Obs} : A.\mathrm{Plan} \to \mathrm{Type}$, public ambiguity cells $A.\mathrm{cell} : (p : A.\mathrm{Plan}) \to A.\mathrm{Obs}(p) \to \mathcal{P}(W)$ covering $W$, and a closed feedback loop certifying $A.\mathrm{cell}(p, o) = A.\mathrm{loop}.\mathrm{support}(p, o)$. A *simulation* $f \in \mathrm{Sim}(A, B)$ supplies a plan compiler $f.\mathrm{ask} : A.\mathrm{Plan} \to B.\mathrm{Plan}$ and a world-blind transcript decoder $f.\mathrm{read} : (p : A.\mathrm{Plan}) \to B.\mathrm{Obs}(f.\mathrm{ask}(p)) \to A.\mathrm{Obs}(p)$ with $B.\mathrm{cell}(f.\mathrm{ask}(p), o) \subseteq A.\mathrm{cell}(p, f.\mathrm{read}(p, o))$. Two agencies are *bisimilar* (`Bisim A B`) when simulations exist in both directions.

Via `Agency.port`, the library defines world-model pullback `pull f` / `shift f`, tagged principal choice `choose`, adversarial gluing `glue`, and adaptive sequential composition `seq`. Define the safety motive functor $\mathrm{SafetyMotive}(W) : \mathrm{Agency}(W) \to \mathrm{SafetyMotiveCat}(W)$ by
$$(A.\mathrm{motive}.\mathrm{run}(K)).\mathrm{ok}(D) := \exists p : A.\mathrm{Plan},\; \forall o : A.\mathrm{Obs}(p),\; K.\mathrm{ok}(D \cap A.\mathrm{cell}(p, o)),$$
with functoriality established by `data_processing`.

**Theorem 1 (Possibilistic Blackwell comparison, homomorphisms, and canonical realization).** Assume $W$ is arbitrary for (2)–(4) and nonempty for (1) and (5).
1. (`comparison`, `bisim_iff`) $A.\mathrm{motive} \le B.\mathrm{motive} \iff \mathrm{Nonempty}(A \to B)$, so $\mathrm{SafetyMotive}(W)$ is full and $\mathrm{Nonempty}(\mathrm{Bisim}(A, B)) \iff A.\mathrm{motive} = B.\mathrm{motive}$.
2. (`motive_choose`, `motive_glue`, `motive_seq`) $(A.\mathrm{choose}(B)).\mathrm{motive} = A.\mathrm{motive}.\mathrm{join}(B.\mathrm{motive})$, $(A.\mathrm{glue}(B)).\mathrm{motive} = A.\mathrm{motive}.\mathrm{meet}(B.\mathrm{motive})$, and $(A.\mathrm{seq}(B)).\mathrm{motive} = A.\mathrm{motive}.\mathrm{seq}(B.\mathrm{motive})$.
3. (`representation`, `compile_section`) The canonical compilation $F.\mathrm{compile} \in \mathrm{Agency}(W)$ (plans $\{K : \mathrm{Task}(W) \mid (F.\mathrm{run}(K)).\mathrm{ok}(\mathrm{univ})\}$, transcripts $\{D \subseteq W \mid K.\mathrm{ok}(D)\}$, cells $(K, D) \mapsto D$) satisfies $F.\mathrm{compile}.\mathrm{motive} = F$, giving a functor $\mathrm{Compile}(W)$ with $\mathrm{Compile}(W) \ggg \mathrm{SafetyMotive}(W) = \mathbf{1}$.
4. (`finite_implementation`) Whenever $W$ is finite, $F.\mathrm{compile}.\mathrm{Plan}$ and every $F.\mathrm{compile}.\mathrm{Obs}(p)$ are finite.
5. (`shift_natural`) For $f : V \to W$, $\mathrm{Shift}(f) := \mathrm{Compile}(W) \ggg \mathrm{shift}(f) \ggg \mathrm{SafetyMotive}(V)$ satisfies $(\mathrm{Shift}(f)).\mathrm{obj}(A.\mathrm{motive}) = (\mathrm{pull}(f, A)).\mathrm{motive}$.

---

## 4. Universal Factorization in Arbitrary and Ordered Targets

Unlike $\mathrm{SafetyMotiveCat}(W)$, $\mathrm{Agency}(W)$ is non-thin: $\mathrm{left}(A, A) \ne \mathrm{right}(A, A) : A \to A.\mathrm{choose}(A)$ (`different_tags`). Define $\mathrm{fold}(A) := \mathrm{copair}(\mathbf{1}_A, \mathbf{1}_A) : A.\mathrm{choose}(A) \to A$ and call a functor $\Phi : \mathrm{Agency}(W) \to \mathcal{C}$ *stable* (`Stable Φ`) if $\Phi.\mathrm{map}(\mathrm{fold}(A))$ is a monomorphism for every $A$.

**Theorem 2 (Universal factorization and canonical uniqueness).** Let $\mathcal{C}$ be an arbitrary category and $\Phi : \mathrm{Agency}(W) \to \mathcal{C}$ a functor.
1. (`stable_iff_parallel`) $\mathrm{Stable}(\Phi) \iff \forall A, B,\, \forall (f, g : A \to B),\, \Phi.\mathrm{map}(f) = \Phi.\mathrm{map}(g)$.
2. (`universal_factorization`) Assuming $W$ is nonempty, $\mathrm{Stable}(\Phi) \iff \exists R : \mathrm{SafetyMotiveCat}(W) \to \mathcal{C},\; \mathrm{Nonempty}(\Phi \cong \mathrm{SafetyMotive}(W) \ggg R)$, realized by $R := \mathrm{Compile}(W) \ggg \Phi$ via `factorIso`.
3. (`canonical_iso`) Assuming $W$ is nonempty, any comparison $i : \mathrm{SafetyMotive}(W) \ggg R \cong \mathrm{SafetyMotive}(W) \ggg S$ lifts to a *unique* natural isomorphism $j : R \cong S$ with $j_{\mathrm{hom}}(A.\mathrm{motive}) = i_{\mathrm{hom}}(A)$ for all $A$.

**Corollary 1 (Strict uniqueness and algebraic factorization in ordered targets).** Assume $W$ is nonempty and let $(L, \le)$ be a partial order.
1. (`unique_realization`) For every functor $\Phi : \mathrm{Agency}(W) \to L$, there exists a unique $R : \mathrm{SafetyMotiveCat}(W) \to L$ with $\Phi = \mathrm{SafetyMotive}(W) \ggg R$.
2. (`algebraic_factorization`) Any simulation-monotone map $\varphi : \mathrm{Agency}(W) \to L$ respecting binary operations $(\mathrm{op}.\mathrm{choose}, \mathrm{op}.\mathrm{glue}, \mathrm{op}.\mathrm{seq})$ factors uniquely through a realization functor $R$ that preserves $\mathrm{join}$, $\mathrm{meet}$, and $\mathrm{seq}$.

---

## 5. Formal Verification and Audit

Built under Lean 4.33.0 with Mathlib `v4.33.0` and `moreLeanArgs = ["--trust=0"]` (`lakefile.toml`). Running `./run.sh` builds all four modules (`SafetyMotive.Experiment`, `SafetyMotive.Agency`, `SafetyMotive.Factorization`, `SafetyMotive`) and `Seinari.Audit`, then runs `lake env lean --trust=0 Audit.lean`:

```text
SafetyMotive: 4 modules, 312 declarations, 161 theorems; axioms [Quot.sound, Classical.choice, propext]
```

Zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `extern`.

---

## 6. Limitations and Open Problems

1. **Concrete realizations and shared obstructions.** Concrete safety realization functors (oversight, debate, shutdown) and explicit cross-realization obstruction witnesses are not yet instantiated in Lean.
2. **Possibilistic rather than probabilistic semantics.** Extending the framework to stochastic Markov kernels and convex expected-risk functionals remains open.
3. **Public-cover collapse of internal dynamics.** Because `Agency.port` implements any cover family via a trivial one-move loop, bisimulation classes depend only on `A.cell`, not internal state complexity or multi-agent equilibria.
4. **Nonempty world assumption.** Full abstraction and universal factorization assume `[Nonempty W]`.

---

## 7. Related Work and Bibliography

See [`LITERATURE.md`](LITERATURE.md) for detailed comparisons.

- R.-J. Back and J. von Wright (1998). *Refinement Calculus: A Systematic Introduction*. Springer. https://link.springer.com/book/10.1007/978-1-4612-1674-2
- D. Blackwell (1951). Comparison of experiments. *Proc. Second Berkeley Symp. on Math. Statist. and Prob.*, pp. 93–102. https://projecteuclid.org/ebooks/berkeley-symposium-on-mathematical-statistics-and-probability/Comparison-of-Experiments/chapter/Comparison-of-Experiments/bsmsp/1200500222
- D. Blackwell (1953). Equivalent comparisons of experiments. *Annals of Mathematical Statistics*, 24(2):265–272. https://projecteuclid.org/journals/annals-of-mathematical-statistics/volume-24/issue-2/Equivalent-Comparisons-of-Experiments/10.1214/aoms/1177729032.full
- M. Capucci, B. Gavranović, J. Hedges, and E. F. Rischel (2022). Towards foundations of categorical cybernetics. *ACT 2021*, EPTCS 372. https://arxiv.org/abs/2105.06332
- T. Fritz (2020). A synthetic approach to Markov kernels, conditional independence and theorems on sufficient statistics. *Advances in Mathematics*, 370:107239. https://arxiv.org/abs/1908.07021
- T. Fritz, T. Gonda, P. Perrone, and E. F. Rischel (2023). Representable Markov categories and comparison of statistical experiments in categorical probability. *Theoretical Computer Science*, 961:113896. https://arxiv.org/abs/2010.07416
- N. Ghani, J. Hedges, V. Winschel, and P. Zahn (2018). Compositional game theory. *LICS 2018*, pp. 472–481. https://arxiv.org/abs/1603.04641
- J. S. Milne. Motives—Grothendieck's dream. Expository notes. https://www.jmilne.org/math/xnotes/mot.html
- H. Moulin and B. Peleg (1982). Cores of effectivity functions and implementation theory. *Journal of Mathematical Economics*, 10(1):115–145. https://doi.org/10.1016/0304-4068(82)90009-X
- M. Pauly (2002). A modal logic for coalitional power in games. *Journal of Logic and Computation*, 12(1):149–166. https://doi.org/10.1093/logcom/12.1.149
