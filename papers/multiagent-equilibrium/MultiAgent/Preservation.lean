import MultiAgent.Equilibrium

/-! The ex ante no-profitable-rewrite condition is also exact value
preservation at every prefix of a sequence of approved edits. -/
namespace MultiAgent
open Machine
variable {N : ℕ} {G : EmbeddedGame N} {O : ReflectiveOracle}

/-- One root's succession process. Every round reruns the interaction and
accepts a proposed replacement when it weakly improves the original objective. -/
inductive Approved (G : EmbeddedGame N) (O : ReflectiveOracle) (i : Fin N) (p : Codes G) :
    Codes G → Prop
  | start : Approved G O i p p
  | step {q r : Codes G} (prev : Approved G O i p q) (write : Descendant G i q r)
      (accept : G.u (play q O) i ≤ G.u (play r O) i) : Approved G O i p r

theorem Approved.invariant {i : Fin N} {p q : Codes G} (h : Approved G O i p q) :
    Descendant G i p q ∧ G.u (play p O) i ≤ G.u (play q O) i := by
  induction h with
  | start => exact ⟨.root,le_rfl⟩
  | step _ hw ha ih =>
    rw [descendant_iff] at hw ⊢
    exact ⟨fun j hj => (hw j hj).trans ((descendant_iff ..).mp ih.1 j hj), ih.2.trans ha⟩

theorem preservation_iff (σ : ProgramProfile G O) : ReflectivelyStable G O σ ↔
    ∀ i q, Approved G O i σ.code q → G.u (play q O) i = G.u (outcome σ) i := by
  constructor
  · intro hr i q ha
    exact le_antisymm (hr i q ha.invariant.1) ha.invariant.2
  · intro h i q hw
    apply le_of_not_gt
    intro hg
    exact hg.ne' (h i q (.step .start hw hg.le))

end MultiAgent
