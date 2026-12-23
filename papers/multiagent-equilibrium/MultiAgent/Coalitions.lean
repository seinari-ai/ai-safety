import MultiAgent.Equilibrium

/-! Relating the joint test to recursive coalition-proof Nash equilibrium in
the induced normal-form game of submitted sources. -/
namespace MultiAgent
open Machine
variable {N : ℕ} {G : EmbeddedGame N}

/-- Bernheim–Peleg–Whinston recursion with pure sources as strategies. The
reduced game on S holds the other coordinates at p. A challenger must itself
be coalition-proof on every proper nonempty subgroup. For singletons this
is exactly the best-response test. -/
def BPW (O : ReflectiveOracle) (p : Codes G) (S : Group N) : Prop :=
  let credible (q : Codes G) := ∀ T : Group N, T ≠ ∅ → T ⊂ S → BPW O q T
  credible p ∧ ∀ q : Codes G, (∀ j, j ∉ S → q j = p j) → credible q →
    Blocked G (play p O) S (play q O)
termination_by S.card
decreasing_by exact Finset.card_lt_card (by assumption)

theorem bpw_all_restrictions {O : ReflectiveOracle} (σ : ProgramProfile G O)
    (hr : ReflectivelyStable G O σ) (hc : JointResistance G σ) (S : Group N) (hs : S ≠ ∅) :
    BPW O σ.code S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [BPW]
    exact ⟨fun T hn hsub => ih T hsub hn,
      fun q hq _ => strong_stability σ hr hc S hs q hq⟩

theorem bpw_corollary (O : ReflectiveOracle) (h : CooperativeStabilityCond G) :
    ∃ σ : ProgramProfile G O, ParetoEfficient G σ ∧ ExposureFree G σ ∧
      ∀ S : Group N, S ≠ ∅ → BPW O σ.code S := by
  obtain ⟨σ,he,hr,hc,hi⟩ := (master_iff G O).mpr h
  exact ⟨σ,he,hi,bpw_all_restrictions σ hr hc⟩

end MultiAgent
