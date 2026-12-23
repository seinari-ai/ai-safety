import Universal.Basics

/-! # Two hulls of transfers
The intersection of all open convex supersets, unlike the closed cone, detects
simultaneous strictness. There are no coordinates to choose, dilations, margins,
auxiliary supports, or compactness assumptions in the statement.
-/
noncomputable section
open Set MeasureTheory Elicitation
open scoped Classical
namespace Universal

section Space
variable {E I : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- The evenly convex hull defined using open convex sets, not prices. -/
def openHull (D : Set E) := ⋂ U : Set E, ⋂ (_ : IsOpen U), ⋂ (_ : Convex ℝ U), ⋂ (_ : D ⊆ U), U

theorem subset_openHull (D : Set E) : D ⊆ openHull D := by
  intro x hx
  exact mem_iInter.mpr fun _ => mem_iInter.mpr fun _ => mem_iInter.mpr fun _ =>
    mem_iInter.mpr fun h => h hx

theorem openHull_mono {D D' : Set E} (h : D ⊆ D') : openHull D ⊆ openHull D' := by
  intro x hx
  simp only [openHull,mem_iInter] at hx ⊢
  exact fun U ho hc hs => hx U ho hc (h.trans hs)

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem openHull_iff (v : I → E) : 0 ∉ openHull (range v) ↔
    ∃ f : E →L[ℝ] ℝ, ∀ i, 0 < f (v i) := by
  simp only [openHull,mem_iInter]
  constructor
  · intro h
    push Not at h
    obtain ⟨U,ho,hc,hs,hz⟩ := h
    obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open hc ho hz
    rw [map_zero] at hf
    exact ⟨f,fun i => hf _ (hs (mem_range_self i))⟩
  · rintro ⟨f,hf⟩ h
    have h₀ : 0 < f 0 := h (f ⁻¹' Ioi 0) (isOpen_Ioi.preimage f.continuous)
      ((convex_Ioi (𝕜 := ℝ) (0:ℝ)).linear_preimage f.toLinearMap)
      (by rintro _ ⟨i,rfl⟩; exact hf i)
    exact (map_zero f).not_gt h₀

/-- A prescribed transfer reverses if and only if every open convex set containing
their nonnegative hull contains the negative transfer. -/
theorem reverse_iff [LocallyConvexSpace ℝ E] (v : I → E) (i : I) :
    -v i ∈ closure (PointedCone.hull ℝ (range v) : Set E) ↔
    -v i ∈ openHull (PointedCone.hull ℝ (range v) : Set E) := by
  constructor
  · intro h
    simp only [openHull,mem_iInter]
    intro U ho hc hs
    by_contra hn
    obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open hc ho hn
    have h₀ := hf _ (hs ((PointedCone.hull ℝ (range v)).zero_mem))
    rw [map_zero] at h₀
    have cone : ∀ x ∈ PointedCone.hull ℝ (range v), 0 ≤ f x := by
      intro x hx
      by_contra! hneg
      let a := f (-v i) / f x
      have hp : 0 < a := div_pos_of_neg_of_neg h₀ hneg
      have hlt := hf _ (hs (PointedCone.smul_mem _ hp.le hx))
      rw [map_smul,smul_eq_mul,show a = _ from rfl,div_mul_cancel₀ _ hneg.ne] at hlt
      exact lt_irrefl _ hlt
    exact h₀.not_ge (closure_minimal (t := {x | 0 ≤ f x}) cone
      (isClosed_le continuous_const f.continuous) h)
  · intro h
    by_contra hn
    let C : ProperCone ℝ E := ⟨(PointedCone.hull ℝ (range v)).closure,isClosed_closure⟩
    obtain ⟨f,hf,hneg⟩ := C.hyperplane_separation_point (x₀ := -v i) hn
    simp only [openHull,mem_iInter] at h
    have hs : f (-v i) < f (-v i) := h (f ⁻¹' Ioi (f (-v i)))
      (isOpen_Ioi.preimage f.continuous) ((convex_Ioi (𝕜 := ℝ) _).linear_preimage f.toLinearMap)
      (fun x hx => hneg.trans_le (hf _ (subset_closure hx)))
    exact lt_irrefl _ hs
end Space

variable {Y R : Type*} [MeasurableSpace Y] {P : Set (ProbabilityMeasure Y)}

/-- The transfer map is linear in the test array. -/
def evaluate (Γ : P → R) (e : Pair Γ) : (R → Tests P) →ₗ[ℝ] ℝ :=
  (expect e.val.1).comp (LinearMap.proj (Γ e.val.2)) -
  (expect e.val.1).comp (LinearMap.proj (Γ e.val.1))

theorem read_transfer (Γ : P → R) (f : ((R → Tests P) → ℝ) →L[ℝ] ℝ) :
    ∃ g, ∀ e, f (weakDrift Γ e) = weakDrift Γ e g := by
  let π (i : R → Tests P) := (LinearMap.proj i : ((R → Tests P) → ℝ) →ₗ[ℝ] ℝ)
  have hf : f.toLinearMap ∈ Submodule.span ℝ (range π) :=
    (LinearMap.mem_span_iff_continuous _).mpr f.continuous
  change ∃ g, ∀ e, f.toLinearMap (weakDrift Γ e) = evaluate Γ e g
  generalize f.toLinearMap = φ at hf ⊢
  induction hf using Submodule.span_induction with
  | mem _ h => obtain ⟨g,rfl⟩ := h; exact ⟨g,fun _ => rfl⟩
  | zero => exact ⟨0,fun e => (map_zero (evaluate Γ e)).symm⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    exact ⟨a+b,fun e => by rw [LinearMap.add_apply,ha,hb,map_add]⟩
  | smul c _ _ ha =>
    obtain ⟨a,ha⟩ := ha
    exact ⟨c • a,fun e => by rw [LinearMap.smul_apply,ha,map_smul]⟩

/-- **Universal cancellation.** Use the product topology against the actual measurable
sections integrable throughout the family. The convex hull operation is canonical. -/
theorem universal (Γ : P → R) : Elicitable Γ ↔ 0 ∉ openHull (range (weakDrift Γ)) := by
  rw [openHull_iff]
  constructor
  · rintro ⟨L,hL⟩
    let g (r : R) : Tests P := ⟨L r,hL.1 r⟩
    exact ⟨ContinuousLinearMap.proj g,fun e => sub_pos.mpr
      ((elicits_iff_transfers Γ g).mp hL ⟨_,_,_,rfl,e.property⟩)⟩
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg⟩ := read_transfer Γ f
    apply extend_active Γ g
    intro p q ne
    let e : Pair Γ := ⟨(p,q),ne⟩
    exact sub_pos.mp ((hf e).trans_eq (hg e))

/-- Countable subsystems use their own common tests. Enlarging the family can shrink
that space, so simply deleting vectors from the full-family ambient space is unsound. -/
def localCancellation (Γ : P → R) : Prop := ∃ Q : Set (ProbabilityMeasure Y),
  ∃ sub : Q ⊆ P, Q.Countable ∧ ∃ e, -weakDrift (restrict Γ sub) e ∈
    openHull (PointedCone.hull ℝ (range (weakDrift (restrict Γ sub))) : Set _)

theorem countable_iff (Γ : P → R) : AllCountable Γ ↔ ¬ localCancellation Γ := by
  constructor
  · rintro h ⟨Q,sub,hc,e,he⟩
    exact (h Q sub hc).irreversible e ((reverse_iff _ e).mpr he)
  · intro h Q sub hc
    have := hc.to_subtype
    exact (countable_laws _).mpr fun e he => h ⟨Q,sub,hc,e,(reverse_iff _ e).mp he⟩

/-- The gap between countable and global cancellation, with no mention of losses. -/
theorem countable_determination (Γ : P → R) : (AllCountable Γ → Elicitable Γ) ↔
    (0 ∈ openHull (range (weakDrift Γ)) → localCancellation Γ) := by
  rw [countable_iff,universal]
  exact not_imp_not

end Universal
