import Mathlib

/-!
Core definitions for Scott Garrabrant's Converse Lawvere Problem in `Top`, matching the
mathematical formulation of Garrabrant (2017) and the Lean 4 target predicates of
`harfe/ai-safety-math-lean4`, together with a self-contained proof of the one-dimensional
fixed-point property on `[0, 1]` via the intermediate value theorem.
-/

namespace ConverseLawvere

open Topology unitInterval

section CoreDefinitions

variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D]

/-- Continuity of the diagonal map `x ↦ f x x`. -/
def ContinuousDiag (f : X → X → D) : Prop :=
  Continuous (fun x => f x x)

/-- Joint continuity of `f : X → X → D` as a map `X × X → D`. -/
def JointlyContinuous (f : X → X → D) : Prop :=
  Continuous f.uncurry

/-- Every continuous map `h : C(X, D)` is realized as a row `f x` for some `x : X`. -/
def SurjectivityCondition (f : X → X → D) : Prop :=
  ∀ h : C(X, D), ∃ x : X, f x = h

/-- `D` admits a Lawvere domain `X` with a jointly continuous `f : X × X → D` surjective
onto `C(X, D)`. -/
def HasLawvereDomain (D : Type) [TopologicalSpace D] : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (f : X → X → D),
    JointlyContinuous f ∧ SurjectivityCondition f

/-- Weakened variant requiring only continuity of the diagonal `x ↦ f x x`. -/
def HasLawvereDomainDiag (D : Type) [TopologicalSpace D] : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (f : X → X → D),
    ContinuousDiag f ∧ SurjectivityCondition f

/-- Fixed-point property for continuous self-maps of `D`. -/
def HasFixedPoints (D : Type) [TopologicalSpace D] : Prop :=
  ∀ f : C(D, D), ∃ x : D, f x = x

/-- Scott Garrabrant's Converse Lawvere Problem for the closed unit interval `I = [0, 1]`. -/
def MainConjecture : Prop :=
  HasLawvereDomain unitInterval

end CoreDefinitions

/-- One-dimensional Brouwer fixed-point property on `[0, 1]` via the intermediate value theorem. -/
theorem hasFixedPoints_unitInterval : HasFixedPoints unitInterval := by
  intro f
  let φ : ℝ → ℝ := fun t => (f (Set.projIcc (0 : ℝ) 1 zero_le_one t) : ℝ) - t
  have hφ_cont : Continuous φ :=
    (continuous_subtype_val.comp (f.continuous.comp continuous_projIcc)).sub continuous_id
  have hφ0 : 0 ≤ φ 0 := by
    have hmem : (0 : ℝ) ≤ (f (Set.projIcc (0 : ℝ) 1 zero_le_one 0) : ℝ) := (f _).property.1
    simpa [φ] using hmem
  have hφ1 : φ 1 ≤ 0 := by
    have hmem : (f (Set.projIcc (0 : ℝ) 1 zero_le_one 1) : ℝ) ≤ 1 := (f _).property.2
    simp only [φ]
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0) := ⟨hφ1, hφ0⟩
  obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' zero_le_one hφ_cont.continuousOn h0_mem
  refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
  simp only [φ, hproj, sub_eq_zero] at hφt
  exact hφt

end ConverseLawvere
