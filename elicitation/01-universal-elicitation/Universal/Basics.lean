import Continuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise exposure, restrictions, and affine charts
The negative side of cancellation is local to a single transfer. This file works with
actual outcome functions, including on law subfamilies with larger spaces of integrable tests.
-/
noncomputable section
open Set MeasureTheory Elicitation
open scoped Classical

namespace Universal

variable {Y R : Type*} [MeasurableSpace Y] {P Q : Set (ProbabilityMeasure Y)}

def Exposed (Γ : P → R) : Prop :=
  ∀ p q : P, Γ p ≠ Γ q → ∃ g : R → Tests P,
    (∀ a b : P, expect a (g (Γ a)) ≤ expect a (g (Γ b))) ∧
    expect p (g (Γ p)) < expect p (g (Γ q))

theorem no_reverse_iff (Γ : P → R) : Irreversible (weakDrift Γ) ↔ Exposed Γ := by
  constructor
  · intro h p q hpq
    let e : Pair Γ := ⟨(p,q), hpq⟩
    obtain ⟨g, hg, hp⟩ := expose e (h e)
    exact ⟨g, weak_expect hg, sub_pos.mp hp⟩
  · intro h e he
    obtain ⟨g, hg, hp⟩ := h e.val.1 e.val.2 e.property
    let f : ((R → Tests P) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj g
    have hs : (PointedCone.hull ℝ (range (weakDrift Γ)) : Set ((R → Tests P) → ℝ)) ⊆
        {x | 0 ≤ f x} := by
      intro x hx
      obtain ⟨a, ha, hpos, rfl⟩ := PointedCone.mem_hull_set.mp hx
      change 0 ≤ f _
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_nonneg fun y hy => ?_
      obtain ⟨j, rfl⟩ := ha hy
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg (hpos _) (sub_nonneg.mpr (hg _ _))
    have hn : 0 ≤ f (-weakDrift Γ e) :=
      closure_minimal hs (isClosed_le continuous_const f.continuous) he
    rw [map_neg, neg_nonneg] at hn
    exact (sub_pos.mpr hp).not_ge hn

/-- Forget laws without changing the report alphabet. -/
def restrict (Γ : P → R) (h : Q ⊆ P) (q : Q) : R := Γ (Set.inclusion h q)

def AllCountable (Γ : P → R) : Prop :=
  ∀ Q : Set (ProbabilityMeasure Y), ∀ h : Q ⊆ P, Q.Countable → Elicitable (restrict Γ h)

theorem Exposed.restrict {Γ : P → R} (h : Exposed Γ) (sub : Q ⊆ P) :
    Exposed (Universal.restrict Γ sub) := by
  intro p q ne
  obtain ⟨g, hg, hlt⟩ := h (Set.inclusion sub p) (Set.inclusion sub q) ne
  exact ⟨fun r => ⟨(g r).val, (g r).property.1,
    fun u => (g r).property.2 (Set.inclusion sub u)⟩,
    fun a b => hg (Set.inclusion sub a) (Set.inclusion sub b), hlt⟩

theorem allCountable_of_irreversible {Γ : P → R} (h : Irreversible (weakDrift Γ)) :
    AllCountable Γ := by
  intro Q sub hc
  have := hc.to_subtype
  exact (countable_laws _).mpr ((no_reverse_iff _).mpr (((no_reverse_iff Γ).mp h).restrict sub))

section Affine

variable {E X : Type*} [AddCommGroup E] [Module ℝ E]

abbrev Row (E : Type*) [AddCommGroup E] [Module ℝ E] := E →ᵃ[ℝ] ℝ

/-- Scores are maximized; uniqueness is against the other occupied reports. -/
def Priced (x : X → E) (Γ : X → R) : Prop :=
  ∃ f : R → Row E, ∀ p q, Γ p ≠ Γ q → f (Γ q) (x p) < f (Γ p) (x p)

def LocalPrice (x : X → E) (Γ : X → R) : Prop :=
  ∀ p q, Γ p ≠ Γ q → ∃ f : R → Row E,
    (∀ a b, f (Γ b) (x a) ≤ f (Γ a) (x a)) ∧ f (Γ q) (x p) < f (Γ p) (x p)

/-- An exact affine presentation, without choosing a field of report slopes. -/
structure Chart (P : Set (ProbabilityMeasure Y)) (E : Type*) [AddCommGroup E] [Module ℝ E] where
  x : P → E
  read : ∀ g : Tests P, ∃ a : Row E, ∀ p, a (x p) = expect p g
  realize : ∀ a : Row E, ∃ g : Tests P, ∀ p, expect p g = a (x p)

namespace Chart

variable (c : Chart P E) (Γ : P → R)

theorem elicitable_iff : Elicitable Γ ↔ Priced c.x Γ := by
  constructor
  · rintro ⟨L,hL⟩
    let g (r : R) : Tests P := ⟨L r, hL.1 r⟩
    choose f hf using fun r => c.read (g r)
    refine ⟨fun r => -f r, fun p q ne => ?_⟩
    change -(f (Γ q) (c.x p)) < -(f (Γ p) (c.x p))
    rw [hf, hf, neg_lt_neg_iff]
    exact (elicits_iff_transfers Γ g).mp hL ⟨_, _, _, rfl, ne⟩
  · rintro ⟨f,hf⟩
    choose g hg using fun r => c.realize (-f r)
    apply extend_active Γ g
    intro p q ne
    rw [hg, hg]
    exact neg_lt_neg (hf p q ne)

theorem cancellation_iff : Irreversible (weakDrift Γ) ↔ LocalPrice c.x Γ := by
  rw [no_reverse_iff]
  constructor
  · intro h p q ne
    obtain ⟨g, hg, hp⟩ := h p q ne
    choose f hf using fun r => c.read (g r)
    refine ⟨fun r => -f r, fun a b => ?_, ?_⟩
    · apply neg_le_neg
      rw [hf, hf]
      exact hg _ _
    · apply neg_lt_neg
      rw [hf, hf]
      exact hp
  · intro h p q ne
    obtain ⟨f, hf, hp⟩ := h p q ne
    choose g hg using fun r => c.realize (-f r)
    refine ⟨g, fun a b => ?_, ?_⟩
    · rw [hg, hg]
      exact neg_le_neg (hf _ _)
    · rw [hg, hg]
      exact neg_lt_neg hp

end Chart

end Affine

/-- Every affine row in a finite list of expectations is itself an expectation. -/
theorem realize_moments {ι : Type*} [Fintype ι] (h : ι → Tests P) (a : Row (ι → ℝ)) :
    ∃ g : Tests P, ∀ p, expect p g = a (fun i => expect p (h i)) := by
  let c : Tests P := ⟨fun _ => a 0,measurable_const,fun _ => integrable_const _⟩
  let w (i : ι) := a.linear (Pi.single i 1)
  refine ⟨c + ∑ i, w i • h i,fun p => ?_⟩
  have hc : expect p c = a 0 := by
    change (∫ _ : Y, a 0 ∂p.val.toMeasure) = _
    rw [integral_const,probReal_univ,one_smul]
  let v (i : ι) := expect p (h i)
  have hid : ∑ i, v i • (Pi.single i 1 : ι → ℝ) = v := by
    simpa only [← Pi.single_smul,smul_eq_mul,mul_one] using Finset.univ_sum_single v
  have ha := a.linearMap_vsub v 0
  rw [vsub_eq_sub,vsub_eq_sub,sub_zero] at ha
  rw [map_add,hc,map_sum]
  have hh : a.linear v = ∑ i, w i * expect p (h i) := by
    calc
      _ = a.linear (∑ i, v i • (Pi.single i 1 : ι → ℝ)) := congrArg a.linear hid.symm
      _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  simp only [map_smul,smul_eq_mul]
  rw [← hh,ha,add_sub_cancel]


end Universal
