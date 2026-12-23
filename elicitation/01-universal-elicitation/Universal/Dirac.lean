import Universal.Space
import Mathlib.Analysis.Real.Cardinality

/-! # The two-report boundary on a nonconvex family of real laws
On point masses, every individual move has a bounded measurable exposing loss.
With countably many occupied reports a strict loss exists precisely when the
label classes in outcome space are measurable.
-/
noncomputable section
open Set Elicitation MeasureTheory TopologicalSpace Cardinal
open scoped Classical Cardinal
namespace Universal.Dirac

variable {Y R : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]

def atom (x : Y) : ProbabilityMeasure Y := ⟨Measure.dirac x, inferInstance⟩

abbrev Laws (Y : Type*) [MeasurableSpace Y] := range (atom (Y := Y))

def point : Y ≃ Laws Y := Equiv.ofInjective atom fun _ _ h =>
  by_contra fun hn => dirac_ne_dirac hn (congrArg ProbabilityMeasure.toMeasure h)

theorem read (x : Y) (g : Tests (Laws Y)) : expect (point x) g = g.val x :=
  integral_dirac _ _

def penalty {S : Set Y} (h : MeasurableSet S) : Tests (Laws Y) :=
  ⟨S.indicator (fun _ => (1 : ℝ)), measurable_const.indicator h, fun p => by
    obtain ⟨x,rfl⟩ := point.surjective p
    exact integrable_dirac enorm_lt_top⟩

theorem all_moves (Γ : Laws Y → R) : Irreversible (weakDrift Γ) := by
  apply (no_reverse_iff Γ).mpr
  intro p q ne
  obtain ⟨x,rfl⟩ := point.surjective p
  let g := fun r => if Γ (point x) = r then (0 : Tests (Laws Y)) else
    penalty (measurableSet_singleton x)
  refine ⟨g,fun a b => ?_,?_⟩
  · obtain ⟨y,rfl⟩ := point.surjective a
    rw [read,read]
    by_cases e : y = x
    · subst y
      by_cases h : Γ (point x) = Γ b <;> simp [g,penalty,h]
    · simp only [g]; split <;> split <;> simp [penalty,e]
  · rw [read,read]
    simp [g,penalty,ne]

theorem sufficient (Γ : Laws Y → R) (h : ∀ r, MeasurableSet {x | Γ (point x) = r}) :
    Elicitable Γ := by
  apply extend_active Γ fun r => penalty (h r).compl
  intro p q ne
  obtain ⟨x,rfl⟩ := point.surjective p
  rw [read,read]
  simp [penalty,ne]

theorem measurable_classes (Γ : Laws Y → R) (hc : (range Γ).Countable) :
    Elicitable Γ ↔ ∀ r, MeasurableSet {x | Γ (point x) = r} := by
  refine ⟨?_, sufficient Γ⟩
  rintro ⟨L,hL⟩ r
  have := hc.to_subtype
  have eq : {x | Γ (point x) = r} = ⋂ s : range Γ, {x | L r x ≤ L s.val x} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter]
    have hh (t) (hn : Γ (point x) ≠ t) : L (Γ (point x)) x < L t x := by
      have hl := (singleton_min_iff _ _).mp (hL.2 (point x)) t hn
      change (∫ y, L _ y ∂Measure.dirac x) < ∫ y, L _ y ∂Measure.dirac x at hl
      simpa only [integral_dirac] using hl
    constructor
    · rintro rfl s
      exact (eq_or_ne (Γ (point x)) s.val).elim (fun e => le_of_eq (by rw [e]))
        fun ne => (hh s.val ne).le
    · exact fun h => by_contra fun hn => (hh r hn).not_ge (h ⟨_,mem_range_self (point x)⟩)
  rw [eq]
  exact MeasurableSet.iInter fun s => measurableSet_le (hL.1 r).1 (hL.1 s.val).1

/-- Borel subsets of the real line are empty or continuous images of Baire space.
A continuous map on Baire space is fixed by a sequence of reals. -/
theorem non_borel : ∃ S : Set ℝ, ¬ MeasurableSet S := by
  by_contra! h
  let C := {f : (ℕ → ℕ) → ℝ // Continuous f}
  let code (f : C) := f.val ∘ denseSeq (ℕ → ℕ)
  have inj : Function.Injective code := fun f g e => Subtype.ext
    ((denseRange_denseSeq _).equalizer f.property g.property e)
  let decode : Option C → Set ℝ
    | none => ∅
    | some f => range f.val
  have surj : Function.Surjective decode := by
    intro S
    have ha := (h S).analyticSet
    rw [AnalyticSet] at ha
    rcases ha with rfl | ⟨f,hf,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some ⟨f,hf⟩,rfl⟩
  have le : #C ≤ 𝔠 := by
    simpa only [← power_def,mk_real,mk_nat,continuum_power_aleph0] using mk_le_of_injective inj
  have contra : #(Set ℝ) ≤ 𝔠 := calc
    _ ≤ #(Option C) := mk_le_of_surjective surj
    _ = #C + 1 := mk_option
    _ ≤ 𝔠 + 1 := add_le_add_left le _
    _ = 𝔠 := add_one_eq aleph0_le_continuum
  rw [mk_set,mk_real] at contra
  exact (Cardinal.cantor _).not_ge contra

/-- Two reports, Borel real outcomes, and all point masses. -/
theorem binary : ∃ Γ : Laws ℝ → Bool, Irreversible (weakDrift Γ) ∧ AllCountable Γ ∧
    ¬ Elicitable Γ := by
  obtain ⟨S,hS⟩ := non_borel
  let Γ : Laws ℝ → Bool := fun p => decide (point.symm p ∈ S)
  refine ⟨Γ,all_moves Γ,allCountable_of_irreversible (all_moves Γ),fun he => hS ?_⟩
  have hc := (measurable_classes Γ (to_countable _)).mp he true
  simpa [Γ] using hc

end Universal.Dirac
