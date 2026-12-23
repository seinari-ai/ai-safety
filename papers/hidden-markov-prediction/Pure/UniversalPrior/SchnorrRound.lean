import Pure.UniversalPrior.SchnorrSlot
import Pure.UniversalPrior.SchnorrBridge
import Pure.UniversalPrior.WeakPositive

/-! Permanent trials with a fixed mask of lower-priority chunks. A late
higher-priority installation must preserve every earlier active domain. -/
namespace UniversalPrior.Weak
open Filter
abbrev Program := (ℕ × ℕ) × ℕ → Option (List Word)

def Programs (a : Program) := ∀ f : ℕ → List Word, Oracle.Computes f → ∀ N : ℕ,
  ∃ j ≥ N, ∀ x, ∀ᶠ t in atTop, a ((j,x),t) = some (f x)

def prec (i : ℕ) (v : Round) (j : ℕ) := 2^(depth i v j + span i + 5)

def answer (a : Program) (i : ℕ) (v : Round) (j : ℕ) (l : List Word) :=
  ∀ᶠ t in atTop, a ((j,prec i v j),t) = some l

def domain (h : Mask) := cyl h.1 \ masked h

open MeasureTheory in
/-- The extra row condition can be arbitrary: on one finite level, a
long enough cylinder fixes its truth and all entries of the mask. -/
theorem domain_cylinder (ν : Measure Path) [IsProbabilityMeasure ν] {P : Set Path} {h : Mask}
    {good : Word → Prop} (hp : 0 < ν.real ((P ∩ domain h) ∩ {α | good (pref α h.2.1)})) :
    ∃ x, 0 < ν.real (P ∩ cyl x) ∧ cyl x ⊆ domain h ∩ {α | good (pref α h.2.1)} := by
  let D := domain h ∩ {α | good (pref α h.2.1)}
  by_contra! bad
  have zero : ν (⋃ x : {x : Word // cyl x ⊆ D}, P ∩ cyl x.val) = 0 :=
    measure_iUnion_null_iff.mpr fun x => (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (le_antisymm (le_of_not_gt fun ht => bad _ ht x.property) measureReal_nonneg)
  have sub : (P ∩ domain h) ∩ {α | good (pref α h.2.1)} ⊆ ⋃ x : {x : Word // cyl x ⊆ D}, P ∩ cyl x.val := by
    rintro α ⟨⟨ha,hd⟩,hg⟩
    let x := pref α (h.2.1 + h.1.length + (h.2.2.map List.length).sum)
    have hx : α ∈ cyl x := by simp [cyl,x,pref]; funext i; rfl
    have len : x.length = h.2.1 + h.1.length + (h.2.2.map List.length).sum := List.length_ofFn
    refine Set.mem_iUnion.mpr ⟨⟨x,fun β hb => ?_⟩,ha,hx⟩
    refine ⟨⟨sub_cyl (common_cyl_prefix hd.1 hx (by omega)) hb,?_⟩,?_⟩
    · rintro ⟨y,hy,he⟩
      have : y.length ≤ (h.2.2.map List.length).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨y,hy,rfl⟩)
      exact hd.2 ⟨y,hy,sub_cyl (common_cyl_prefix he hb (by omega)) hx⟩
    · have hs : α ∈ cyl (pref α h.2.1) := by simp [cyl,pref]
      have eq := sub_cyl (common_cyl_prefix hs hx (by simp [pref]; omega)) hb
      change good (pref β h.2.1)
      rw [show pref β h.2.1 = pref α h.2.1 by simpa [cyl,pref] using eq]
      exact hg
  exact hp.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (measure_mono_null sub zero))

end UniversalPrior.Weak
