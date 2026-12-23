import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Powerset

/-! One array of readings must work for many different erasure patterns, each
with its own nuisance-free parameter space. The rows are chosen jointly. -/

namespace WhiteBox
open Module
noncomputable section

variable {E R T : Type} [AddCommGroup E] [Module ℝ E]

/-- A scalar reading, with no restriction to coordinate access. -/
abbrev Row (E : Type) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] ℝ

/-- Any successful null test really pays for every dimension of a subspace. -/
theorem reading_bound (U : Submodule ℝ E) (S : Finset R) (a : R → Row E)
    (h : ∀ x ∈ U, (∀ i ∈ S, a i x = 0) → x = 0) : finrank ℝ U ≤ S.card := by
  let L : U →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun i : S => (a i).domRestrict U
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (h x x.property fun i hi => congrFun hx ⟨i, hi⟩)
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

variable [FiniteDimensional ℝ E]

/-- Choose a hyperplane which cuts *every* positive-dimensional residual strictly.
Pick one nonzero vector per nontrivial space and avoid the finite union of its
annihilators in the dual. -/
private theorem nextRow [Finite T] (U : T → Submodule ℝ E) :
    ∃ a : Row E, ∀ t, U t ≠ ⊥ → finrank ℝ ↥(U t ⊓ a.ker) < finrank ℝ (U t) := by
  classical
  let I := {t : T // U t ≠ ⊥}
  have hn (t : I) := Submodule.exists_mem_ne_zero_of_ne_bot t.property
  choose v hv hv0 using hn
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  obtain ⟨a, ha⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) v hv0
  refine ⟨a, fun t ht => Submodule.finrank_lt_finrank_of_lt ?_⟩
  refine lt_of_le_of_ne inf_le_left fun he => ?_
  let i : I := ⟨t,ht⟩
  have hmem : v i ∈ U t ⊓ a.ker := he.symm ▸ (show v i ∈ U t from hv i)
  exact ha i hmem.2

/-- Simultaneous erasure design. Test `t` sees the rows in `sees t` and needs to
separate zero on `U t`. The algorithm takes rows one at a time, intersects each
participating residual with the new kernel, and recurses. -/
theorem simultaneous [Finite T] [DecidableEq R] (rows : Finset R)
    (sees : T → Finset R) (U : T → Submodule ℝ E)
    (h : ∀ t, finrank ℝ (U t) ≤ (rows ∩ sees t).card) :
    ∃ a : R → Row E, ∀ t x, x ∈ U t → (∀ i ∈ rows ∩ sees t, a i x = 0) → x = 0 := by
  classical
  induction rows using Finset.induction_on generalizing U with
  | empty =>
    refine ⟨0, fun t x hx _ => ?_⟩
    have hu : U t = ⊥ := Submodule.finrank_eq_zero.mp (by simpa using h t)
    exact (U t).eq_bot_iff.mp hu x hx
  | @insert r rows hr ih =>
    obtain ⟨a, ha⟩ := nextRow U
    let V := fun t => if r ∈ sees t then U t ⊓ a.ker else U t
    have hv (t) : finrank ℝ (V t) ≤ (rows ∩ sees t).card := by
      have ht := h t
      by_cases hi : r ∈ sees t
      · rw [Finset.insert_inter_of_mem hi, Finset.card_insert_of_notMem
          (by exact fun hm => hr (Finset.mem_inter.mp hm).1)] at ht
        rw [show V t = U t ⊓ a.ker from if_pos hi]
        by_cases hz : U t = ⊥
        · rw [hz, bot_inf_eq, Submodule.finrank_eq_zero.mpr rfl]
          exact Nat.zero_le _
        have := ha t hz
        omega
      · rw [Finset.insert_inter_of_notMem hi] at ht
        rw [show V t = U t from if_neg hi]
        exact ht
    obtain ⟨b,hb⟩ := ih V hv
    refine ⟨fun i => if i = r then a else b i, fun t x hx hz => hb t x ?_ ?_⟩
    · dsimp only [V]
      split
      · rename_i hi
        exact ⟨hx, by simpa using hz r (Finset.mem_inter.mpr ⟨Finset.mem_insert_self .., hi⟩)⟩
      · exact hx
    · intro i hi
      obtain ⟨hrow, hsee⟩ := Finset.mem_inter.mp hi
      have hir : i ≠ r := fun he => hr (he ▸ hrow)
      simpa only [if_neg hir] using hz i (Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem hrow, hsee⟩)

/-- The exact cut criterion. No compatibility conditions between tests are needed. -/
theorem simultaneous_iff [Finite T] [Fintype R]
    (sees : T → Finset R) (U : T → Submodule ℝ E) :
    (∃ a : R → Row E, ∀ t x, x ∈ U t → (∀ i ∈ sees t, a i x = 0) → x = 0) ↔
      ∀ t, finrank ℝ (U t) ≤ (sees t).card := by
  classical
  constructor
  · rintro ⟨a, ha⟩ t
    exact reading_bound _ _ a (ha t)
  · intro h
    simpa using simultaneous Finset.univ sees U (by simpa using h)

end
end WhiteBox
