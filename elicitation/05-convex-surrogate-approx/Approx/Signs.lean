import Approx.Topology
import Mathlib.RingTheory.Polynomial.Basic

/-! # A large subspace with many strictly positive coordinates

Orthogonality to degrees 0 through 2k−2 forces both signs to occur at
least k times. A polynomial vanishing exactly on the positive support
would otherwise have strictly negative pairing.
-/

noncomputable section
open Finset Module Polynomial
open scoped Classical
namespace ConvexReports.Approx.Signs
open Targets Targets.Sphere

variable {Y : Type*} [Fintype Y] {k : ℕ}

def loc (i : Y) : ℝ := Bands.code i

theorem distinct : Function.Injective (loc (Y := Y)) :=
  Nat.cast_injective.comp Bands.code_inj

abbrev Space (k : ℕ) := degreeLT ℝ (2*k+1)

def study (Y : Type*) [Fintype Y] (k : ℕ) : Vector Y →ₗ[ℝ] Dual ℝ (Space k) :=
  ∑ i : Y, (LinearMap.proj i).smulRight
    (((aeval (loc i) : Polynomial ℝ →ₐ[ℝ] ℝ).toLinearMap).domRestrict (Space k))

abbrev Plane (Y : Type*) [Fintype Y] (k : ℕ) := (study Y k).ker

theorem price (Y : Type*) [Fintype Y] (k : ℕ) :
    Fintype.card Y ≤ finrank ℝ (Plane Y k) + (2*k+1) := by
  let _ : FiniteDimensional ℝ (Space k) := Module.Finite.equiv (degreeLTEquiv ℝ (2*k+1)).symm
  have hh := (study Y k).range.finrank_le
  have he := (study Y k).finrank_range_add_finrank_ker
  rw [Subspace.dual_finrank_eq,(degreeLTEquiv ℝ (2*k+1)).finrank_eq,finrank_pi,Fintype.card_fin] at hh
  rw [finrank_pi] at he
  unfold Plane; omega

theorem annihilates (x : Plane Y k) (p : Polynomial ℝ) (hp : p.natDegree ≤ 2*k) :
    ∑ i, x.val i * aeval (loc i) p = (0:ℝ) := by
  have hp' : p ∈ Space k := mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)))
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) ⟨p,hp'⟩
  simpa [study,LinearMap.sum_apply] using h

def positive (x : Vector Y) := univ.filter (fun i => 0 < x i)

theorem many (x : Shell (Plane Y k)) : k+1 ≤ #(positive x.val.val) := by
  let v := x.val.val
  let U := positive v
  have hz : ∑ i, v i = 0 := by simpa [v] using annihilates x.val 1 (by simp)
  have hn : v ≠ 0 := by
    intro he
    have hh : x.val = 0 := Subtype.ext he
    have hh' := mem_sphere_zero_iff_norm.mp x.property
    simp [hh] at hh'
  obtain ⟨j,hj⟩ := Bands.upward (neg_ne_zero.mpr hn) (by simp [hz])
  have hj' : v j < 0 := neg_pos.mp hj
  by_contra! h
  have hs : #U ≤ k := Nat.le_of_lt_succ h
  let P := ∏ i ∈ U, (Polynomial.X - C (loc i))^2
  have hd : P.natDegree ≤ 2*k := by
    apply (natDegree_prod_le _ _).trans
    simpa [natDegree_pow,natDegree_X_sub_C,mul_comm] using Nat.mul_le_mul_left 2 hs
  have hf (a : Y) : aeval (loc a) P = ∏ i ∈ U, (loc a-loc i)^2 := by
    simp [P,map_prod]
  have ha (a : Y) (_ : a ∈ univ) : v a * aeval (loc a) P ≤ 0 := by
    rw [hf]
    rcases le_or_gt (v a) 0 with hu|hu
    · exact mul_nonpos_of_nonpos_of_nonneg hu (prod_nonneg (fun _ _ => sq_nonneg _))
    rw [prod_eq_zero (show a ∈ U from mem_filter.mpr ⟨mem_univ _,hu⟩) (by simp),mul_zero]
  have hneg : v j * aeval (loc j) P < 0 := by
    rw [hf]
    apply mul_neg_of_neg_of_pos hj'
    apply prod_pos
    intro i hi
    refine sq_pos_of_ne_zero (sub_ne_zero.mpr (distinct.ne ?_))
    rintro rfl
    exact hj'.not_ge (mem_filter.mp hi).2.le
  exact (sum_neg' ha ⟨j,mem_univ _,hneg⟩).ne (annihilates x.val P hd)

end ConvexReports.Approx.Signs
