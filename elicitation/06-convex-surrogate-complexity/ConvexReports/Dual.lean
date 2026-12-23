import ConvexReports.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Balanced support at a possibly unattained infimum

Separate the diagonal minimization problem after pulling its coordinates apart.
The separating hyperplane gives a linear price for disagreements between copies.
-/

noncomputable section
open Set Module
open scoped Classical

namespace ConvexReports

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A finite convex function bounded from below on a subspace has an affine
minorant reaching the same lower bound there. No minimizer is required. -/
theorem affine_floor {F : X → ℝ} (hf : ConvexOn ℝ univ F) (D : E →ₗ[ℝ] X)
    (b : ℝ) (hb : ∀ u, b ≤ F (D u)) :
    ∃ g : Dual ℝ X, (∀ u, g (D u) = 0) ∧ ∀ x, b + g x ≤ F x := by
  let U : Set (X × ℝ) := {z | ∃ u, F (z.1 + D u) < z.2}
  have ho : IsOpen U := by
    have hF : Continuous F := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
    unfold U
    rw [ofPred_exists]
    exact isOpen_iUnion fun u => isOpen_lt (hF.comp (continuous_fst.add continuous_const))
      continuous_snd
  have hc : Convex ℝ U := by
    rintro ⟨x,s⟩ ⟨u,hu⟩ ⟨y,t⟩ ⟨v,hv⟩ a c ha hc hac
    refine ⟨a • u + c • v, ?_⟩
    change F (a • x + c • y + D (a • u + c • v)) < a • s + c • t
    rw [map_add, map_smul, map_smul, add_add_add_comm, ← smul_add, ← smul_add]
    exact (hf.convex_strict_epigraph (x := (x + D u, s)) ⟨mem_univ _, hu⟩
      (y := (y + D v, t)) ⟨mem_univ _, hv⟩ ha hc hac).2
  have hout : ((0,b) : X × ℝ) ∉ U := by
    rintro ⟨u,hu⟩
    exact not_lt.mpr (hb u) (by simpa using hu)
  obtain ⟨f, sep⟩ := geometric_hahn_banach_point_open hc ho hout
  let r := f (0,1)
  let h : Dual ℝ X := f.toLinearMap.comp (LinearMap.inl ℝ X ℝ)
  have eval (x : X) (t : ℝ) : f (x,t) = h x + t * r := by
    rw [show (x,t) = ((x,0) : X × ℝ) + t • (0,1) by simp, map_add, map_smul]
    rfl
  have hr : 0 < r := by
    let t := max (F 0) b + 1
    have ht : max (F 0) b < t := lt_add_one _
    have so := sep (0,t) ⟨0, by simpa using (le_max_left _ _).trans_lt ht⟩
    rw [eval, eval] at so
    by_contra! hn
    exact so.not_ge (add_le_add le_rfl
      (mul_le_mul_of_nonpos_right ((le_max_right _ _).trans ht.le) hn))
  have bound (x : X) (u : E) : b * r ≤ h x + F (x + D u) * r := by
    by_contra! hbad
    have hs := sep (x, (b * r - h x) / r)
      ⟨u, (lt_div_iff₀ hr).mpr (by linarith)⟩
    rw [eval, eval, map_zero, div_mul_cancel₀ _ hr.ne'] at hs
    linarith
  refine ⟨-(r⁻¹ • h), fun u => ?_, fun x => ?_⟩
  · have hzero : h (D u) = 0 := by
      by_contra he
      let t := (b * r - F 0 * r - 1) / h (D u)
      have hh := bound (t • D u) (-(t • u))
      rw [map_neg, D.map_smul, add_neg_cancel, map_smul, smul_eq_mul] at hh
      unfold t at hh
      rw [div_mul_cancel₀ _ he] at hh
      linarith
    simp [hzero]
  · have hx := bound x 0
    rw [map_zero, add_zero] at hx
    simp only [LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    rw [← sub_eq_add_neg, sub_le_comm, le_div_iff₀ hr]
    linarith

variable {Y : Type*} [Fintype Y]

/-- Independent copies of the report, one per outcome. -/
def splitRisk (L : Loss Y E) (p : Vector Y) (x : Y → E) : ℝ := ∑ y, p y * L y (x y)

theorem split_convex {L : Loss Y E} (hL : ConvexLoss L) {p : Vector Y} (hp : ∀ y, 0 ≤ p y) :
    ConvexOn ℝ univ (splitRisk L p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [splitRisk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hi := mul_le_mul_of_nonneg_left
    ((hL i).2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab) (hp i)
  simp only [smul_eq_mul] at hi
  linarith

variable [FiniteDimensional ℝ E]

/-- The dual certificate before splitting its intercept. -/
theorem diagonal_support {L : Loss Y E} (hL : ConvexLoss L) {p : Vector Y}
    (hp : ∀ y, 0 ≤ p y) (b : ℝ) (hb : ∀ u, b ≤ risk L p u) :
    ∃ g : Y → Dual ℝ E, (∑ y, g y) = 0 ∧
      ∀ x : Y → E, b ≤ ∑ y, (p y * L y (x y) - g y (x y)) := by
  let D : E →ₗ[ℝ] (Y → E) := LinearMap.pi fun _ => LinearMap.id
  obtain ⟨f, hf, hx⟩ := affine_floor (split_convex hL hp) D b hb
  let g (y : Y) : Dual ℝ E := f.comp (LinearMap.single ℝ (fun _ : Y => E) y)
  have eval (x : Y → E) : (∑ y, g y (x y)) = f x := by
    change (∑ y, f (Pi.single y (x y))) = f x
    rw [← map_sum, Finset.univ_sum_single]
  refine ⟨g, ?_, fun x => ?_⟩
  · ext u
    rw [LinearMap.sum_apply]
    exact (eval (D u)).trans (hf u)
  · rw [Finset.sum_sub_distrib, eval, le_sub_iff_add_le]
    exact hx x

end ConvexReports
