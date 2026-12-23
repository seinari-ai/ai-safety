import Sequential.Linear
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Exact and limiting linear descriptions of the observation kernels

Hahn–Banach converts a small difference on the kernel into a uniformly
accurate linear reconstruction, with the same sup norm bound.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential

variable {Q Y V E A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] {S : Survey V Q Y}
    {ss : List (Slot Q)} {W : Scores V A} {F : V →ₗ[ℝ] E} {ε : ℝ}

theorem lift_kernel {Z : Type} [AddCommGroup Z] [Module ℝ Z] (D : V →ₗ[ℝ] Z)
    (h : ∀ x, F x = 0 → D x = 0) : ∃ G : E →ₗ[ℝ] Z, ∀ x, G (F x) = D x := by
  obtain ⟨U,hU⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨G,hG⟩ := (D.comp U).exists_extend
  refine ⟨G,fun x => ?_⟩
  have hz : F (U (F.rangeRestrict x)) = F x := congrArg Subtype.val
    (LinearMap.congr_fun hU (F.rangeRestrict x))
  have hd := h (U (F.rangeRestrict x) - x) (by rw [map_sub,hz,sub_self])
  rw [map_sub,sub_eq_zero] at hd
  exact (LinearMap.congr_fun hG (F.rangeRestrict x)).trans hd

/-- Homogeneous extension of an error bound on the unit ball. -/
theorem homogeneous (D : V →ₗ[ℝ] E) (h : ∀ x : Ball V, ‖D x.val‖ ≤ ε) (x : V) :
    ‖D x‖ ≤ ε * ‖x‖ := by
  by_cases he : x = 0
  · simp [he]
  have hp := norm_pos_iff.mpr he
  have hh := h ⟨‖x‖⁻¹ • x,by simp [norm_smul,inv_mul_cancel₀ hp.ne']⟩
  rw [map_smul,norm_smul,norm_inv,Real.norm_of_nonneg hp.le] at hh
  rw [mul_comm ε]
  exact (inv_mul_le_iff₀ hp).mp hh

variable [FiniteDimensional ℝ V]

theorem reconstruct (D : V →ₗ[ℝ] ℝ) (he : 0 ≤ ε)
    (h : ∀ x : Ball V, F x.val = 0 → |D x.val| ≤ ε) :
    ∃ G : E →ₗ[ℝ] ℝ, ∀ x : Ball V, |D x.val - G (F x.val)| ≤ ε := by
  let d := D.comp F.ker.subtype
  have hb (x : Ball F.ker) : ‖d x.val‖ ≤ ε := h ⟨x.val,x.property⟩ x.val.property
  have ho : ‖d.toContinuousLinearMap‖ ≤ ε :=
    d.toContinuousLinearMap.opNorm_le_bound he (homogeneous d hb)
  obtain ⟨g,hg,hn⟩ := exists_extension_norm_eq F.ker d.toContinuousLinearMap
  have hz (x) (hx : F x = 0) : (D - g.toLinearMap) x = 0 :=
    sub_eq_zero.mpr (hg ⟨x,hx⟩).symm
  obtain ⟨G,hG⟩ := lift_kernel _ hz
  refine ⟨G,fun x => ?_⟩
  rw [hG,LinearMap.sub_apply,sub_sub_cancel]
  exact (g.le_opNorm x.val).trans ((mul_le_of_le_one_right (norm_nonneg _) x.property).trans
    (hn.le.trans ho))

/-- Approximate recovery of the entire action gap vector in one common chart. -/
theorem gap_chart {F : V →ₗ[ℝ] E} (a : A) (he : 0 ≤ ε)
    (h : ∀ x : Ball V, F x.val = 0 → ∀ i j, W i x.val ≤ W j x.val + ε) :
    ∃ G : E →ₗ[ℝ] Vector A, ∀ (x : Ball V) i,
      |(W i x.val - W a x.val) - G (F x.val) i| ≤ ε := by
  have hl (i : A) (x : Ball V) (hx : F x.val = 0) : |(W i - W a) x.val| ≤ ε := by
    rw [LinearMap.sub_apply,abs_le]
    constructor <;> linarith [h x hx i a,h x hx a i]
  choose g hg using fun i => reconstruct (W i - W a) he (hl i)
  exact ⟨LinearMap.pi g,fun x i => hg i x⟩

/-- The query schedule is fixed at each requested accuracy. -/
theorem approaches_iff_linear (a : A) : Approaches S ss W ↔
    ∀ ε : ℝ, 0 < ε → ∃ F, Reads S ss F ∧ ∃ G : Coord (total ss) →ₗ[ℝ] Vector A,
      ∀ (x : Ball V) i, |(W i x.val - W a x.val) - G (F x.val) i| ≤ ε := by
  constructor
  · intro h ε he
    obtain ⟨F,hF,hh⟩ := h ε he
    exact ⟨F,hF,gap_chart a he.le hh⟩
  · intro h ε he
    obtain ⟨F,hF,G,hh⟩ := h _ (half_pos he)
    refine ⟨F,hF,fun x hx i j => ?_⟩
    have hi := (abs_le.mp (hh x i)).2
    have hj := (abs_le.mp (hh x j)).1
    simp only [hx,map_zero,Pi.zero_apply,sub_zero] at hi hj
    linarith

end Sequential
