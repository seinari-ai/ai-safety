import Approx.Rigidity
import Approx.Width
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# A bridge from flat widths to linear approximation in mean absolute error

A duality argument on the kernel produces a single low-dimensional space
independent of the test row. The entries of the resulting approximant need
not be bounded. This is why the rigidity estimate is in absolute mean.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx

variable {Y I V : Type*} [Fintype Y] [Fintype I] [AddCommGroup V] [Module ℝ V]
    {H : Vector Y →ₗ[ℝ] V} {C M : ℝ}

/-- Extend the error functional without increasing its dual norm. -/
theorem extend_error (hC : 0 ≤ C) (a : Y → ℝ)
    (h : ∀ v : Vector Y, H v = 0 → |∑ y, v y * a y| ≤ C * ‖v‖) :
    ∃ b : Vector Y →ₗ[ℝ] ℝ, (∀ v, H v = 0 → b v = 0) ∧
      ∑ y, |a y - b (Pi.single y 1)| ≤ C := by
  let A : Vector Y →ₗ[ℝ] ℝ := ∑ y, a y • LinearMap.proj y
  have he (v) : A v = ∑ y, v y * a y := by simp [A,LinearMap.sum_apply,mul_comm]
  have atom (y : Y) : A (Pi.single y 1) = a y := by simp [he,Pi.single_apply]
  let f := A.comp H.ker.subtype
  have hf (x : H.ker) : ‖f x‖ ≤ C * ‖x‖ := by
    rw [Real.norm_eq_abs,show f x = A x.val from rfl,he]; exact h _ x.property
  obtain ⟨g,hg,hn⟩ := exists_extension_norm_eq H.ker (f.mkContinuous C hf)
  let G := g.toLinearMap
  refine ⟨A-G,fun v hv => sub_eq_zero.mpr (hg ⟨v,hv⟩).symm,?_⟩
  let z (y : Y) := if 0 ≤ G (Pi.single y 1) then (1:ℝ) else -1
  have hz : ‖z‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro y; unfold z; split <;> simp
  have hab (y : Y) : |a y - (A-G) (Pi.single y 1)| = z y * G (Pi.single y 1) := by
    rw [LinearMap.sub_apply,atom,sub_sub_cancel]
    unfold z; split
    next h => rw [abs_of_nonneg h,one_mul]
    next h => rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  simp_rw [hab,sum_basis]
  have he' := (g.le_opNorm z).trans (mul_le_mul (hn.le.trans (f.mkContinuous_norm_le hC hf))
    hz (norm_nonneg _) hC)
  rw [mul_one,Real.norm_eq_abs] at he'
  exact (le_abs_self _).trans he'

variable [FiniteDimensional ℝ V]

omit [Fintype I] in
/-- Approximation certificate for an arbitrary (not necessarily orthogonal)
family of tests with a common small-width kernel. -/
theorem approx_space (hC : 0 ≤ C) (x : Y → Vector I)
    (h : ∀ v : Vector Y, H v = 0 → ∀ i, |∑ y, v y * x y i| ≤ C * ‖v‖) :
    ∃ (W : Submodule ℝ (Vector I)) (w : Y → Vector I), finrank ℝ W ≤ finrank ℝ V ∧
      (∀ y, w y ∈ W) ∧ ∀ i, (∑ y, |x y i - w y i|) ≤ C := by
  choose b hb he using fun i => extend_error hC (fun y => x y i) (H := H) (fun v hv => h v hv i)
  let B : Vector Y →ₗ[ℝ] Vector I := LinearMap.pi b
  refine ⟨B.range,fun y => B (Pi.single y 1),?_,fun y => LinearMap.mem_range_self _ _,he⟩
  have hker : H.ker ≤ B.ker := by
    intro v hv
    exact LinearMap.mem_ker.mpr (funext fun i => hb i v hv)
  apply le_trans _ H.range.finrank_le
  apply Nat.le_of_add_le_add_right (b := finrank ℝ B.ker)
  rw [B.finrank_range_add_finrank_ker,← H.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left (Submodule.finrank_mono hker) _

theorem barrier [Nonempty Y] {r : ℕ} (hr : 0 < r) (x : Y → Vector I)
    (hx : ∀ y i, |x y i| = 1) (hM : 0 ≤ M) (hm : moments x r M)
    (hd : 0 < finrank ℝ V)
    (h : ∀ v : Vector Y, H v = 0 → ∀ i,
      |∑ y, v y * x y i| ≤ (Fintype.card Y:ℝ)/16 * ‖v‖) :
    (Fintype.card I:ℝ)^r ≤ 8 * Fintype.card I * (128*M*finrank ℝ V)^r := by
  obtain ⟨W,w,he,hw,ha⟩ := approx_space (by positivity) x h
  exact rigidity (by exact_mod_cast hd) (by exact_mod_cast he) hM hx hw hm hr ha

end ConvexReports.Approx
