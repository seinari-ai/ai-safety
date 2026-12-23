import SmoothRates.Tangent
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.Strong

/-!
# Two-sided quadratic supports

Our parameters are the coefficients of squared norms, not of half-squares.
The report norm here may be any finite-dimensional norm.
-/

noncomputable section
open Set Module ConvexReports
namespace SmoothRates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {m M : ℝ}

/-- A single affine jet at each site, between two quadratic bounds. -/
def Window (m M : ℝ) (f : E → ℝ) := ∀ x, ∃ g : Dual ℝ E, ∀ z,
  m * ‖z-x‖^2 ≤ f z - f x - g (z-x) ∧ f z - f x - g (z-x) ≤ M * ‖z-x‖^2

def Smooth (M : ℝ) (f : E → ℝ) := Differentiable ℝ f ∧
  ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ M * ‖x-y‖

theorem of_tangents (h : ∀ x, ∃ g : Dual ℝ E, ∀ z, 0 ≤ f z - f x - g (z-x)) :
    ConvexOn ℝ univ f := by
  refine ⟨convex_univ,fun x _ y _ a b ha hb hab => ?_⟩
  let z := a • x + b • y
  obtain ⟨g,hg⟩ := h z
  have e : a * g (x-z) + b * g (y-z) = 0 := by
    rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add,
      smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul,show a • x + b • y = z from rfl,
      sub_self,map_zero]
  change f z ≤ a * f x + b * f y
  linarith [mul_nonneg ha (hg x),mul_nonneg hb (hg y),congrArg (· * f z) hab]

theorem Window.convex (h : Window m M f) (hm : 0 ≤ m) : ConvexOn ℝ univ f := by
  apply of_tangents
  intro x
  obtain ⟨g,hg⟩ := h x
  exact ⟨g,fun z => (mul_nonneg hm (sq_nonneg _)).trans (hg z).1⟩

variable [FiniteDimensional ℝ E]

theorem jet_deriv {x : E} {g : Dual ℝ E} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hg : ∀ z, m * ‖z-x‖^2 ≤ f z - f x - g (z-x) ∧
      f z - f x - g (z-x) ≤ M * ‖z-x‖^2) :
    HasFDerivAt f (LinearMap.toContinuousLinearMap g) x := by
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨c / (M+1),by positivity,fun z hz => ?_⟩
  change ‖f z - f x - g (z-x)‖ ≤ c * ‖z-x‖
  rw [Real.norm_eq_abs,abs_of_nonneg ((mul_nonneg hm (sq_nonneg _)).trans (hg z).1)]
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hz
  have he : M * ‖z-x‖ ≤ c := by linarith [norm_nonneg (z-x)]
  exact (hg z).2.trans (by rw [sq,← mul_assoc]; gcongr)

theorem Window.canonical (h : Window m M f) (hm : 0 ≤ m) (hM : 0 ≤ M) (x : E) :
    DifferentiableAt ℝ f x ∧ ∀ z,
    m * ‖z-x‖^2 ≤ f z - f x - fderiv ℝ f x (z-x) ∧
    f z - f x - fderiv ℝ f x (z-x) ≤ M * ‖z-x‖^2 := by
  obtain ⟨g,hg⟩ := h x
  have hd := jet_deriv hm hM hg
  exact ⟨hd.differentiableAt,by rw [hd.fderiv]; exact hg⟩

/-- A global derivative bound, including at transitions between active pieces. -/
theorem Window.smooth (h : Window m M f) (hm : 0 ≤ m) (hM : 0 ≤ M) : Smooth (2*M) f := by
  have hd := h.canonical hm hM
  refine ⟨fun x => (hd x).1,fun x y => ?_⟩
  by_cases hxy : x = y
  · simp [hxy]
  let k := fderiv ℝ f x - fderiv ℝ f y
  have aux (v : E) : k v ≤ M * ‖x-y‖^2 + M * ‖v‖^2 := by
    have ha := (mul_nonneg hm (sq_nonneg _)).trans ((hd x).2 (y+v)).1
    have hb := ((hd y).2 (y+v)).2
    rw [add_sub_cancel_left] at hb
    rw [add_sub_right_comm, map_add] at ha
    have hc := ((hd x).2 y).2
    rw [norm_sub_rev] at hc
    change fderiv ℝ f x v - fderiv ℝ f y v ≤ _
    linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let r := ‖x-y‖ / ‖v‖
  have hp : 0 < r := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (norm_pos_iff.mpr hv)
  have he : r * ‖v‖ = ‖x-y‖ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
  have ha := aux (r • v)
  have hb := aux (-(r • v))
  rw [map_neg,norm_neg] at hb
  rw [map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hp,he] at ha hb
  change ‖k v‖ ≤ _
  rw [Real.norm_eq_abs,← mul_le_mul_iff_right₀ hp,← abs_of_pos hp,← abs_mul,abs_le]
  rw [abs_of_pos hp, mul_left_comm, he]
  constructor <;> linarith

/-- Tangency for finite convex functions at differentiability points. -/
theorem support_deriv (hc : ConvexOn ℝ univ f) {x : E} (hd : DifferentiableAt ℝ f x) (z : E) :
    0 ≤ f z - f x - fderiv ℝ f x (z-x) := by
  obtain ⟨g,b,hg,he⟩ := outcome_support hc x
  let k := LinearMap.toContinuousLinearMap g
  have hl : IsMinOn (f - ⇑k) univ x := by
    intro u _
    change f x - g x ≤ f u - g u
    linarith [hg u]
  have h := (hl.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
    (hd.hasFDerivAt.sub k.hasFDerivAt)
  rw [sub_eq_zero.mp h, map_sub]
  change 0 ≤ f z - f x - (g z - g x)
  linarith [hg z]

/-- Converse with the same dimension. -/
theorem Smooth.window (h : Smooth M f) (hc : ConvexOn ℝ univ f) : Window 0 M f := by
  refine fun x => ⟨(fderiv ℝ f x).toLinearMap,fun z => ?_⟩
  rw [zero_mul]
  refine ⟨support_deriv hc (h.1 x) z,?_⟩
  have hu := ContinuousLinearMap.le_of_opNorm_le _ (h.2 z x) (z-x)
  rw [Real.norm_eq_abs,sub_apply] at hu
  have he := support_deriv hc (h.1 z) x
  rw [← neg_sub z x, map_neg] at he
  change f z - f x - fderiv ℝ f x (z-x) ≤ _
  linarith [(abs_le.mp hu).2]

end SmoothRates
