import SmoothRates.Quotient
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Strict convexity at one extra coordinate

Use the length of (x,t,1) minus t. The additive perturbation goes to zero
as t grows for each fixed x, is strictly convex, and has 1-Lipschitz gradient.
-/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates.Bump
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radius (u : E) := Real.sqrt (1 + ‖u‖^2)

omit [InnerProductSpace ℝ E] in
theorem lower (u : E) : 1 ≤ radius u := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖u‖])

omit [InnerProductSpace ℝ E] in
theorem radius_sq (u : E) : radius u ^ 2 = 1 + ‖u‖^2 := Real.sq_sqrt (by positivity)

theorem tangent {x z : E} (hne : z ≠ x) : 1 + inner ℝ x z < radius x * radius z := by
  have h := real_inner_mul_inner_self_le x z
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  have he : 0 < ‖x-z‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) _
  rw [norm_sub_sq_real] at he
  have hs : (1 + inner ℝ x z)^2 < (radius x * radius z)^2 := by
    rw [mul_pow,radius_sq,radius_sq]; linarith
  have hp := mul_nonneg (zero_le_one.trans (lower x)) (zero_le_one.trans (lower z))
  by_contra! hn
  exact hs.not_ge (pow_le_pow_left₀ hp hn _)

def slope (x : E) := (radius x)⁻¹ • innerₗ E x

theorem identity (x z : E) : radius x * (radius z - radius x - slope x (z-x)) =
    radius x * radius z - 1 - inner ℝ x z := by
  have hp := zero_lt_one.trans_le (lower x)
  rw [slope,LinearMap.smul_apply,smul_eq_mul,innerₗ_apply_apply,inner_sub_right,
    real_inner_self_eq_norm_sq,mul_sub,mul_inv_cancel_left₀ hp.ne',mul_sub]
  linarith [radius_sq x]

theorem positive {x z : E} (hne : z ≠ x) : 0 < radius z - radius x - slope x (z-x) := by
  rw [← mul_pos_iff_of_pos_left (zero_lt_one.trans_le (lower x)),identity]
  linarith [tangent hne]

theorem window : Window 0 (1/2) (radius (E := E)) := by
  intro x
  refine ⟨slope x,fun z => ?_⟩
  by_cases h : z = x
  · simp [h]
  refine ⟨by rw [zero_mul]; exact (positive h).le,?_⟩
  have he := identity x z
  have hm := mul_le_mul_of_nonneg_right (lower x) (positive h).le
  rw [norm_sub_sq_real,real_inner_comm x z]
  linarith [radius_sq x,radius_sq z,sq_nonneg (radius x-radius z)]

theorem strict : StrictConvexOn ℝ univ (radius (E := E)) := by
  refine ⟨convex_univ,fun x _ y _ hxy a b ha hb hab => ?_⟩
  let z := a • x + b • y
  have hn : 0 < a * (radius x - radius z - slope z (x-z)) + b * (radius y - radius z - slope z (y-z)) := by
    by_cases hx : x = z
    · have hl := mul_pos hb (positive (show y ≠ z from fun he => hxy (hx.trans he.symm)))
      simpa only [hx,sub_self,map_zero,mul_zero,zero_add] using hl
    by_cases hy : y = z
    · have hl := mul_pos ha (positive hx)
      simpa only [hy,sub_self,map_zero,mul_zero,add_zero] using hl
    exact add_pos (mul_pos ha (positive hx)) (mul_pos hb (positive hy))
  have e : a * slope z (x-z) + b * slope z (y-z) = 0 := by
    rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add,
      smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul,show a • x + b • y = z from rfl,
      sub_self,map_zero]
  change radius z < a * radius x + b * radius y
  linarith [congrArg (· * radius z) hab]

abbrev Space (E : Type*) := WithLp 2 (E × ℝ)

def bump (u : Space E) := radius u - u.snd

omit [InnerProductSpace ℝ E] in
theorem bump_pos (u : Space E) : 0 < bump u := by
  have he := radius_sq u
  rw [WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs] at he
  rw [bump,sub_pos]
  by_contra! hn
  have h := pow_le_pow_left₀ (zero_le_one.trans (lower u)) hn 2
  linarith [sq_nonneg ‖u.fst‖]

omit [InnerProductSpace ℝ E] in
theorem bump_small (u : E) {ε : ℝ} (he : 0 < ε) : ∃ z : Space E, z.fst = u ∧ bump z < ε := by
  let t := (1 + ‖u‖^2) / ε
  let z : Space E := WithLp.toLp 2 (u,t)
  refine ⟨z,rfl,?_⟩
  change Real.sqrt (1 + ‖z‖^2) - t < ε
  have ht : 0 < t := by unfold t; positivity
  rw [sub_lt_iff_lt_add,(Real.sqrt_lt (by positivity) (by positivity)),WithLp.prod_norm_sq_eq_of_L2,
    Real.norm_eq_abs,sq_abs]
  change 1 + (‖u‖^2 + t^2) < _
  have h : t * ε = 1 + ‖u‖^2 := div_mul_cancel₀ _ he.ne'
  linarith [sq_nonneg ε,sq_nonneg ‖u‖]

theorem bump_window : Window 0 (1/2) (bump (E := E)) := by
  intro x
  obtain ⟨g,hg⟩ := window x
  refine ⟨g - WithLp.sndₗ 2 ℝ E ℝ,fun z => ?_⟩
  rw [LinearMap.sub_apply,map_sub (WithLp.sndₗ 2 ℝ E ℝ),WithLp.sndₗ_apply,WithLp.sndₗ_apply]
  unfold bump; constructor <;> linarith [(hg z).1,(hg z).2]

theorem bump_strict : StrictConvexOn ℝ univ (bump (E := E)) := by
  refine ⟨convex_univ,fun x _ y _ hxy a b ha hb hab => ?_⟩
  have h := strict.2 (mem_univ x) (mem_univ y) hxy ha hb hab
  let k := WithLp.sndₗ 2 ℝ E ℝ
  change radius _ - k (a • x+b • y) < a * (radius x-k x) + b * (radius y-k y)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [smul_eq_mul,smul_eq_mul] at h
  linarith

end SmoothRates.Bump
