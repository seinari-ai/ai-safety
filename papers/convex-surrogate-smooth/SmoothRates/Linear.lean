import SmoothRates.Scalar

/-!
# A smooth upper bound in the optimal linear-transfer dimension

The single-question margin loss has a linear interval and quadratic tails.
The link reads the signs, with a fixed decision on zero.
-/

noncomputable section
open Set Module ConvexReports
namespace SmoothRates

def tail (u : ℝ) := (max u 0)^2

theorem tail_jet (x z : ℝ) : 0 ≤ tail z - tail x - 2 * max x 0 * (z-x) ∧
    tail z - tail x - 2 * max x 0 * (z-x) ≤ (z-x)^2 := by
  unfold tail
  rcases le_total x 0 with hx|hx <;> rcases le_total z 0 with hz|hz <;>
    simp only [max_eq_left hx,max_eq_right hx,max_eq_left hz,max_eq_right hz] <;>
    constructor <;> nlinarith [sq_nonneg (z-x)]

def wall (u : ℝ) := 2 + tail (u-1) + tail (-u-1)
def slope (u : ℝ) := 2 * max (u-1) 0 - 2 * max (-u-1) 0

theorem wall_jet (x z : ℝ) : 0 ≤ wall z - wall x - slope x * (z-x) ∧
    wall z - wall x - slope x * (z-x) ≤ 2 * (z-x)^2 := by
  obtain ⟨h₁,h₂⟩ := tail_jet (x-1) (z-1)
  obtain ⟨h₃,h₄⟩ := tail_jet (-x-1) (-z-1)
  unfold wall slope
  constructor <;> linarith

theorem wall_floor (u : ℝ) : 2 ≤ wall u := by
  unfold wall tail; linarith [sq_nonneg (max (u-1) 0),sq_nonneg (max (-u-1) 0)]

theorem wall_large (u : ℝ) : |u| ≤ wall u := by
  have bound (v : ℝ) : v ≤ 2 + tail (v-1) := by
    unfold tail
    linarith [le_max_left (v-1) 0,sq_nonneg (max (v-1) 0 - 1/2)]
  have hn (v : ℝ) : 0 ≤ tail v := sq_nonneg _
  rw [abs_le]; unfold wall
  constructor <;> linarith [bound u,bound (-u),hn (u-1),hn (-u-1)]

namespace Shells
variable {J : Type*} [Fintype J]

def sign (b : Bool) : ℝ := if b then 1 else -1

def linear (y : Outcome J) (u : Vector J) := wall (u y.1) - sign y.2 * u y.1

omit [Fintype J] in
theorem nonnegative (y : Outcome J) (u : Vector J) : 0 ≤ linear y u := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (wall_large (u y.1))
  unfold linear sign; split <;> linarith

theorem linear_window (y : Outcome J) : Window 0 2 (linear y) := by
  intro x
  refine ⟨(slope (x y.1) - sign y.2) • LinearMap.proj y.1,fun z => ?_⟩
  obtain ⟨hl,hh⟩ := wall_jet (x y.1) (z y.1)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (z-x) y.1) 2
  simp only [Pi.sub_apply,Real.norm_eq_abs,sq_abs] at h
  simp only [linear,LinearMap.smul_apply,LinearMap.proj_apply,Pi.sub_apply,smul_eq_mul]
  constructor <;> linarith

theorem linear_smooth (y : Outcome J) :
    Smooth 4 (linear y) ∧ ConvexOn ℝ univ (linear y) := by
  have hw := linear_window y
  exact ⟨by convert hw.smooth le_rfl (by norm_num) using 1; norm_num,hw.convex le_rfl⟩

def bill (s r : ℝ) := 2 * (wall r - s*r)

theorem linear_risk (x u : Vector J) :
    risk linear (weights x) u = ∑ i, bill (x i) (u i) := by
  rw [risk,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,yes,no]
  simp [linear,bill,sign]; ring

theorem improve (s r : ℝ) :
    ∃ v, bill s v + 2 * (if bit r = bit s then 0 else |s|) ≤ bill s r := by
  by_cases he : bit r = bit s
  · exact ⟨r,by simp [he]⟩
  rw [if_neg he]
  by_cases hs : 0 < s
  · have hr : r ≤ 0 := le_of_not_gt fun hh => he (by simp [bit,hs,hh])
    refine ⟨1,?_⟩
    have hw : wall 1 = 2 := by norm_num [wall,tail]
    rw [bill,bill,hw,abs_of_pos hs]
    linarith [wall_floor r,mul_nonpos_of_nonneg_of_nonpos hs.le hr]
  · have hr : 0 < r := by_contra fun hh => he (by simp [bit,hs,hh])
    refine ⟨-1,?_⟩
    have hw : wall (-1) = 2 := by norm_num [wall,tail]
    rw [bill,bill,hw,abs_of_nonpos (le_of_not_gt hs)]
    linarith [wall_floor r,mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hs) hr.le]

theorem linear_rate (j : J) : Transfer (P (j := j)) gap linear answers 2 := by
  refine ⟨by norm_num,fun d => ⟨0,?_⟩,fun d b hb u => ?_⟩
  · rintro _ ⟨u,rfl⟩
    exact Finset.sum_nonneg fun y _ => mul_nonneg (full_support d y).le (nonnegative y u)
  choose v hv using fun i => improve (d.bias i) (u i)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← linear_risk,← linear_risk] at h
  exact (add_le_add_left (hb v) _).trans h

end Shells
end SmoothRates
