import Approx.AllCuts

/-! # The energy of the two rectangle majorants

The increments of k^(1/4) have bounded square sum. Those of k^(3/4)
have square sum of order √n. Both estimates telescope directly.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace ConvexReports.Approx.Arrange

variable {a b : ℝ}

def reserve (k : ℕ) : ℝ := if k = 0 then 0 else 2 - 1/(q k)^2

theorem reserve_le (k : ℕ) : reserve k ≤ 2 := by
  unfold reserve; split
  · norm_num
  exact sub_le_self _ (by positivity)

theorem step_four (k : ℕ) :
    (q (k+1) - q k) * (q (k+1) + q k) * ((q (k+1))^2 + (q k)^2) = 1 := by
  have h := q_four (k+1)
  rw [Nat.cast_add,Nat.cast_one] at h
  linear_combination h - q_four k

theorem step_one (k : ℕ) : reserve k + (q (k+1) - q k)^2 ≤ reserve (k+1) := by
  rcases k.eq_zero_or_pos with hk|hk
  · norm_num [reserve,hk]
  let a := q k
  let b := q (k+1)
  have ha : 0 < a := q_pos hk
  have hb : 0 < b := q_pos (by omega)
  have he : (b-a)*(b+a)*(b^2+a^2) = 1 := step_four k
  have hm : (b-a)*a^2*b^2 ≤ b+a := by
    calc
      _ ≤ (b-a) * (b+a)^2 * (b^2+a^2) := by
        have hab : a ≤ b := q_mono (Nat.le_succ k)
        gcongr <;> linarith [sq_nonneg a]
      _ = _ := by linear_combination (b+a)*he
  simp only [reserve,if_neg hk.ne',if_neg (Nat.succ_ne_zero k)]
  change 2-1/a^2+(b-a)^2 ≤ 2-1/b^2
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ b-a from sub_nonneg.mpr (q_mono (Nat.le_succ k)))]

theorem step_three (k : ℕ) : 4*(q k)^2 + (q (k+1)^3 - q k^3)^2 ≤ 4*(q (k+1))^2 := by
  let a := q k
  let b := q (k+1)
  have ha : 0 ≤ a := q_nonneg _
  have hb : 0 ≤ b := q_nonneg _
  have he : (b-a)*(b+a)*(b^2+a^2) = 1 := step_four k
  have hm : (b^2+b*a+a^2)^2 ≤ 4*(b+a)^2*(b^2+a^2) := by
    linarith only [sq_nonneg (b^2-a^2),show 0 ≤ a*b^3 by positivity,show 0 ≤ b*a^3 by positivity,
      show 0 ≤ a^2*b^2 by positivity,show 0 ≤ a^4 by positivity,show 0 ≤ b^4 by positivity]
  change 4*a^2+(b^3-a^3)^2 ≤ 4*b^2
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (b-a)),
    congrArg (fun x => 4*(b^2-a^2)*x) he]

def price (a b : ℝ) (k : ℕ) := a * q k + b * q k ^ 3

def budget (a b : ℝ) (k : ℕ) := 2*a^2 * reserve k + 2*b^2 * (4*q k ^ 2)

theorem step (a b : ℝ) (k : ℕ) :
    budget a b k + (price a b (k+1) - price a b k)^2 ≤ budget a b (k+1) := by
  unfold price budget
  linarith only [mul_le_mul_of_nonneg_left (step_one k) (sq_nonneg a),
    mul_le_mul_of_nonneg_left (step_three k) (sq_nonneg b),
    sq_nonneg (a*(q (k+1) - q k) - b*(q (k+1)^3 - q k^3))]

theorem budget_le (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    budget a b k ≤ (3*(a+b*q k))^2 := by
  unfold budget
  have := q_nonneg k
  linarith only [mul_le_mul_of_nonneg_left (reserve_le k) (sq_nonneg a),sq_nonneg a,
    show 0 ≤ a*b*q k by positivity,sq_nonneg (b*q k)]

end ConvexReports.Approx.Arrange
