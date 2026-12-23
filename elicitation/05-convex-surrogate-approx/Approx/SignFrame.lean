import Approx.Derivative

/-! # A uniform variance bound for the nonlinear remainder

Apply the contraction to the first derivative. Row and column energies
then pay for the whole discrete Taylor error without a dimension factor.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace ConvexReports.Approx.Ball
open JL Walsh

variable {X : Type*} [DecidableEq X] [Fintype X] {U : Mat X}

def main (U : Mat X) (x : Vector X) (s : Finset X) (i : X) := ∑ j, x j * first U s i j

theorem single (h : Good U) (x : Vector X) (s : Finset X) (i : X) :
    (changeAt (fun t => dot x (rest U t)) i s)^2 ≤ 2 * (main U x s i)^2 +
      8 / 64^4 * (∑ j, (x j)^2 * (U j i)^2) := by
  let a := changeAt (fun t => dot x (rest U t)) i s
  let b := main U x s i
  have he : a - b = ∑ j, x j * (changeAt (fun t => rest U t j) i s - first U s i j) := by
    simp only [a,b,main,changeAt,dot,← sum_sub_distrib,Finset.sum_div]
    exact sum_congr rfl fun _ _ => by ring
  have hh : |a-b| ≤ 2 / 64^2 * (∑ j, |x j| * (U j i)^2) := by
    rw [he,mul_sum]
    apply (abs_sum_le_sum_abs ..).trans
    refine sum_le_sum (fun j _ => ?_)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (remainder U s i j) (abs_nonneg _)).trans_eq (by ring)
  have ht := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow] at ht
  change a^2 ≤ 2*b^2 + _
  linarith only [ht,sq_nonneg (a-2*b),compare_sq h x i]

theorem leading (h : Good U) (x : Vector X) (s : Finset X) :
    (∑ i, (main U x s i)^2) ≤ (∑ j, (x j)^2 * (phase U s j)^2) / 64^2 := by
  let y (j) := x j * slope (phase U s j)
  have he (i : X) : (main U x s i)^2 = (act U y i)^2 / 64^2 := by
    have hh : main U x s i = bit s i * act U y i / 64 := by
      simp only [main,first,y,act,dot,mul_sum,Finset.sum_div]
      exact sum_congr rfl fun j _ => by rw [h.flip j i]; ring
    rw [hh,div_pow,mul_pow,show (bit s i)^2 = 1 by unfold bit; split <;> norm_num,one_mul]
  simp_rw [he,← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (h.action y).trans (sum_le_sum fun j _ => ?_)
  rw [show y j = _ from rfl,mul_pow]
  exact mul_le_mul_of_nonneg_left (slope_le _) (sq_nonneg _)

theorem gradient (h : Good U) (x : Vector X) (s : Finset X) :
    (∑ i, (changeAt (fun t => dot x (rest U t)) i s)^2) ≤
      2 * ((∑ j, (x j)^2 * (phase U s j)^2) / 64^2) + 8 / 64^4 * sq x := by
  apply (sum_le_sum (s := univ) fun i _ => single h x s i).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm (f := fun i j => (x j)^2 * (U j i)^2)]
  refine add_le_add (mul_le_mul_of_nonneg_left (leading h x s) (by norm_num))
    (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num))
  rw [← mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) (h.row j)

theorem frame (h : Good U) (x : Vector X) :
    (∑ s : Finset X, (dot x (rest U s))^2) ≤ 10 / 64^4 * (Fintype.card (Finset X) * sq x) := by
  refine (variance _ (fun s => by simp [dot,odd])).trans
    ((sum_le_sum (fun s _ => gradient h x s)).trans ?_)
  let n : ℝ := Fintype.card (Finset X)
  have hu : (∑ s, ∑ j, (x j)^2 * (phase U s j)^2) ≤ n * sq x / 64^2 := by
    rw [sum_comm,sq,mul_sum,Finset.sum_div]
    apply sum_le_sum; intro j _
    simp only [phase,act,div_pow,← mul_sum,← Finset.sum_div,energy]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) (h.row j)) (by positivity)
  rw [sum_add_distrib,← mul_sum,← Finset.sum_div,sum_const,card_univ,nsmul_eq_mul]
  unfold n at hu; linarith only [hu]

end ConvexReports.Approx.Ball
