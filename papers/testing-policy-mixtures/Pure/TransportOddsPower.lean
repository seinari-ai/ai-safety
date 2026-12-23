import Pure.TransportOddsBin
import Mathlib.Analysis.Complex.ExponentialBounds

namespace TransportGame.Pool.Odds
open Finset Real Tape
open scoped Classical
noncomputable section
variable {s t ε N : ℝ} {n : ℕ}

def moment (s t u : ℝ) := 1 + (t-s)^2/(t*(1+s)^2) + (1+t)*s^2*u/(t*(1+s)^2)

theorem moment_eq (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    cross (reads s x n) (reads s y n) (reads t 0 n) = moment s t (x*y)^n := by
  unfold reads iid; rw [cross_joint,Fintype.card_fin]; congr 1
  unfold cross moment; rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [flag,bias_sum]; simp [bias]; field_simp; ring

theorem energy_eq (hs : 0 < s) (ht : 0 < t) :
    energy s t ε n = 2*(moment s t ((3*ε)^2)^n - moment s t (-((3*ε)^2))^n) := by
  let p := reads s (3*ε) n; let q := reads s (-(3*ε)) n; let r := reads t 0 n
  have e : energy s t ε n = cross p p r + cross q q r - 2*cross p q r := by
    unfold energy p q r cross; rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e]; unfold p q r; rw [moment_eq hs ht,moment_eq hs ht,moment_eq hs ht,neg_mul_neg,mul_neg,← sq]; ring

private theorem pow_diff {x y z : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) (hz : 1 ≤ z) (xz : x ≤ z) (n : ℕ) :
    x^n-y^n ≤ n*(x-y)*z^n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have yp := pow_le_pow_left₀ hy (hx.trans xz) k
    have xp := pow_le_pow_right₀ hz (Nat.le_succ k)
    have l := mul_le_mul_of_nonneg_right ih (hy.trans hx)
    have u := mul_le_mul_of_nonneg_left xz (show 0 ≤ (k:ℝ)*(x-y)*z^k by
      have := sub_nonneg.mpr hx; have := zero_le_one.trans hz; positivity)
    have v := mul_le_mul_of_nonneg_left (yp.trans xp) (sub_nonneg.mpr hx)
    rw [pow_succ] at v; rw [pow_succ,pow_succ,pow_succ,Nat.cast_succ]; linarith only [l,u,v]

theorem energy_bound (hs : 0 < s) (ht : 0 < t) (st : s ≤ t) (tu : t ≤ 1)
    (he : 0 < ε) (le : ε ≤ 1/4) (h : (n:ℝ)*(t-s) ≤ 1)
    (tiny : (n:ℝ)*ε^2*s^2/t ≤ 1/18) : energy s t ε n ≤ 648*((n:ℝ)*ε^2*s^2/t) := by
  let x := moment s t ((3*ε)^2)
  let y := moment s t (-((3*ε)^2))
  let z := (t-s)+18*(ε^2*s^2/t)
  have m : 0 ≤ t-s := by linarith
  have a : (t-s)^2/(t*(1+s)^2) ≤ t-s := by
    rw [div_le_iff₀ (by positivity)]; have d : t-s ≤ t*(1+s)^2 := by nlinarith [mul_nonneg ht.le (sq_nonneg s)]
    rw [sq]; exact mul_le_mul_of_nonneg_left d m
  have b : (1+t)*s^2*(3*ε)^2/(t*(1+s)^2) ≤ 18*(ε^2*s^2/t) := by
    field_simp; nlinarith
  have u : x ≤ 1+z := by unfold x z moment; linarith only [a,b]
  have xy : x-y ≤ 36*(ε^2*s^2/t) := by unfold x y moment; rw [mul_neg,neg_div]; linarith only [b]
  have py : 0 ≤ y := by
    have q : (1+t)*s^2*(3*ε)^2 ≤ t*(1+s)^2 := by
      have l : (3*ε)^2 ≤ 1 := by nlinarith
      have v := mul_le_mul_of_nonneg_left l (show 0 ≤ (1+t)*s^2 by positivity)
      nlinarith [mul_le_mul_of_nonneg_right st hs.le]
    unfold y moment; rw [mul_neg,neg_div]
    linarith only [(div_le_one (by positivity)).mpr q,show 0 ≤ (t-s)^2/(t*(1+s)^2) by positivity]
  have yx : y ≤ x := by
    unfold x y moment; rw [mul_neg,neg_div]; linarith only [show 0 ≤ (1+t)*s^2*(3*ε)^2/(t*(1+s)^2) by positivity]
  have pz : 0 ≤ z := by unfold z; positivity
  have move : (n:ℝ)*ε^2*s^2/t = n*(ε^2*s^2/t) := by ring
  rw [move] at tiny
  have zpow : (1+z)^n ≤ 9 := by
    refine (pow_le_pow_left₀ (by positivity) (show 1+z ≤ exp z by linarith [add_one_le_exp z]) _).trans ?_
    rw [← exp_nat_mul]
    refine (exp_le_exp.mpr (show (n:ℝ)*z ≤ 1+1 by unfold z; linarith only [h,tiny])).trans ?_
    rw [exp_add]; nlinarith [exp_one_lt_three,exp_pos 1]
  have v := pow_diff py yx (by linarith : 1 ≤ 1+z) u n
  have w := mul_le_mul (mul_le_mul_of_nonneg_left xy (Nat.cast_nonneg n)) zpow (by positivity)
    (show 0 ≤ (n:ℝ)*(36*(ε^2*s^2/t)) by positivity)
  rw [energy_eq hs ht,move]; unfold x y at v w; linarith only [v,w]

end
end TransportGame.Pool.Odds
