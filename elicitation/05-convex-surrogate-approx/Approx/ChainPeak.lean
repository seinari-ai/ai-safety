import Approx.ChainFull
import Mathlib.Data.Nat.Choose.Central

/-! # Quantitative bounds on the normalization of the chain law -/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.Path
open Chain

theorem midpoint (k : ℕ) : ((k.centralBinom:ℝ))^2 * (2*k+1:ℝ) ≤ 4^(2*k) := by
  induction k with
  | zero => norm_num [Nat.centralBinom_eq_two_mul_choose]
  | succ k ih =>
    have he : ((k:ℝ)+1) * (k+1).centralBinom = 2*(2*(k:ℝ)+1)*k.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((k:ℝ)+1)^2 by positivity)
    rw [Nat.mul_succ,pow_add,Nat.cast_succ,← mul_assoc,← mul_pow,he]
    have hh : 0 ≤ (k.centralBinom:ℝ)^2 * (2*k+1:ℝ) := by positivity
    linear_combination 16*((k:ℝ)+1)^2*ih + 4*hh

theorem peak_bound (n : ℕ) : (peak n)^2 * (n+1:ℝ) ≤ 4*(2^n)^2 := by
  let k := (n+1)/2
  have hl : n ≤ 2*k := by unfold k; omega
  have hu : 2*k ≤ n+1 := by unfold k; omega
  have he : peak n ≤ k.centralBinom := by
    unfold peak
    exact_mod_cast (Nat.choose_le_choose (n/2) hl).trans (Nat.choose_le_centralBinom _ k)
  have hn : 0 < peak n := positive _
  calc
    _ ≤ (k.centralBinom:ℝ)^2 * (2*k+1:ℝ) := by gcongr; exact_mod_cast hl
    _ ≤ 4^(2*k) := midpoint _
    _ ≤ 4^(n+1) := by gcongr; norm_num
    _ = _ := by rw [pow_succ,← pow_mul,mul_comm n, pow_mul]; ring

theorem binomial (n : ℕ) : ∑ k ∈ range (n+1), (n.choose k:ℝ) * 2^k = 3^n := by
  simpa only [one_pow,mul_one,one_mul,mul_comm,show (2:ℝ)+1=3 by norm_num] using
    (add_pow (2:ℝ) 1 n).symm

theorem offset (n : ℕ) :
    2*(n+1:ℝ)*(∑ k ∈ range (n+1), (n.choose k:ℝ) * (2^k / (k+1:ℝ))) ≤ 3^(n+1) := by
  rw [← binomial,sum_range_succ' _ (n+1),mul_sum]
  apply le_add_of_le_of_nonneg _ (by positivity)
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  have hi : ((n:ℝ)+1) * n.choose i = ((n+1).choose (i+1):ℝ) * (i+1:ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n i
  rw [pow_succ]
  field_simp
  linear_combination hi

theorem scale (X : Type*) [Fintype X] :
    Real.sqrt (Fintype.card X + 1) * totalPeak X ≤ 3 * 3^Fintype.card X := by
  let n := Fintype.card X
  have he : totalPeak X = ∑ k ∈ range (n+1), (n.choose k:ℝ) * peak k := by
    rw [totalPeak,← powerset_univ,sum_powerset_apply_card,card_univ]
    simp only [nsmul_eq_mul,n]
  have hl (k : ℕ) : Real.sqrt (n+1) * peak k ≤
      (2:ℝ)^k + (n+1:ℝ)*(2^k / (k+1:ℝ)) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 * (2:ℝ)^k by positivity)
    have ht := mul_le_mul_of_nonneg_left (peak_bound k) (by positivity : 0 ≤ (n+1:ℝ))
    have ht' := sq_nonneg (2 * (2:ℝ)^k - Real.sqrt (n+1) * peak k)
    rw [sub_sq,mul_pow, mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity)] at ht'
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < k+1)
    rw [mul_assoc (4 * _ : ℝ) (_ + _),add_mul,mul_assoc (n+1:ℝ),div_mul_cancel₀ _ (by positivity)]
    linear_combination ht + (k+1:ℝ)*ht'
  rw [he,mul_sum]
  calc
    _ ≤ ∑ k ∈ range (n+1), (n.choose k:ℝ) * ((2:ℝ)^k + (n+1:ℝ)*(2^k / (k+1:ℝ))) := by
      refine sum_le_sum fun k _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hl k) (by positivity)
    _ = 3^n + (n+1:ℝ)*(∑ k ∈ range (n+1), (n.choose k:ℝ) * (2^k / (k+1:ℝ))) := by
      simp only [mul_add,sum_add_distrib,binomial,mul_sum,mul_left_comm (n+1:ℝ)]
    _ ≤ _ := by
      have hh := offset n
      rw [pow_succ] at hh
      change _ ≤ 3 * (3:ℝ)^n
      linarith [show 0 ≤ (3:ℝ)^n by positivity]

/-- Rigidity at the inverse square-root correction to the exponential scale. -/
theorem persists (X : Type*) [DecidableEq X] [Fintype X] {ε : ℝ} (hε : 0 ≤ ε)
    (ht : 12 * factor (Fintype.card X) * 3^Fintype.card X * ε < Real.sqrt (Fintype.card X + 1)) :
    dim (MRR X) hε = 2^Fintype.card X - (Fintype.card X + 1) := by
  apply rigid X hε
  apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg (Fintype.card X + 1))
  have hh := mul_le_mul_of_nonneg_right (scale X) (mul_nonneg (factor_nonneg (Fintype.card X)) hε)
  linarith

end ConvexReports.Approx.Path
