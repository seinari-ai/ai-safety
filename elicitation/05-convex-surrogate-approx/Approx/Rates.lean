import Approx.Discrete
import Approx.Lower

/-!
# Finite versions of the two growth transitions

State bounds in integer powers, so there are no implicit constants or
choices of logarithm. The lower bound prices a full Walsh layer; the upper
bound uses interactions through order O(√(nm)) for error 4⁻ᵐ.
-/

noncomputable section
open Finset
namespace ConvexReports.Approx

variable {n m k r s B : ℕ} {ε : ℝ}

theorem head_bound (hB : 0 < B) (h : n ≤ B*k) : orders n k ≤ (3*B)^k := by
  have h₁ : (1:ℝ) ≤ B := by exact_mod_cast hB
  have h₂ : 0 < (B:ℝ) := by positivity
  have h₃ : (0:ℝ) < (B:ℝ)⁻¹ := by positivity
  have h₄ : (B:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₁
  have hh : (orders n k:ℝ) * ((B:ℝ)⁻¹)^k ≤ (1+(B:ℝ)⁻¹)^n := by
    unfold orders
    rw [Nat.cast_sum,sum_mul,add_comm (1:ℝ),add_pow]
    simp only [one_pow,mul_one]
    let f (j : ℕ) := (B:ℝ)⁻¹ ^ j * n.choose j
    calc
      _ ≤ ∑ j ∈ range (k+1), f j := by
        apply sum_le_sum
        intro i hi
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h₃.le h₄
          (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity)
      _ = ∑ j ∈ range (k+1) ∩ range (n+1), f j := by
        refine (sum_subset inter_subset_left (fun j hj hn => ?_)).symm
        have hne : n < j := by simp only [mem_inter,hj,true_and,mem_range] at hn; omega
        simp [f,Nat.choose_eq_zero_of_lt hne]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by positivity)
  have hu : ((1:ℝ)+(B:ℝ)⁻¹)^n ≤ 3^k := by
    apply (pow_le_pow_right₀ (show 1 ≤ (1:ℝ)+(B:ℝ)⁻¹ by linarith) h).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.one_add_inv_pow_le_exp.trans Real.exp_one_lt_three.le) _
  have he := hh.trans hu
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),← mul_pow] at he
  exact_mod_cast he

theorem layer_bound (h : (B+1)*k ≤ n) : B^k ≤ n.choose k := by
  have hl : B*k ≤ n+1-k := by rw [add_mul] at h; omega
  have he : (B:ℝ)^k ≤ (n.choose k:ℝ) := by
    refine le_trans ?_ (Nat.pow_le_choose k n)
    rw [le_div_iff₀ (by positivity)]
    have hh : B^k*k.factorial ≤ (n+1-k)^k := by
      apply le_trans (Nat.mul_le_mul_left _ (Nat.factorial_le_pow k))
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hl _
    exact_mod_cast hh
  exact_mod_cast he

theorem tiny (ht : ε ≤ 1 / (2:ℝ)^(5*(k+1))) : tolerance k ε := by
  have hk : (k:ℝ)+1 ≤ 2^k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hk' : (k:ℝ) ≤ 2^k := by linarith
  have hl : 32 * 3^k * factor k ≤ (2:ℝ)^(5*(k+1)) := by
    unfold factor
    apply le_trans (b := (32:ℝ)*4^k * (2^k*(2^k*2^k)))
    · gcongr; norm_num
    rw [Nat.mul_add,Nat.mul_one,pow_add,pow_mul]
    have he : (4:ℝ) = 2*2 := by norm_num
    rw [he,mul_pow,show (2:ℝ)^5 = 2*2*2*2*2 by norm_num]
    simp only [mul_pow]; ring_nf; exact le_rfl
  unfold tolerance
  apply (mul_le_mul_of_nonneg_left ht (mul_nonneg (by positivity) (factor_nonneg _))).trans
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]; exact hl

variable (X : Type*) [DecidableEq X] [Fintype X]

theorem lower_rate (hε : 0 ≤ ε) (hn : (2^s+1)*k ≤ Fintype.card X)
    (ht : ε ≤ 1 / (2:ℝ)^(5*(k+1))) :
    2^(3*s*k) ≤ 2^(31+12*k) * (dim (MRR X) hε+k+1)^4 := by
  let m := (Fintype.card X).choose k
  let d := dim (MRR X) hε+k+1
  have he : m^4 ≤ 8*m*(128*7^k*d)^4 := by exact_mod_cast lower X hε (tiny ht)
  have hl : (2^s)^k ≤ m := layer_bound hn
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hl
  have hh : m^3 ≤ 8*(128*7^k*d)^4 := by
    apply Nat.le_of_mul_le_mul_left _ hm
    convert he using 1 <;> ring
  calc
    _ = ((2^s)^k)^3 := by simp only [← pow_mul]; congr 1; ring
    _ ≤ m^3 := Nat.pow_le_pow_left hl _
    _ ≤ _ := hh
    _ ≤ 8*(128*8^k*d)^4 := by gcongr; norm_num
    _ = _ := by
      rw [show (31+12*k) = 3 + 7*4 + 3*k*4 by omega,pow_add,pow_add,pow_mul,pow_mul 2 (3*k),
        pow_mul 2 3,mul_pow,mul_pow]; ring

theorem upper_rate [Nonempty X] (hε : 0 ≤ ε) (hm : 0 < m) (hr : Fintype.card X ≤ 4^r*m)
    (he : (1/4:ℝ)^m ≤ ε) :
    dim (MRR X) hε ≤ 2 ^ ((r+2)*(2+16*2^r)*m) := by
  have hn : Fintype.card X ≤ 2^r * radiusDegree m r := by
    apply hr.trans
    unfold radiusDegree
    rw [show (4:ℕ) = 2*2 by norm_num,mul_pow]
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    rw [mul_assoc 8]
    omega
  refine (discrete hε hm hr he).trans ((head_bound (B := 2^r) (by positivity) hn).trans ?_)
  rw [show (r+2)*(2+16*2^r)*m = (r+2)*radiusDegree m r by unfold radiusDegree; ring,pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_add]; omega

end ConvexReports.Approx
