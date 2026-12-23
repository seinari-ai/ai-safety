import Approx.JL

/-! # Simultaneous sketching of shrinking alphabets of sets

Yield a linear total bit budget. The additive term pays even for empty
bands. Use the binomial theorem at a different weight per scale.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace ConvexReports.Approx.Entropy

variable {X : Type*} [Fintype X] {m n t : ℕ}

abbrev Small (X : Type*) (m : ℕ) := {s : Finset X // #s ≤ m}

def weight (n t : ℕ) := (t+2) * (n / 2^t)
def bits (n t : ℕ) := weight n t + 2

theorem entropy (h : ∀ s : Small X m, #s.val ≤ Fintype.card X / 2^t) :
    Fintype.card (Small X m) ≤ 2^(bits (Fintype.card X) t) := by
  classical
  let n := Fintype.card X
  let l := n / 2^t
  let z : ℝ := 2^t
  have hz : 1 ≤ z := one_le_pow₀ (by norm_num)
  have hp : 0 < z := zero_lt_one.trans_le hz
  have hh : (Fintype.card (Small X m) : ℝ) ≤ z^l * (z⁻¹ + 1)^n := by
    have he : (z⁻¹ + 1)^n = ∑ s : Finset X, (z⁻¹)^#s := by
      simpa [n] using Fintype.prod_add (fun _ : X => z⁻¹) (fun _ => (1:ℝ))
    rw [he,mul_sum]
    let S := univ.filter (fun s : Finset X => #s ≤ m)
    change (Fintype.card {s : Finset X // #s ≤ m} : ℝ) ≤ _
    rw [Fintype.card_subtype]
    calc
      _ = ∑ _ ∈ S, (1:ℝ) := by simp [S]
      _ ≤ ∑ s ∈ S, z^l * (z⁻¹)^#s := by
        apply sum_le_sum; intro s hs
        rw [inv_pow,← div_eq_mul_inv,one_le_div (by positivity)]
        exact pow_le_pow_right₀ hz (h ⟨s,(mem_filter.mp hs).2⟩)
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => by positivity
  have he : (z⁻¹+1)^n ≤ (2:ℝ)^(2*(l+1)) := by
    have ha : (n:ℝ) < (l+1:ℝ)*z := by
      have he : n < (l+1)*2^t := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self l)
      unfold z; exact_mod_cast he
    apply (pow_le_pow_left₀ (by positivity) (add_one_le_exp z⁻¹) n).trans
    rw [← exp_nat_mul]
    have hb : exp (1/2) ≤ 2 := (exp_bound_div_one_sub_of_interval (by norm_num)
      (by norm_num : (1:ℝ)/2 < 1)).trans (by norm_num)
    apply le_trans _ (pow_le_pow_left₀ (exp_nonneg _) hb _)
    rw [← exp_nat_mul,exp_le_exp,← div_eq_mul_inv,div_le_iff₀ hp]; push_cast; linarith
  have hu := hh.trans (mul_le_mul_of_nonneg_left he (by positivity))
  change (Fintype.card (Small X m):ℝ) ≤ ((2:ℝ)^t)^l * 2^(2*(l+1)) at hu
  rw [← pow_mul,← pow_add,show t*l+2*(l+1) = bits n t by unfold bits weight; change _ = (t+2)*l+2; ring] at hu
  exact_mod_cast hu

def bank (n t : ℕ) := (2*t+6) * (n / 2^t)

theorem charge : weight n t + bank n (t+1) ≤ bank n t := by
  have ha : n / 2^(t+1) * 2 ≤ n / 2^t := by
    rw [pow_succ,← Nat.div_div_eq_div_mul]; exact Nat.div_mul_le_self ..
  have hh := Nat.mul_le_mul_left (t+4) ha
  unfold weight bank; nlinarith only [hh]

theorem sum_bound (n k : ℕ) : ∑ i ∈ range k, weight n i ≤ 6*n := by
  suffices (∑ i ∈ range k, weight n i) + bank n k ≤ 6*n by omega
  induction k with
  | zero => simp [bank]
  | succ k ih => rw [sum_range_succ,add_assoc]; exact (Nat.add_le_add_left charge _).trans ih

theorem all (n : ℕ) : (∑ i : Fin n, (bits n (i.val-1)+1)) ≤ 11*n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => bits n (i-1)+1)]
  simp only [bits,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  suffices (∑ i ∈ range n, weight n (i-1)) ≤ 8*n by omega
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']; simp only [Nat.add_sub_cancel,Nat.zero_sub]
    have hh : weight (n+1) 0 = 2*(n+1) := by simp [weight]
    have := sum_bound (n+1) n; omega

end ConvexReports.Approx.Entropy
