import Approx.Shuffle

/-! # Bounding the internal cost of a three-block exchange

Test the same two end sets first with no middle. Rescaling cancels every
off-diagonal contribution, leaving a harmonic payment for the diagonals.
-/

noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace ConvexReports.Approx.Arrange
open Ball

variable {X : Type*} [Fintype X] {U : Mat X} {D : ℝ} {k l : ℕ}

def H (k : ℕ) : ℝ := 1 + log k

theorem unit (k : ℕ) : 1 ≤ H k := le_add_of_nonneg_right (log_natCast_nonneg _)

theorem pos (k : ℕ) : 0 < H k := zero_lt_one.trans_le (unit k)

theorem diag_sum (k l : ℕ) : (∑ i : Fin k, batch k l i i) ≤ H k := by
  have he (p : Equiv.Perm (Fin k)) : (∑ i, gain (k+l) (p i).val) ≤ H k := by
    rw [Equiv.sum_comp p (fun i => gain (k+l) i.val)]
    exact (sum_le_sum (fun i _ => sub_le_self (w i.val) (show 0 ≤ w (k+l+i.val) by
      unfold w; positivity))).trans ((avg_weight k).trans_le (harmonic_le_one_add_log k))
  simp only [batch,max_self,← expect_sum_comm]
  exact expect_le univ_nonempty fun p _ => he p

theorem diag_pos (k l : ℕ) (i : Fin k) : 0 ≤ batch k l i i := by
  simp only [batch,max_self]
  exact le_expect univ_nonempty fun p _ => (gain_le (l := l) _ (p i).isLt).1

theorem regulate (V : Mat (Fin k)) (hD : 0 ≤ D) (hv : ∀ i, |V i i| ≤ 2*D)
    (hb : |inside V 0| ≤ D) (l : ℕ) : |inside V l| ≤ 8 * D * H k := by
  obtain ⟨c,hc,hc',he⟩ := normalized k l
  have hw : inside V l - c * inside V 0 =
      ∑ i, V i i * (batch k l i i - c * batch k 0 i i) := by
    simp only [inside,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · ring
    · intro j _ hj; rw [he _ _ (Ne.symm hj)]; ring
    simp
  have hx : |inside V l - c * inside V 0| ≤ 2*D * (H k + 2 * H k) := by
    rw [hw]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ i, 2*D * (batch k l i i + 2 * batch k 0 i i) := by
        apply sum_le_sum; intro i _
        rw [abs_mul]
        apply mul_le_mul (hv _) _ (abs_nonneg _) (by positivity)
        apply (abs_sub ..).trans
        rw [abs_of_nonneg (diag_pos _ _ _),abs_mul,abs_of_nonneg hc,abs_of_nonneg (diag_pos _ _ _)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc' (diag_pos _ _ _))
      _ ≤ _ := by
        rw [← mul_sum,sum_add_distrib,← mul_sum]
        exact mul_le_mul_of_nonneg_left (add_le_add (diag_sum ..) (mul_le_mul_of_nonneg_left
          (diag_sum ..) (by norm_num))) (by positivity)
  have hy : |c * inside V 0| ≤ 2 * D := by
    rw [abs_mul,abs_of_nonneg hc]; exact mul_le_mul hc' hb (abs_nonneg _) (by norm_num)
  rw [← sub_add_cancel (inside V l) (c * inside V 0)]
  apply (abs_add_le ..).trans
  linarith only [hx,hy,mul_le_mul_of_nonneg_left (unit k) hD]

theorem bridge (a c : Fin k ↪ X) (b : Fin l ↪ X)
    (hac : ∀ i j, a i ≠ c j) (hab : ∀ i j, a i ≠ b j) (hcb : ∀ i j, c i ≠ b j)
    (ht : twin U) (h : spread U D) (hd : ∀ i j, |U i i - U j j| ≤ 2*D) :
    |contrast U a c b| * middle k l ≤ 5 * D * H k := by
  let z : Fin 0 ↪ X := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  have hh := shuffle a c z hac (fun _ j => Fin.elim0 j) (fun _ j => Fin.elim0 j) ht h
  simp only [contrast,univ_eq_empty,sum_empty,sum_const_zero,mul_zero,zero_mul,add_zero] at hh
  have hD := (abs_nonneg _).trans hh
  have hr := regulate _ hD (fun i => hd (a i) (c i)) hh l
  have hx := shuffle a c b hac hab hcb ht h
  have hz : |2 * contrast U a c b * middle k l| ≤ D + 8*D*H k := by
    rw [← add_sub_cancel_left (inside (submat U a c) l) (2 * contrast U a c b * middle k l)]
    exact (abs_sub ..).trans (add_le_add hx hr)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hz
  linarith only [hz,mul_le_mul_of_nonneg_left (le_abs_self (middle k l)) (abs_nonneg (contrast U a c b)),
    mul_le_mul_of_nonneg_left (unit k) hD,hD]

end ConvexReports.Approx.Arrange
