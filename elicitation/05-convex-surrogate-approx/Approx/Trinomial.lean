import Approx.ChainPeak

/-! # Mass carried by a single level at one third of the cube -/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.Path

/-- The total number of pairs t ⊆ s ⊆ [3m] with |t| = m. -/
def layer (m : ℕ) : ℝ := ((3*m).choose m:ℝ) * 2^(2*m)

theorem ratio (m : ℕ) :
    (2*(m:ℝ)+1) * (m+1:ℝ) * layer (m+1) = 6*(3*(m:ℝ)+1)*(3*m+2)*layer m := by
  have h₁ : (((3*m+1).choose m):ℝ) * (2*(m:ℝ)+1) = (3*m).choose m * (3*(m:ℝ)+1) := by
    have h := (Nat.choose_mul_succ_eq (3*m) m).symm
    rw [show 3*m+1-m = 2*m+1 by omega] at h; exact_mod_cast h
  have h₂ : (((3*m+2).choose m):ℝ) * (2*(m:ℝ)+2) = (3*m+1).choose m * (3*(m:ℝ)+2) := by
    have h := (Nat.choose_mul_succ_eq (3*m+1) m).symm
    rw [show 3*m+1+1-m = 2*m+2 by omega] at h; exact_mod_cast h
  have h₃ : (((3*m+3).choose (m+1)):ℝ) * (m+1:ℝ) = (3*(m:ℝ)+3) * (3*m+2).choose m := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (3*m+2) m).symm
  have h₄ : (((3*m+3).choose (m+1)):ℝ) = 3 * (3*m+2).choose m := by
    apply mul_right_cancel₀ (show (m:ℝ)+1 ≠ 0 by positivity)
    linear_combination h₃
  unfold layer
  rw [Nat.mul_succ,Nat.mul_succ,pow_add,h₄]
  linear_combination (6*(2*(m:ℝ)+1)*2^(2*m))*h₂ + (6*(3*(m:ℝ)+2)*2^(2*m))*h₁

theorem bulk (m : ℕ) : (3^(3*m):ℝ)^2 ≤ (6*(m:ℝ)+1) * (layer m)^2 := by
  induction m with
  | zero => norm_num [layer]
  | succ m ih =>
    let a := (2*(m:ℝ)+1)*(m+1)
    let b := 6*(3*(m:ℝ)+1)*(3*m+2)
    have he : (6*(m:ℝ)+1) * (27*a)^2 ≤ (6*((m:ℝ)+1)+1) * b^2 := by
      dsimp [a,b]
      ring_nf
      gcongr <;> norm_num
    have hr : a * layer (m+1) = b * layer m := ratio m
    apply le_of_mul_le_mul_left _ (show 0 < a^2 by unfold a; positivity)
    rw [Nat.mul_succ,pow_add,Nat.cast_succ,mul_left_comm (a^2) (_ + _),← mul_pow a (layer (m+1)),hr]
    linear_combination (27*a)^2*ih + (layer m)^2*he

theorem level_scale {n m : ℕ} (h : n ≤ 3*m+2) :
    (3:ℝ)^n ≤ 9 * Real.sqrt (6*m+1) * layer m := by
  have h₀ : 0 ≤ layer m := by unfold layer; positivity
  have he : (3:ℝ)^(3*m) ≤ Real.sqrt (6*m+1) * layer m := by
    rw [← Real.sqrt_sq h₀,← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (bulk m)
  apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) h).trans
  rw [pow_add]; linarith

theorem offset_count (k : ℕ) :
    ∑ i ∈ range (2*k+1), (2*k).choose i * (2*k-i) = k * 2^(2*k) := by
  cases k with
  | zero => simp
  | succ k =>
    let j := 2*k+1
    rw [show 2*(k+1) = j+1 by unfold j; omega,sum_range_succ]
    simp only [Nat.sub_self,mul_zero,add_zero]
    simp_rw [← Nat.choose_mul_succ_eq,← sum_mul,Nat.sum_range_choose]
    rw [pow_succ,show j+1 = 2*(k+1) by unfold j; omega]; ring

theorem weighted (m : ℕ) :
    ∑ i ∈ range (3*m+1), (3*m).choose i * (i.choose m * (3*m-i)) =
      (3*m).choose m * (m * 2^(2*m)) := by
  rw [show 3*m+1 = m+(2*m+1) by omega,sum_range_add]
  have hz : ∑ i ∈ range m, (3*m).choose i * (i.choose m * (3*m-i)) = 0 := by
    exact sum_eq_zero fun i hi => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  rw [hz,zero_add,← offset_count,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,Nat.choose_mul (show m ≤ m+i by omega),Nat.add_sub_cancel_left,
    show 3*m-m = 2*m by omega,show 3*m-(m+i) = 2*m-i by omega,mul_assoc]

theorem integral {X : Type*} (s : Finset X) {m : ℕ} (hs : #s = 3*m) :
    ∑ t ∈ s.powerset, ((#t).choose m:ℝ) * ((3*m-#t:ℕ):ℝ) = (m:ℝ) * layer m := by
  rw [sum_powerset_apply_card (fun j => (j.choose m:ℝ) * ((3*m-j:ℕ):ℝ)),hs]
  simp only [nsmul_eq_mul]
  unfold layer
  rw [mul_left_comm]
  exact_mod_cast weighted m

end ConvexReports.Approx.Path
