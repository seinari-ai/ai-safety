import Goodhart.LazyWalk

/-! Uniform local estimates with the correct square-root prefactor. The upper bound uses
a potential whose one-step drift is proportional to a geometric function of displacement.
For the converse, an interval of length O(1+rms) contains a fixed fraction of the mass. -/

noncomputable section
namespace Goodhart.Heat.Step
open Real Finset
variable (P : Step) (r : ℝ)

def geom (k : ℤ) := r^k.natAbs

lemma geom_zero : geom r 0 = 1 := by simp [geom]
lemma geom_neg (k : ℤ) : geom r (-k) = geom r k := by simp [geom]
lemma geom_nat (k : ℕ) : geom r k = r^k := by simp [geom]
lemma geom_peak (h₀ : 0 ≤ r) (h₁ : r ≤ 1) : Peak (geom r) := by
  refine ⟨geom_neg r,fun k => ?_⟩
  rw [← Nat.cast_succ,geom_nat,geom_nat,pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg h₀ _) h₁

/-- Scaled potential. Its kink at zero cancels the kink of the geometric weight. -/
def pot (k : ℤ) := (1-r^2)*dist k + 2*r*geom r k

lemma pot_neg (k : ℤ) : pot r (-k) = pot r k := by simp [pot,dist,geom_neg]
lemma pot_nat (k : ℕ) : pot r k = (1-r^2)*k + 2*r*r^k := by simp [pot,dist,geom_nat]

lemma laplace (k : ℤ) : pot r (k+1) + pot r (k-1) - 2*pot r k = 2*(1-r)^2*geom r k := by
  have h (j : ℕ) : pot r (j+1) + pot r (j-1) - 2*pot r j = 2*(1-r)^2*geom r j := by
    cases j with
    | zero => norm_num [pot,dist,geom]; ring
    | succ j =>
      rw [show ((j.succ:ℕ):ℤ)+1 = ↑(j+2) by omega,show ((j.succ:ℕ):ℤ)-1 = ↑j by omega,
        pot_nat,pot_nat,pot_nat,geom_nat]
      simp only [Nat.cast_succ,pow_succ]; ring
  cases k with
  | ofNat j => exact h j
  | negSucc j =>
    rw [show Int.negSucc j = -↑(j+1) by omega,show -(↑(j+1):ℤ)+1 = -(↑(j+1)-1) by omega,
        show -(↑(j+1):ℤ)-1 = -(↑(j+1)+1) by omega,pot_neg,pot_neg,pot_neg,geom_neg,add_comm]
    exact h (j+1)

lemma drift (k : ℤ) : P.step (pot r) k = pot r k + (2*P.s*(1-r)^2)*geom r k := by
  unfold step; linarith [congrArg (P.s * ·) (laplace r k)]

lemma average (h₀ : 0 ≤ r) (h₁ : r ≤ 1) (n : ℕ) :
    (2*P.s*n)*(1-r)^2*P.run n (geom r) 0 ≤ P.run n (pot r) 0 - pot r 0 := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have hd := P.decreasing (geom_peak r h₀ h₁) (Nat.le_succ n)
    have hs := P.nonneg
    have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ (2*P.s*(n+1))*(1-r)^2 by positivity)
    rw [advance _ _ (pot r),funext (P.drift r),P.add,P.mul,Nat.cast_succ]
    linarith

lemma potential_bound (h₀ : 0 ≤ r) (h₁ : r ≤ 1) (n : ℕ) (hr : 0 < P.rms n) :
    P.run n (pot r) 0 - pot r 0 ≤ (1-r^2)*P.rms n := by
  have h : P.run n (geom r) 0 ≤ 1 := P.bound n (fun _ => pow_le_one₀ h₀ h₁) _
  unfold pot
  rw [P.add,P.mul,P.mul,dist_zero,geom_zero]
  linarith [mul_le_mul_of_nonneg_left (P.first_le n hr) (sub_nonneg.mpr (pow_le_one₀ h₀ h₁ (n:=2))),
    mul_le_mul_of_nonneg_left h h₀]

lemma rate_upper (h₀ : 0 ≤ r) (h₁ : r < 1) (n : ℕ) :
    (1+P.rms n)*P.run n (geom r) 0 ≤ 2/(1-r) := by
  have hp := sub_pos.mpr h₁
  have h : P.run n (geom r) 0 ≤ 1 := P.bound n (fun _ => pow_le_one₀ h₀ h₁.le) _
  rw [le_div_iff₀ hp]
  rcases (P.rms_nonneg n).eq_or_lt with e|hr
  · rw [← e]; nlinarith
  have he := (P.average r h₀ h₁.le n).trans (P.potential_bound r h₀ h₁.le n hr)
  rw [← P.rms_sq] at he
  have hu : P.rms n * (1-r) * P.run n (geom r) 0 ≤ 1+r := by
    apply le_of_mul_le_mul_left _ (mul_pos hr hp); linarith
  linarith [mul_le_mul_of_nonneg_left h hp.le]

lemma interval (h₀ : 0 ≤ r) (m : ℕ) (i : ℤ) :
    1 ≤ ((∑ j ∈ range (2*m+1), geom r (i+((j:ℤ)-m))) + (1/((m:ℝ)+1))*dist i) := by
  have h (j : ℕ) (_ : j ∈ range (2*m+1)) : 0 ≤ geom r (i+((j:ℤ)-m)) := pow_nonneg h₀ _
  rcases le_or_gt i.natAbs m with hm|hm
  · let j := ((m:ℤ)-i).toNat
    have hh : j ∈ range (2*m+1) := mem_range.mpr (by unfold j; omega)
    have he : i+((j:ℤ)-m) = 0 := by unfold j; omega
    have hh' := single_le_sum h hh
    rw [he,geom_zero] at hh'
    exact hh'.trans (le_add_of_nonneg_right (by unfold dist; positivity))
  · apply le_add_of_nonneg_of_le (sum_nonneg h)
    rw [one_div,inv_mul_eq_div,one_le_div (by positivity),dist]
    exact_mod_cast Nat.succ_le_of_lt hm

lemma rate_lower (h₀ : 0 ≤ r) (h₁ : r ≤ 1) (n : ℕ) :
    1 ≤ 8*(1+P.rms n)*P.run n (geom r) 0 := by
  let m := ⌊2*P.rms n⌋₊
  have hr := P.rms_nonneg n
  have h := P.mono n (f := fun _ => 1) (interval r h₀ m) 0
  rw [P.const,P.add,P.sum,P.mul] at h
  have hu : (∑ j ∈ range (2*m+1), P.run n (fun i => geom r (i+((j:ℤ)-m))) 0) ≤
      (2*(m:ℝ)+1) * P.run n (geom r) 0 := by
    apply le_trans (b := ∑ _j ∈ range (2*m+1), P.run n (geom r) 0)
    · apply sum_le_sum; intro j _; rw [P.shift]; exact P.center (geom_peak r h₀ h₁) _ _
    · simp
  have hn : 0 ≤ P.run n (geom r) 0 := P.positive n (fun _ => pow_nonneg h₀ _) _
  have hd : P.run n dist 0 ≤ P.rms n := by
    rcases hr.eq_or_lt with he|he
    · have hv := P.mono n (f := dist) (g := fun i => dist i ^ 2) (fun i => by
        unfold dist; exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) i.natAbs)) 0
      rw [second,dist_zero,← rms_sq,← he] at hv
      linarith
    · exact P.first_le n he
  have ht : 1/((m:ℝ)+1) * P.run n dist 0 ≤ 1/2 := by
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show 2*P.rms n < (m:ℝ)+1 from Nat.lt_floor_add_one _]
  have hm : (m:ℝ) ≤ 2*P.rms n := Nat.floor_le (by positivity)
  linarith [mul_le_mul_of_nonneg_right hm hn]

end Goodhart.Heat.Step
