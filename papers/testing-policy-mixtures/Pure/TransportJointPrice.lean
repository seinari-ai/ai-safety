import Pure.TransportSignalRate

/-! Invert the three signal branches *after* adding the losses. A common
multiplier on the final horizon would overpay the two nonlinear branches. -/
namespace TransportGame.Pool
open Real
noncomputable section
variable {a d ε T r : ℝ}

theorem price_iff_signal (ha : 0 < a) (hd : 0 < d) (he : 0 < ε) (ht : 0 < T) :
    priceL a d ε ≤ T ↔ √(a*T) ≤ signal d ε T := by
  constructor
  · intro h; simpa using signal_rate ha hd he (r:=1) le_rfl (T:=T) (by simpa)
  intro h
  unfold signal at h; rw [le_min_iff,le_min_iff] at h
  obtain ⟨sparse,dense,linear⟩ := h
  unfold priceL goalScale; rw [max_le_iff,max_le_iff]
  refine ⟨?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have l := pow_le_pow_left₀ (by positivity) linear 2
    rw [sq_sqrt (by positivity),mul_pow] at l
    apply le_of_mul_le_mul_right _ ht
    linarith only [l]
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    rw [mul_pow,← rpow_mul_natCast (by positivity : 0 ≤ a*d^2),← rpow_mul_natCast he.le]
    norm_num
    rw [le_div_iff₀ hd] at sparse
    have u := pow_le_pow_left₀ (by positivity) sparse 2
    rw [mul_pow,sq_sqrt (by positivity)] at u
    apply le_of_mul_le_mul_right _ ht
    linarith only [u]
  · rw [div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (sqrt_pos_of_pos hd),sqrt_mul ha.le] at dense
    rw [sqrt_mul ha.le]
    apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos ht)
    linarith only [dense]

theorem joint_price (ha : 0 < a) (hd : 0 < d) (he : 0 < ε) (ht : 0 < T) (hr : 0 < r) :
    priceL (r^2*a) d ε ≤ T ↔ r*√(a*T) ≤ signal d ε T := by
  rw [price_iff_signal (by positivity) hd he ht,mul_assoc,sqrt_mul (sq_nonneg _),sqrt_sq hr.le]

theorem price_branches (ha : 0 < a) (hd : 0 < d) (hr : 0 < r) (ε : ℝ) :
    priceL (r^2*a) d ε = max (r^2*(a/ε^2))
      (max (r^(2/3:ℝ)*((a*d^2)^(1/3:ℝ)/ε^(4/3:ℝ))) (r*(√(a*d)/ε^2))) := by
  unfold priceL goalScale
  rw [mul_assoc (r^2) a (d^2),mul_rpow (sq_nonneg _) (by positivity),mul_assoc (r^2) a d,
    sqrt_mul (sq_nonneg _),sqrt_sq hr.le,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  rw [← rpow_natCast_mul hr.le]; norm_num

#print axioms price_iff_signal
#print axioms joint_price
#print axioms price_branches
end
end TransportGame.Pool
