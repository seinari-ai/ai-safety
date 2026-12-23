import Oversight.Information

/-! Local bounds for the information cost of a binary decision, in nats. -/
noncomputable section
namespace Oversight
open Real

/-- Remainder above the tangent to `x log x` at a positive reference `r`. -/
private def remKL (x r : ℝ) := x * (log x - log r) - x + r

private theorem rem_nonneg {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) : 0 ≤ remKL x r := by
  rcases hx.eq_or_lt with h | h
  · simpa [remKL, ← h] using hr.le
  have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hr h)) hx
  rw [log_div hr.ne' h.ne', mul_sub x (r / x), mul_div_cancel₀ _ h.ne'] at ht
  unfold remKL
  linarith

private theorem rem_upper {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    remKL x r ≤ (x - r)^2 / r := by
  have ht : x * (log x - log r) ≤ x * (x / r - 1) := by
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    rw [← log_div h.ne' hr.ne']
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h hr)) hx
  calc
    remKL x r ≤ x * (x / r - 1) - x + r := by unfold remKL; linarith
    _ = _ := by field_simp; ring

/-- One output's contribution to mutual information. Changing the reference
subtracts the divergence of the mixture to the new reference. -/
private def contribution (p x y : ℝ) :=
  p * (x * log x) + (1-p) * (y * log y) - (p*x + (1-p)*y) * log (p*x + (1-p)*y)

private theorem change_reference (p x y r : ℝ) :
    contribution p x y = p * remKL x r + (1-p) * remKL y r - remKL (p*x + (1-p)*y) r := by
  unfold contribution remKL
  ring

private theorem mi_split (p a b : ℝ) :
    mutualInfo p a b = contribution p a b + contribution p (1-a) (1-b) := by
  simp only [mutualInfo, binEntropy, log_inv, contribution,
    show p*(1-a) + (1-p)*(1-b) = 1 - (p*a + (1-p)*b) by ring]
  ring

variable {p a b : ℝ}

private theorem contribution_upper (hp : p ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 < b) :
    contribution p a b ≤ p * ((a-b)^2 / b) := by
  rw [change_reference p a b b, show remKL b b = 0 by simp [remKL], mul_zero, add_zero]
  exact (sub_le_self _ (rem_nonneg (add_nonneg (mul_nonneg hp.1 ha)
    (mul_nonneg (sub_nonneg.mpr hp.2) hb.le)) hb)).trans
      (mul_le_mul_of_nonneg_left (rem_upper ha hb) hp.1)

/-- Use the audit distribution as reference and bound its KL cost by chi-square. -/
theorem mi_upper (hp : p ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Ioo (0:ℝ) 1) : mutualInfo p a b ≤ p * (a-b)^2 / (b*(1-b)) := by
  rw [mi_split]
  have hb₀ := hb.1
  have hb₁ := sub_pos.mpr hb.2
  refine (add_le_add (contribution_upper hp ha.1 hb₀)
    (contribution_upper hp (sub_nonneg.mpr ha.2) hb₁)).trans_eq ?_
  field_simp
  ring

private theorem contribution_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ contribution p a b := by
  have h := convexOn_mul_log.2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    hp.1 (sub_nonneg.mpr hp.2) (by ring)
  simp only [smul_eq_mul] at h
  exact sub_nonneg.mpr h

/-- Tilt the reference from `m` to `4m`: `log 4 ≥ 1` gives a linear charge
for the strike mass, with no need to divide by that mass. -/
private theorem mi_tilt (hp : p ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) : p*a ≤ 3*p*(p*a+(1-p)*b) + mutualInfo p a b := by
  rw [mi_split]
  have hc := contribution_nonneg hp (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
  have hq := sub_nonneg.mpr hp.2
  let m := p*a + (1-p)*b
  have hm : p*a ≤ m := le_add_of_nonneg_right (mul_nonneg hq hb.1)
  rcases ((mul_nonneg hp.1 ha.1).trans hm).eq_or_lt with h | h
  · change p*a ≤ 3*p*m + _
    rw [← h, mul_zero]
    linarith [contribution_nonneg hp ha.1 hb.1]
  have hl : 1 ≤ log 4 := by
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht : a ≤ 3*m + remKL a m := by
    have hr := rem_nonneg ha.1 (mul_pos (by norm_num : (0:ℝ) < 4) h)
    unfold remKL at hr ⊢
    rw [log_mul (by norm_num) h.ne'] at hr
    linarith [mul_le_mul_of_nonneg_left hl ha.1]
  rw [change_reference p a b m, show remKL (p*a+(1-p)*b) m = 0 by simp [m, remKL]]
  change p*a ≤ 3*p*m + _
  linarith [mul_le_mul_of_nonneg_left ht hp.1, mul_nonneg hq (rem_nonneg hb.1 h)]

theorem mi_lower (hp : p ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) : p*a ≤ 8*p*(p*a+(1-p)*b) + mutualInfo p a b := by
  have hm := add_nonneg (mul_nonneg hp.1 ha.1) (mul_nonneg (sub_nonneg.mpr hp.2) hb.1)
  linarith [mi_tilt hp ha hb, mul_nonneg hp.1 hm]

theorem mi_lower_small (hp : p ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hsmall : p ≤ 1/16) : p*a ≤ 4*p*b + 2*mutualInfo p a b := by
  have hi : 0 ≤ mutualInfo p a b := by
    rw [mi_split]
    exact add_nonneg (contribution_nonneg hp ha.1 hb.1)
      (contribution_nonneg hp (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))
  linarith [mi_tilt hp ha hb, mul_le_mul_of_nonneg_right hsmall (mul_nonneg hp.1 ha.1),
    mul_nonneg (sq_nonneg p) hb.1, mul_nonneg hp.1 ha.1]

end Oversight
