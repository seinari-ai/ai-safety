import Pure.ObjectivePhase

namespace ObjectiveTransport.Triple.CPZProof
open Finset Real
noncomputable section

theorem dyadic_band {x : ℝ} (e : 1 ≤ x) :
    (2:ℝ)^⌊log x / log 2⌋₊ ≤ x ∧ x ≤ 2^(⌊log x / log 2⌋₊+1) := by
  have hx := zero_lt_one.trans_le e
  have pos : 0 < log 2 := log_pos (by norm_num)
  constructor
  · rw [← log_le_log_iff (by positivity) hx,log_pow]
    exact (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg (log_nonneg e) pos.le))
  · rw [← log_le_log_iff hx (by positivity),log_pow,Nat.cast_succ]
    exact ((div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)).le

/-- Sum a truncated inverse power against dyadic ball estimates. -/
theorem dyadic_shells {X : Type} {T : Finset X} {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (ρ : X → ℝ) (hi : ∀ q ∈ T, ρ q ≤ 2) (d : ℕ) (B : ℕ → ℝ) (C : ℝ)
    (localBound : ∀ (j : ℕ) (A : Finset X), A ⊆ T → (∀ q ∈ A, ρ q ≤ 2^(j+1)*w) →
      (A.card:ℝ)*(((2:ℝ)^j)⁻¹^d) ≤ B j)
    (tot : ∀ N : ℕ, (N:ℝ) ≤ (2+(log 2)⁻¹)*(1+|log w|) → ∑ j ∈ range N, B j ≤ C) :
    (∑ q ∈ T, (w / max w (ρ q))^d) ≤ C := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  let D (q : X) := max w (ρ q)
  let g (q : X) := ⌊log (D q/w) / log 2⌋₊
  let N := ⌊log (2/w) / log 2⌋₊ + 1
  have dp (q) : 0 < D q := hw.trans_le (le_max_left ..)
  have maps (q) (hq : q ∈ T) : g q ∈ range N := by
    apply mem_range.mpr; apply Nat.lt_succ_of_le; apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (log_le_log (div_pos (dp _) hw)
      (div_le_div_of_nonneg_right (max_le (by linarith : w ≤ 2) (hi q hq)) hw.le)) pos.le
  have lim (q) : 2^(g q) ≤ D q/w ∧ D q/w ≤ 2^(g q+1) := by
    have e : 1 ≤ D q/w := (one_le_div hw).mpr (le_max_left ..)
    exact dyadic_band e
  have shell (j : ℕ) (_ : j ∈ range N) :
      (∑ q ∈ T with g q = j, (w / D q)^d) ≤ B j := by
    apply le_trans (sum_le_card_nsmul _ _ (((2:ℝ)^j)⁻¹^d) ?_)
    · rw [nsmul_eq_mul]
      refine localBound j _ (filter_subset _ _) ?_
      intro q hq; rw [← (mem_filter.mp hq).2]
      exact (le_max_right w _).trans ((div_le_iff₀ hw).mp (lim q).2)
    · intro q hq; rw [← (mem_filter.mp hq).2]
      apply pow_le_pow_left₀ (div_nonneg hw.le (dp _).le)
      rw [← one_div,div_le_div_iff₀ (dp _) (by positivity),one_mul,mul_comm]
      exact (le_div_iff₀ hw).mp (lim q).1
  have nb : (N : ℝ) ≤ (2+(log 2)⁻¹)*(1+|log w|) := by
    have l := Nat.floor_le (div_nonneg (log_nonneg ((one_le_div hw).mpr (show w ≤ 2 by linarith))) pos.le)
    unfold N; rw [Nat.cast_add,Nat.cast_one]; apply (add_le_add_left l _).trans
    rw [log_div (by norm_num) hw.ne',sub_div,div_self pos.ne',div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs (log w)) (inv_nonneg.mpr pos.le),abs_nonneg (log w),inv_nonneg.mpr pos.le]
  change (∑ q ∈ T, (w / D q)^d) ≤ _
  rw [← sum_fiberwise_of_maps_to maps]
  exact (sum_le_sum shell).trans (tot N nb)

end
end ObjectiveTransport.Triple.CPZProof
