import Pure.ObjectiveSimplexUpper
import Pure.ObjectiveSimplexLimit

namespace ObjectiveTransport.Simplex
open Filter Topology Real
noncomputable section

private theorem upper (n : ℕ) (hn : 0 < n) {b : ℝ} (h : ((n:ℝ)+1)/2 < b) (w : WedgeExponent n) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < worst n e → log (worst n e) / log e⁻¹ < b := by
  obtain ⟨c,hc,cb⟩ := exists_between h
  have t : Tendsto (fun e : ℝ => log e⁻¹) (𝓝[>] 0) atTop := tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  let C := 12*(n:ℝ)/log 2
  have l : 0 < log 2 := log_pos (by norm_num)
  have cp : 0 < C := by unfold C; positivity
  have sm := ((tendsto_const_nhds (x := log C)).div_atTop t).add (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp t)
  rw [zero_add] at sm
  filter_upwards [w c hc, self_mem_nhdsWithin, t.eventually (eventually_ge_atTop (log 2)),
    tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (4000*(n:ℝ))),sm.eventually (gt_mem_nhds (sub_pos.mpr cb))] with e hw ep L big tiny pos
  change 0 < e at ep
  change 4000*(n:ℝ) ≤ e⁻¹ at big
  change log 2 ≤ log e⁻¹ at L
  change log C/log e⁻¹ + log (log e⁻¹)/log e⁻¹ < b-c at tiny
  have lp := l.trans_le L
  obtain ⟨N,pN,cap,le⟩ := hw
  let j := ⌊log e⁻¹/log 2⌋₊ + 1
  have jh : e⁻¹ < (2:ℝ)^j := by
    rw [← log_lt_log_iff (by positivity) (by positivity),log_pow]; unfold j; push_cast
    exact (div_lt_iff₀ l).mp (Nat.lt_floor_add_one _)
  have mesh : 4*(n:ℝ) ≤ ((2^(2*j):ℕ):ℝ)*(e/1000) := by
    push_cast; rw [mul_comm 2 j,pow_mul]
    have z := mul_le_mul (big.trans jh.le) jh.le (by positivity) (by positivity)
    rw [← sq] at z
    field_simp at z ⊢; linarith
  have size : ((2:ℕ)^(2*j)+1)^n < 2^((2*j+2)*n) := by
    rw [pow_mul 2 (2*j+2) n,pow_add 2 (2*j) 2]; apply Nat.pow_lt_pow_left _ hn.ne'; have : 0 < (2:ℕ)^(2*j) := (by positivity); omega
  have count : (worst n e:ℝ) ≤ 2*(N:ℝ)*((2*j+2)*n:ℕ) := by
    exact_mod_cast segment_upper (by positivity) (by linarith) cap (by positivity) mesh size
  have k : 2*(((2*j+2)*n:ℕ):ℝ) ≤ C*log e⁻¹ := by
    unfold j C; push_cast; rw [div_mul_eq_mul_div,le_div_iff₀ l]
    have z := (le_div_iff₀ l).mp (Nat.floor_le (div_nonneg lp.le l.le))
    linarith [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) n),mul_le_mul_of_nonneg_right L (Nat.cast_nonneg (α:=ℝ) n)]
  have v := log_le_log (by positivity) (count.trans (show _ ≤ (N:ℝ)*(C*log e⁻¹) by rw [mul_comm 2,mul_assoc]; gcongr))
  rw [log_mul (by positivity) (by positivity),log_mul cp.ne' lp.ne'] at v
  rw [← add_div,div_lt_iff₀ lp] at tiny
  rw [div_lt_iff₀ lp]; linarith

theorem transfer (k : ℕ) (h : WedgeExponent (k+1)) : Tendsto (fun e:ℝ => log (worst (k+1) e)/log e⁻¹) (𝓝[>] 0) (𝓝 (((k:ℝ)+2)/2)) := by
  refine tendsto_order.mpr ⟨fun b lt => ?_,fun b lt => ?_⟩
  · obtain ⟨c,bc,ca⟩ := exists_between lt
    filter_upwards [lower_exponent k c ca,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with e he u
    have p := log_pos ((one_lt_inv₀ u.1).mpr u.2)
    exact (lt_div_iff₀ p).mpr ((mul_lt_mul_of_pos_right bc p).trans_le he.2)
  · filter_upwards [upper (k+1) (by omega) (b:=b) (by push_cast; linarith) h,lower_exponent k 0 (by positivity)] with e u l
    exact u l.1
#print axioms transfer
end
end ObjectiveTransport.Simplex
