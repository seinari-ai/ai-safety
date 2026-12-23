import Pure.ObjectiveTraceAsymptotic
import Pure.ObjectiveTripleUpper
import Pure.ObjectiveTraceFamily

/-! Transfer any matching point-line upper exponent and panel
lower exponent to the physical segment problem. The lower exponent follows from
the explicit trace family. -/
namespace ObjectiveTransport.Triple
open Filter Topology Real
noncomputable section

def LineExponent (a : ℝ) := ∀ b > a, ∀ᶠ e : ℝ in 𝓝[>] 0,
  ∃ N : ℕ, 0 < N ∧ LineBound (e/4) N ∧ log N ≤ b*log e⁻¹

def overhead (x : ℝ) := log 256 + 2*log (7/log 2) + 2*log x

theorem overhead_small : Tendsto (fun e : ℝ => overhead (log e⁻¹)/log e⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun e : ℝ => log e⁻¹) (𝓝[>] 0) atTop := tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have a := (tendsto_const_nhds (x := log 256 + 2*log (7/log 2))).div_atTop t
  have b := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp t).const_mul 2
  simpa [overhead,Function.comp_def,add_div,mul_div_assoc] using a.add b

theorem dyadic {m : ℕ} {e : ℝ} (he : 0 < e) (large : 8/e ≤ (2:ℝ)^m)
    {N : ℕ} (cpz : LineBound (e/4) N) : worst e ≤ 256*N*(m+2)^2 := by
  have size : (2^m+1)^2 < (2:ℕ)^(2*(m+2)) := by
    rw [mul_comm,pow_mul,pow_add]; exact Nat.pow_lt_pow_left (by have : (0:ℕ)<2^m := (by positivity); omega) (by decide)
  have hn : 8 ≤ ((2^m:ℕ):ℝ)*e := by push_cast; exact (div_le_iff₀ he).mp large
  have l : 2/e ≤ (2:ℝ)^m := (div_le_div_of_nonneg_right (by norm_num : (2:ℝ)≤8) he.le).trans large
  exact (segment_upper he l cpz hn size).trans (by nlinarith [Nat.zero_le (N*m)])

theorem log_upper {e : ℝ} {N : ℕ} (he : 0 < e) (se : e ≤ 1/2)
    (pos : 0 < N) (cpz : LineBound (e/4) N) (hw : 0 < worst e) :
    log (worst e) ≤ log N + overhead (log e⁻¹) := by
  have l : 0 < log 2 := log_pos (by norm_num)
  have large : log 2 ≤ log e⁻¹ := log_le_log (by norm_num) ((le_inv_comm₀ (by norm_num) he).mpr
    (by simpa [one_div] using se))
  have t := l.trans_le large
  let m := ⌊log e⁻¹ / log 2⌋₊ + 4
  have le : 8/e ≤ (2:ℝ)^m := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,div_eq_mul_inv,
      log_mul (by norm_num) (by positivity),show (8:ℝ)=2^3 by norm_num,log_pow]
    have z := (div_lt_iff₀ l).mp (Nat.lt_floor_add_one (log e⁻¹/log 2))
    unfold m; push_cast; linarith
  have upper : (m:ℝ)+2 ≤ 7/log 2*log e⁻¹ := by
    have z := (le_div_iff₀ l).mp (Nat.floor_le (div_nonneg t.le l.le))
    unfold m; push_cast; rw [div_mul_eq_mul_div,le_div_iff₀ l]; linarith
  have count : (worst e:ℝ) ≤ 256*(N:ℝ)*((m:ℝ)+2)^2 := by exact_mod_cast dyadic he le cpz
  have b := log_le_log (by positivity) count
  have f := log_le_log (by positivity) upper
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),log_pow] at b
  rw [log_mul (by positivity) (by positivity)] at f
  unfold overhead; push_cast at b; linarith

theorem transfer {a : ℝ} (lines : LineExponent a) (lower : PanelLower a) :
    Tendsto (fun e : ℝ => log (worst e) / log e⁻¹) (𝓝[>] 0) (𝓝 a) := by
  have low (b : ℝ) (lt : b < a) : ∀ᶠ e : ℝ in 𝓝[>] 0,
      0 < worst e ∧ 0 < log e⁻¹ ∧ b < log (worst e) / log e⁻¹ := by
    obtain ⟨c,bc,ca⟩ := exists_between lt
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1/4 by norm_num),lower c ca] with e he h
    obtain ⟨pos,l⟩ := h
    have u : 0 < log e⁻¹ := log_pos (one_lt_inv₀ he.1 |>.mpr (by linarith [he.2]))
    exact ⟨pos,u,(lt_div_iff₀ u).mpr ((mul_lt_mul_of_pos_right bc u).trans_le l)⟩
  refine tendsto_order.mpr ⟨fun b lt => (low b lt).mono fun _ h => h.2.2,fun b lt => ?_⟩
  obtain ⟨c,ac,cb⟩ := exists_between lt
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num),lines c ac,
    overhead_small.eventually (gt_mem_nhds (sub_pos.mpr cb)), low (a-1) (by linarith)] with e he h sm hw
  obtain ⟨N,pos,cpz,u⟩ := h
  change overhead (log e⁻¹)/log e⁻¹ < b-c at sm
  rw [div_lt_iff₀ hw.2.1] at sm ⊢
  linarith [log_upper he.1 he.2 pos cpz hw.1]

theorem lower_exponent : PanelLower (3/2) := trace_exponent TraceGrid.family

#print axioms lower_exponent
end
end ObjectiveTransport.Triple
