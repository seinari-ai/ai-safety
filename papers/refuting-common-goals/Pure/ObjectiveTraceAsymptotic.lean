import Pure.ObjectiveTriple
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Unbounded degrees and integer box sizes imply the all-small-margins
lower exponent. Constants can depend arbitrarily on the degree. -/
namespace ObjectiveTransport.Triple
open Real Filter Topology
noncomputable section

def PanelLower (a : ℝ) := ∀ b < a, ∀ᶠ e : ℝ in 𝓝[>] 0,
  0 < worst e ∧ b*log e⁻¹ ≤ log (worst e)

def Families := ∀ D : ℕ, ∃ d C : ℕ, D ≤ d ∧ 0 < C ∧ ∀ m : ℕ, 0 < m →
  ∀ e : ℝ, 0 < e → 24*e ≤ 1/(4*((C:ℝ)*m)^2)^d → m^(3*d-4) ≤ C*worst e

theorem chooseSize {L A : ℝ} {d : ℕ} (hd : 0 < d) (hl : A ≤ L) :
    ∃ m : ℕ, 0 < m ∧ 2*d*log m ≤ L-A ∧ L-A-2*d*log 2 ≤ 2*d*log m := by
  let t := (L-A)/(2*d)
  let m := ⌊exp t⌋₊
  have pos : 0 < m := Nat.floor_pos.mpr (one_le_exp (by unfold t; exact div_nonneg (by linarith) (by positivity)))
  have u : log m ≤ t := (log_le_log (by positivity) (Nat.floor_le (exp_pos t).le)).trans (log_exp t).le
  have a : (1:ℝ) ≤ m := by exact_mod_cast pos
  have l : t ≤ log 2 + log m := by
    rw [← log_mul (by norm_num) (by positivity),← exp_le_exp,exp_log (by positivity)]
    have r : exp t < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  unfold t at l u
  rw [div_le_iff₀ (by positivity)] at l
  rw [le_div_iff₀ (by positivity)] at u
  exact ⟨m,pos,by linarith,by linarith⟩

def loss (C d : ℕ) := log 24 + d*(log 4+2*log C)

theorem room {C d m : ℕ} {e : ℝ} (hc : 0 < C) (hm : 0 < m) (he : 0 < e)
    (bound : 2*d*log m ≤ log e⁻¹-loss C d) : 24*e ≤ 1/(4*((C:ℝ)*m)^2)^d := by
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) he.ne',
    one_div,log_inv,log_pow,log_mul (by norm_num) (by positivity),log_pow,
    log_mul (by positivity) (by positivity)]
  rw [log_inv,loss] at bound
  push_cast; linarith

/-- A degree-d family with a fixed count deficit ℓ gives exponent a/2.
Arbitrary dimension-dependent constants are permitted. -/
theorem trace_growth (W : ℝ → ℕ) (a ℓ : ℕ) (ha : 1 ≤ a)
    (family : ∀ D : ℕ, ∃ d C : ℕ, D ≤ d ∧ 0 < C ∧ ∀ m : ℕ, 0 < m →
      ∀ e : ℝ, 0 < e → 24*e ≤ 1/(4*((C:ℝ)*m)^2)^d → m^(a*d-ℓ) ≤ C*W e) :
    ∀ b < (a:ℝ)/2, ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < W e ∧ b*log e⁻¹ ≤ log (W e) := by
  intro b hb
  obtain ⟨D,hD⟩ := exists_nat_gt ((ℓ:ℝ)/(a-2*b))
  obtain ⟨d,C,hd,hc,ex⟩ := family (D+ℓ+1)
  have hd' : 0 < d := by omega
  have uD : (D:ℝ) ≤ d := by exact_mod_cast (show D ≤ d by omega)
  have gap : 0 < ((a*d-ℓ:ℕ):ℝ)-2*d*b := by
    rw [Nat.cast_sub (show ℓ ≤ a*d from le_trans (by omega : ℓ ≤ d) (Nat.le_mul_of_pos_left d ha))]; push_cast
    rw [div_lt_iff₀ (by linarith : 0 < (a:ℝ)-2*b)] at hD
    linarith [mul_le_mul_of_nonneg_right uD (show 0 ≤ (a:ℝ)-2*b by linarith)]
  let r : ℝ := (a*d-ℓ:ℕ)
  let A := loss C d
  have t : Tendsto (fun e : ℝ => log e⁻¹) (𝓝[>] 0) atTop := tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, t.eventually (eventually_ge_atTop A),
    t.eventually (eventually_ge_atTop ((r*(A+2*d*log 2)+2*d*log C)/(r-2*d*b)))] with e he h l
  change 0 < e at he
  change A ≤ log e⁻¹ at h
  change (r*(A+2*d*log 2)+2*d*log C)/(r-2*d*b) ≤ log e⁻¹ at l
  rw [div_le_iff₀ gap] at l
  obtain ⟨m,hm,up,lo⟩ := chooseSize hd' h
  have count := ex m hm e he (room hc hm he up)
  have pos : 0 < C*W e := lt_of_lt_of_le (by positivity) count
  have pw : 0 < W e := Nat.pos_of_mul_pos_left pos
  have rwc : (m:ℝ)^(a*d-ℓ) ≤ C*(W e:ℝ) := by exact_mod_cast count
  have cl := log_le_log (by positivity) rwc
  rw [log_pow,log_mul (by positivity) (by positivity)] at cl
  refine ⟨pw,le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < 2*d)⟩
  have h1 := mul_le_mul_of_nonneg_left lo (show 0 ≤ r by unfold r; positivity)
  have h2 := mul_le_mul_of_nonneg_left cl (show (0:ℝ) ≤ 2*d by positivity)
  unfold r at *; linarith

theorem trace_exponent (family : Families) : PanelLower (3/2) := by
  simpa [PanelLower] using trace_growth worst 3 4 (by decide) family

#print axioms trace_exponent
end
end ObjectiveTransport.Triple
