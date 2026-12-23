import Oversight.Channels
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# From a likelihood-ratio score to a stopping ROC scale

For a score f, charge each row its expectation of f(P/Q) under P.
A rate r with r f(T r) between 1/2 and 1 gives both halves of the ROC bound.
The converse splits at likelihood ratio T r; the construction realizes exactly
that ratio. The same argument applies to log and shifted positive powers.
-/
noncomputable section
namespace Oversight
open Filter Real Topology

/-- One ordered row cost. A zero-mass term contributes zero. -/
def rowCost (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  a * f (a / b) + (1 - a) * f ((1 - a) / (1 - b))

/-- Finite in both directions: supports must agree, including at the endpoints. -/
def pairLaw (f : ℝ → ℝ) (ε : ℝ) : Law := fun _ a b =>
  (a = 0 ↔ b = 0) ∧ (a = 1 ↔ b = 1) ∧ rowCost f a b ≤ ε ∧ rowCost f b a ≤ ε

structure RatioScore (f : ℝ → ℝ) : Prop where
  mono : ∀ {x y : ℝ}, 0 < x → x ≤ y → f x ≤ f y
  unit : f 1 = 0
  cont : ContinuousAt f 1
  floor : ∀ {x : ℝ}, 0 < x → x ≤ 1 → -1 ≤ x * f x

namespace RatioScore
variable {f : ℝ → ℝ} (hf : RatioScore f) {ε : ℝ}
include hf

theorem blind (hε : 0 ≤ ε) : Blind (pairLaw f ε) := by
  have diag (x : ℝ) : x * f (x / x) = 0 := by
    by_cases h : x = 0
    · simp [h]
    · rw [div_self h, hf.unit, mul_zero]
  intro p _ b _
  have h : rowCost f b b ≤ ε := by rwa [rowCost, diag, diag, add_zero]
  exact ⟨Iff.rfl, Iff.rfl, h, h⟩

private theorem term_floor {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hs : y = 0 → x = 0) : -1 ≤ x * f (x / y) := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  have yp := hy.lt_of_ne fun he => h.ne' (hs he.symm)
  exact (hf.floor h hx').trans (mul_le_mul_of_nonneg_left
    (hf.mono h ((le_div_iff₀ yp).2 (mul_le_of_le_one_right hx hy'))) hx)

private theorem upper {T : ℕ} {r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hx : 1 ≤ T * r) (hs : 1 / 2 ≤ r * f (T * r)) :
    Upper (pairLaw f ε) T (2 * (ε + 1) * r) := by
  have hr' : r ≤ 2 * (ε + 1) * r := le_mul_of_one_le_left hr.le (by linarith)
  constructor
  · rw [mul_comm] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right hr' (by positivity))
  intro p _ a ha b hb h
  have ht : 0 ≤ (T : ℝ) * b := mul_nonneg (by positivity) hb.1
  rcases le_or_gt a (T * r * b) with hsmall | hlarge
  · calc
      a ≤ T * r * b := hsmall
      _ = r * (T * b) := by ring
      _ ≤ _ := mul_le_mul hr' (by linarith) ht (hr.le.trans hr')
  have bp : 0 < b := hb.1.lt_of_ne fun he => by
    rw [← he, h.1.mpr he.symm, mul_zero] at hlarge
    exact lt_irrefl _ hlarge
  have hc := hf.term_floor (sub_nonneg.mpr ha.2) (sub_le_self 1 ha.1)
    (sub_nonneg.mpr hb.2) (sub_le_self 1 hb.1) fun e =>
      sub_eq_zero.mpr (h.2.1.mpr (sub_eq_zero.mp e).symm).symm
  have hbnd : a * f (T * r) ≤ ε + 1 := by
    have hu := h.2.2.1
    unfold rowCost at hu
    exact (mul_le_mul_of_nonneg_left (hf.mono (by linarith : 0 < T * r)
      ((le_div_iff₀ bp).2 hlarge.le)) ha.1).trans (by linarith)
  have hmain : a ≤ 2 * (ε + 1) * r := by
    linarith [mul_le_mul_of_nonneg_left hs ha.1, mul_le_mul_of_nonneg_right hbnd hr.le]
  exact hmain.trans (le_mul_of_one_le_right (hr.le.trans hr') (by linarith))

/-- Control the wait cost in both directions by picking one small constant. -/
private theorem small_mass (hε : 0 < ε) :
    ∃ d ∈ Set.Ioo (0 : ℝ) 1, d + f (1 / (1 - d)) ≤ ε := by
  have hcont : ContinuousAt (fun d : ℝ => 1 / (1 - d)) 0 := by fun_prop (disch := norm_num)
  have hc : ContinuousAt (fun d : ℝ => d + f (1 / (1 - d))) 0 :=
    continuousAt_id.add ((show ContinuousAt f (1 / (1 - (0 : ℝ))) by simpa using hf.cont).comp
      (f := fun d : ℝ => 1 / (1 - d)) hcont)
  have h := hc.eventually_lt (continuousAt_const (y := ε)) (by simpa [hf.unit] using hε)
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, d ∈ Set.Ioo (0 : ℝ) 1 ∧ d + f (1 / (1 - d)) ≤ ε := by
    filter_upwards [eventually_mem_nhdsWithin,
      (gt_mem_nhds zero_lt_one : Set.Iio (1 : ℝ) ∈ 𝓝 0) |>.filter_mono nhdsWithin_le_nhds,
      h.filter_mono nhdsWithin_le_nhds] with d hd hd' hcost
    exact ⟨⟨hd, hd'⟩, hcost.le⟩
  exact he.exists

private theorem row_bound {a b d r x : ℝ} (hd : d ∈ Set.Ioo (0 : ℝ) 1)
    (he : d + f (1 / (1 - d)) ≤ ε) (hr : r ≤ 1) (hx : 1 ≤ x) (hs : r * f x ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ d * r) (hb' : b ≤ d * r) (hab : a / b ≤ x) :
    rowCost f a b ≤ ε := by
  have hrd := mul_le_of_le_one_right hd.1.le hr
  have hap := sub_pos.mpr ((ha'.trans hrd).trans_lt hd.2)
  have hbp := sub_pos.mpr ((hb'.trans hrd).trans_lt hd.2)
  have hdp := sub_pos.mpr hd.2
  have hfx : 0 ≤ f x := hf.unit ▸ hf.mono zero_lt_one hx
  have hfd : 0 ≤ f (1 / (1 - d)) := by
    rw [← hf.unit]
    exact hf.mono zero_lt_one ((le_div_iff₀ hdp).2 (by linarith [hd.1]))
  apply le_trans _ he
  apply add_le_add
  · calc
      a * f (a / b) ≤ d * r * f x := mul_le_mul_of_nonneg ha' (hf.mono (div_pos ha hb) hab) ha.le hfx
      _ ≤ d := by rw [mul_assoc]; exact mul_le_of_le_one_right hd.1.le hs
  · apply le_trans (mul_le_mul_of_nonneg_left (hf.mono (div_pos hap hbp)
      (div_le_div₀ zero_le_one (sub_le_self 1 ha.le) hdp (sub_le_sub_left (hb'.trans hrd) 1))) hap.le)
    exact mul_le_of_le_one_left hfd (sub_le_self 1 ha.le)

private theorem lower {T : ℕ} {d r : ℝ} (hd : d ∈ Set.Ioo (0 : ℝ) 1)
    (he : d + f (1 / (1 - d)) ≤ ε) (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hx : 1 ≤ T * r) (hs : r * f (T * r) ≤ 1) : Lower (pairLaw f ε) T (d * r) := by
  intro c hc
  let a := c * (d * r)
  let b := a / (T * r)
  have hap : 0 < a := mul_pos hc.1 (mul_pos hd.1 hr.1)
  have hxp : 0 < T * r := zero_lt_one.trans_le hx
  have hbp : 0 < b := div_pos hap hxp
  have hba : b ≤ a := div_le_self hap.le hx
  have ha := mul_le_of_le_one_left (mul_pos hd.1 hr.1).le hc.2.le
  have ha1 : a < 1 := (ha.trans (mul_le_of_le_one_right hd.1.le hr.2)).trans_lt hd.2
  have hb1 := hba.trans_lt ha1
  refine ⟨a, ⟨hap.le, ha1.le⟩, b, ⟨hbp.le, hb1.le⟩, le_rfl, ?_, ?_⟩
  · have hT : 0 < (T : ℝ) := pos_of_mul_pos_left hxp hr.1.le
    have hrp := hr.1
    calc
      (T : ℝ) * b = c * d := by unfold b a; field_simp
      _ ≤ c := mul_le_of_le_one_right hc.1.le hd.2.le
  intro p _
  refine ⟨iff_of_false hap.ne' hbp.ne', iff_of_false ha1.ne hb1.ne,
    hf.row_bound hd he hr.2 hx hs hap hbp ha (hba.trans ha) ?_,
    hf.row_bound hd he hr.2 hx hs hbp hap (hba.trans ha) ha ?_⟩
  · exact (div_le_iff₀ hbp).2 (by unfold b; rw [mul_div_cancel₀ a hxp.ne'])
  · exact (div_le_one_of_le₀ hba hap.le).trans hx

theorem scale {r : ℕ → ℝ} (hε : 0 < ε)
    (hr : ∀ᶠ T in atTop, r T ∈ Set.Ioc (0 : ℝ) 1 ∧ 1 ≤ T * r T ∧
      r T * f (T * r T) ∈ Set.Icc (1 / 2 : ℝ) 1) : HasScale (pairLaw f ε) r := by
  obtain ⟨d, hd, he⟩ := hf.small_mass hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr
  refine ⟨d, hd.1, 2 * (ε + 1), by positivity, N, ?_⟩
  intro T hT
  obtain ⟨hp, hx, hs⟩ := hN T hT
  exact ⟨hp.1, hf.upper hε hp.1 hx hs.1, hf.lower hd he hp hx hs.2⟩
end RatioScore

/-- Both ordered Bernoulli KL divergences are at most ε nats. -/
def klLaw := pairLaw log

private theorem log_score : RatioScore log where
  mono := log_le_log
  unit := log_one
  cont := continuousAt_log one_ne_zero
  floor := by
    intro x hx _
    have h := negMulLog_le_one_sub_self hx.le
    unfold negMulLog at h
    linarith

theorem kl_blind {ε : ℝ} (hε : 0 ≤ ε) : Blind (klLaw ε) := log_score.blind hε

theorem kl_scale {ε : ℝ} (hε : 0 < ε) : HasScale (klLaw ε) (fun T => 1 / log T) := by
  apply log_score.scale hε
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with T hT
  change 1 ≤ log (T : ℝ) at hT
  have hl := zero_lt_one.trans_le hT
  have ht := log_le_self (Nat.cast_nonneg T : 0 ≤ (T : ℝ))
  have hp := hl.trans_le ht
  have hlog : log (log T) ≤ log T / 2 := by
    have h := log_le_sub_one_of_pos (half_pos hl)
    rw [log_div hl.ne' (by norm_num)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨⟨one_div_pos.mpr hl, one_div_le_one_div_of_le zero_lt_one hT |>.trans (by norm_num)⟩, ?_, ?_⟩
  · rw [← mul_div_assoc, mul_one]
    exact (one_le_div hl).2 ht
  · rw [← mul_div_assoc, mul_one, log_div hp.ne' hl.ne', one_div (log T), inv_mul_eq_div]
    exact ⟨(le_div_iff₀ hl).2 (by linarith), (div_le_iff₀ hl).2 (by linarith [log_nonneg hT])⟩

end Oversight
