import SAE.Penalty

/-! Amortization costs zero on this population. Each row first distinguishes
its own singleton after removing the joint direction. An affine correction
controls the firing on the joint event without increasing any off-target score. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE.Plant
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : Plant I E) {q k z : ℝ}

theorem hit_lower (i : I) : P.ρ * P.s ≤ ⟪P.D i, P.y⟫_ℝ := by
  classical rw [P.hit]; split <;> linarith [P.B_pos]

/-- A row that sees the singleton but annihilates the joint observation. -/
theorem probe (i : I) : ∃ u : E, ⟪u, P.D i⟫_ℝ = 1 ∧ ⟪u, P.y⟫_ℝ = 0 ∧
    ∀ j, j ≠ i → ⟪u, P.D j⟫_ℝ < 1 := by
  have hs : 0 < P.s := by linarith [P.s_ge]
  have ha := P.A_pos
  let c := ⟪P.D i, P.y⟫_ℝ / (P.s * P.A)
  let v := P.D i - c • P.y
  have hc : 0 ≤ c := div_nonneg ((mul_nonneg P.rho_nn hs.le).trans (P.hit_lower _)) (by positivity)
  have hcs : c * P.s ≤ 1 := by
    apply (mul_le_mul_iff_left₀ ha).mp
    rw [mul_assoc, one_mul, show c * (P.s * P.A) = ⟪P.D i, P.y⟫_ℝ from
      div_mul_cancel₀ _ (by positivity)]
    exact P.hit_le i
  have ht : c * P.B < P.B := by
    have : c < 1 := by nlinarith [P.s_ge]
    exact mul_lt_of_lt_one_left P.B_pos this
  have hv (j : I) : ⟪v, P.D j⟫_ℝ = ⟪P.D i, P.D j⟫_ℝ - c * ⟪P.D j, P.y⟫_ℝ := by
    rw [show v = P.D i - c • P.y from rfl, inner_sub_left, real_inner_smul_left, real_inner_comm _ P.y]
  have hp : 0 < ⟪v, P.D i⟫_ℝ := by
    rw [hv, P.self]
    have hr := mul_le_mul_of_nonneg_right hcs P.rho_nn
    have hi := mul_le_mul_of_nonneg_left (P.hit_le i) hc
    unfold A at hi; unfold B at hi ht; linarith
  have hy : ⟪v, P.y⟫_ℝ = 0 := by
    have he : ⟪P.y, P.y⟫_ℝ = P.s * P.A := P.energy_y
    unfold v c; rw [inner_sub_left, real_inner_smul_left, he, div_mul_cancel₀ _ (by positivity), sub_self]
  refine ⟨(⟪v, P.D i⟫_ℝ)⁻¹ • v, ?_, ?_, ?_⟩
  · rw [real_inner_smul_left, inv_mul_cancel₀ hp.ne']
  · rw [real_inner_smul_left, hy, mul_zero]
  intro j hj
  rw [real_inner_smul_left, inv_mul_lt_iff₀ hp, mul_one, hv, hv, P.self]
  have ho := mul_le_mul_of_nonneg_left (P.hit_lower j) hc
  by_cases hi : i ∈ P.S
  · rw [P.block i hi j (Ne.symm hj), P.hit_in hi]
    unfold A B; unfold B at ht; linarith
  · rw [P.hit_out hi]; linarith [P.hi i j (Ne.symm hj), P.mu_lt]

variable [DecidableEq I]

/-- A common set of affine scores works for both hard thresholds and Top-1. -/
theorem scores {T : Finset I} (hT : T ⊆ P.S) (hz : 1 ≤ z) (i : I) :
    ∃ (w : E) (b : ℝ), ⟪w, P.D i⟫_ℝ + b = 1 ∧
      (∀ j, j ≠ i → ⟪w, P.D j⟫_ℝ + b < 1) ∧ ⟪w, P.y⟫_ℝ + b = pulse T z i := by
  obtain ⟨v, hv, hy, ho⟩ := P.probe i
  by_cases hi : i ∈ T
  · let r := z / (P.s * P.A - P.A)
    have hd : 0 < P.s * P.A - P.A := by nlinarith [P.s_ge, P.A_pos]
    have hr : 0 ≤ r := div_nonneg (by linarith) hd.le
    refine ⟨v + r • P.y, -(r * P.A), ?_, ?_, ?_⟩
    · rw [inner_add_left, real_inner_smul_left, hv, real_inner_comm _ P.y, P.hit_in (hT hi)]; ring
    · intro j hj
      rw [inner_add_left, real_inner_smul_left, real_inner_comm _ P.y]
      linarith [mul_le_mul_of_nonneg_left (P.hit_le j) hr, ho j hj]
    · rw [inner_add_left, real_inner_smul_left, hy, show ⟪P.y, P.y⟫_ℝ = _ from P.energy_y,
        pulse, if_pos hi]; linarith only [show r * (P.s * P.A - P.A) = z from div_mul_cancel₀ _ hd.ne']
  · exact ⟨v, 0, by simpa using hv, by simpa using ho, by simpa [pulse, hi] using hy⟩

variable [Fintype I]

/-- Candidate with a specified joint support T. -/
def candidate (q : ℝ) (T : Finset I) (hz : 1 ≤ z) : Fit I E where
  atom := P.rotate q (pulse T z)
  anchor := fun i j => if i = j then 1 else 0
  joint := pulse T z
  anchor_nn := by intros; split <;> norm_num
  joint_nn := by intro; unfold pulse; split <;> linarith

def chart (q : ℝ) (T : Finset I) (hz : 1 ≤ z) : (P.candidate q T hz).Frame where
  e := Equiv.refl I
  a := fun _ => 1
  pos := fun _ => zero_lt_one
  rows := fun _ _ => rfl

@[simp] theorem chart_t (q : ℝ) (T : Finset I) (hz : 1 ≤ z) :
    (P.chart q T hz).t = pulse T z := by ext; simp [Fit.Frame.t, chart, candidate]

@[simp] theorem chart_R (q : ℝ) (T : Finset I) (hz : 1 ≤ z) :
    (P.chart q T hz).R = P.rotate q (pulse T z) := by ext; simp [Fit.Frame.R, chart, candidate]

private theorem threshold (i : I) (f : I → ℝ) (h : ∀ j, j ≠ i → f j < 1) :
    ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ ∀ j, j ≠ i → f j ≤ θ := by
  classical
  let U := insert 0 ((univ.erase i).image f)
  have hmem : (0 : ℝ) ∈ U := mem_insert_self ..
  obtain ⟨θ, hθ, hmax⟩ := exists_max_image U id ⟨0, hmem⟩
  refine ⟨θ, hmax _ hmem, ?_, fun j hj => hmax _ (mem_insert_of_mem (mem_image_of_mem f
    (mem_erase.mpr ⟨hj, mem_univ _⟩)))⟩
  rcases mem_insert.mp hθ with h0 | h'
  · exact h0.trans_lt zero_lt_one
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp h'; exact h j (mem_erase.mp hj).1

theorem candidate_jump (q : ℝ) {T : Finset I} (hT : T ⊆ P.S) (hz : 1 ≤ z) :
    (P.candidate q T hz).Jump P := by
  intro i
  obtain ⟨w, b, hi, ho, hy⟩ := P.scores hT hz i
  obtain ⟨θ, h0, h1, hm⟩ := threshold i _ ho
  refine ⟨w, b, θ, h0, ?_, ?_⟩
  · intro j
    change jump θ _ = if j = i then 1 else 0
    by_cases he : j = i
    · subst j; rw [hi, jump, if_pos h1, if_pos rfl]
    · rw [if_neg he, jump, if_neg (not_lt.mpr (hm j he))]
  · rw [hy]; change jump θ _ = pulse T z i
    unfold jump pulse; by_cases ht : i ∈ T
    · simp [ht, h1.trans_le hz]
    · simp [ht, not_lt.mpr h0]

namespace Slice
variable {P} (L : P.Slice q k)

/-- The lower bound for a k-code is attained for *every* k-subset of S. -/
theorem candidate_loss {T : Finset I} (hT : T ⊆ P.S) (hk : T.card = k) (l : ℝ) :
    (P.candidate q T L.z_ge).loss P q l = Fintype.card I * l + q * L.b + q * l * k := by
  rw [(P.chart q T L.z_ge).loss_eq, chart_R, chart_t, support_pulse T L.zp.ne', hk,
    L.risk_attained hT hk]

end Slice

/-- The planted fit is attainable even with overcomplete dictionaries. -/
theorem planted_fit {q : ℝ} (hq : 0 < q) (l : ℝ) :
    ∃ F : Fit I E, F.Jump P ∧ F.Recovers P ∧ F.loss P q l = P.planted q l := by
  let L := P.full hq
  refine ⟨P.candidate q P.S L.z_ge, P.candidate_jump q (Subset.refl _) _,
    ⟨P.chart q P.S L.z_ge, ?_, P.chart_t q P.S L.z_ge⟩, ?_⟩
  · rw [P.chart_R]; funext i
    change P.rotate q (pulse P.S 1) i = P.D i
    simp [rotate, residual, P.ground.2]
  · rw [L.candidate_loss (Subset.refl _) rfl, planted]; change _ + q * 0 + _ = _; ring

end SAE.Plant
