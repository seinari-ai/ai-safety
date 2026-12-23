import SAE.Examples

/-! Identical dimension, width, sparsity, dictionary, support distribution,
co-occurrence and penalty can give opposite answers. A common positive
rescaling of the nonzero coefficients suffices. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE
section Scale
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Plant I E} {a q l : ℝ}

theorem amplification (D : I → E) (z : I → ℝ) (ha : 0 < a) :
    support (fun i => a * z i) = support z ∧
    decode D (fun i => a * z i) = a • decode D z := by
  constructor
  · ext i; simp [ha.ne']
  · simp [decode, smul_sum, smul_smul]

namespace Fit
variable (F : Fit I E)

/-- Use decoder coordinates in units of a; the physical columns are a • atom.
Every decoder can be written this way when a > 0. -/
def scaleLoss (P : Plant I E) (a q l : ℝ) :=
    (∑ i, l0Loss (fun j => a • F.atom j) (a • P.D i) (F.anchor i) l) +
    q * l0Loss (fun j => a • F.atom j) (a • P.y) F.joint l

def scaleJump (P : Plant I E) (a : ℝ) := ∀ j, ∃ (w : E) (b θ : ℝ), 0 ≤ θ ∧
    (∀ i, jump θ (⟪w, a • P.D i⟫_ℝ + b) = F.anchor i j) ∧
    jump θ (⟪w, a • P.y⟫_ℝ + b) = F.joint j

def scaleOptimal (P : Plant I E) (a q l : ℝ) :=
  F.scaleJump P a ∧ ∀ G : Fit I E, G.scaleJump P a → F.scaleLoss P a q l ≤ G.scaleLoss P a q l

omit [Fintype I] in
theorem scale_jump_iff (ha : 0 < a) : F.scaleJump P a ↔ F.Jump P := by
  constructor
  · intro h j; obtain ⟨w, b, θ, hp, hs, hy⟩ := h j
    refine ⟨a • w, b, θ, hp, ?_, ?_⟩
    · simpa only [real_inner_smul_left, real_inner_smul_right] using hs
    · simpa only [real_inner_smul_left, real_inner_smul_right] using hy
  · intro h j; obtain ⟨w, b, θ, hp, hs, hy⟩ := h j
    have hw (x : E) : ⟪a⁻¹ • w, a • x⟫_ℝ = ⟪w, x⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ ha.ne']
    exact ⟨a⁻¹ • w, b, θ, hp, fun i => by rw [hw, hs], by rw [hw, hy]⟩

theorem scale_loss_eq (P : Plant I E) (ha : 0 < a) (q l : ℝ) :
    F.scaleLoss P a q l = a^2 * F.loss P q (l / a^2) := by
  have hd (z : I → ℝ) : decode (fun i => a • F.atom i) z = a • decode F.atom z := by
    unfold decode; rw [smul_sum]; exact sum_congr rfl fun _ _ => smul_comm ..
  have step (x : E) (z : I → ℝ) :
      l0Loss (fun i => a • F.atom i) (a • x) z l = a^2 * l0Loss F.atom x z (l/a^2) := by
    rw [l0Loss, l0Loss, hd, ← smul_sub, energy_smul]
    field_simp
  unfold scaleLoss loss; simp_rw [step, ← mul_sum]; ring

theorem scale_opt_iff (ha : 0 < a) : F.scaleOptimal P a q l ↔ F.Optimal P q (l / a^2) := by
  unfold scaleOptimal Optimal
  simp_rw [scale_jump_iff _ ha, scale_loss_eq _ _ ha, mul_le_mul_iff_right₀ (pow_pos ha 2)]

end Fit
end Scale

/-- The active block is independent even when the full dictionary is not. -/
theorem Plant.independent {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Plant I E) : LinearIndependent ℝ (fun i : ↥P.S => P.D i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro z hz i
  have hsum : ∑ j, z j = 0 := by
    have h : ⟪∑ j, z j • P.D j, P.y⟫_ℝ = 0 := by rw [hz, inner_zero_left]
    simp_rw [sum_inner, real_inner_smul_left, fun j : ↥P.S => P.hit_in j.property, ← sum_mul] at h
    exact (mul_eq_zero.mp h).resolve_right P.A_pos.ne'
  have hdot (j : ↥P.S) : ⟪P.D j, P.D i⟫_ℝ = P.ρ + if j = i then P.B else 0 := by
    by_cases he : j = i
    · subst j; rw [P.self, if_pos rfl, Plant.B]; ring
    · rw [if_neg he, add_zero, P.block j j.property i (fun h => he (Subtype.ext h))]
  have h : ⟪∑ j, z j • P.D j, P.D i⟫_ℝ = 0 := by rw [hz, inner_zero_left]
  simp only [sum_inner, real_inner_smul_left, hdot, mul_add, mul_ite, mul_zero,
    sum_add_distrib, ← sum_mul, hsum, zero_mul, zero_add, sum_ite_eq', mem_univ, if_true] at h
  exact (mul_eq_zero.mp h).resolve_right P.B_pos.ne'

theorem Plant.dimension {d m : ℕ} (P : Plant (Fin m) (EuclideanSpace ℝ (Fin d))) :
    P.S.card ≤ min d m := by
  refine le_min ?_ ?_
  · simpa using P.independent.fintype_card_le_finrank
  · simpa using card_le_univ P.S

namespace Example

/-- μ, ρ, S, q, λ and the full matrix D agree in both populations. At scale
1 all optimizers absorb; at scale 11/10 they all recover. -/
theorem scale_flip :
    (∃ F : Fit Label Space, F.scaleOptimal P 1 (12/935) (43/50)) ∧
    (∀ F : Fit Label Space, F.scaleOptimal P 1 (12/935) (43/50) → F.Absorbs P ∧ ¬ F.OnRays P) ∧
    (∃ G : Fit Label Space, G.scaleOptimal P (11/10) (12/935) (43/50)) ∧
    (∀ G : Fit Label Space, G.scaleOptimal P (11/10) (12/935) (43/50) → G.Recovers P) := by
  simp_rw [Fit.scale_opt_iff _ (show (0 : ℝ) < 1 by norm_num), Fit.scale_opt_iff _
    (show (0 : ℝ) < 11/10 by norm_num), one_pow, div_one, show (43/50 : ℝ) / (11/10)^2 = 86/121 by norm_num]
  have W : P.Window (12/935) (86/121) := by constructor <;> norm_num
  exact ⟨(P.exact_phase aboveWindow).1, fun F h => (high F h).2, (P.exact_phase W).1,
    fun G h => (P.recovering W (by norm_num [Plant.phase, Plant.B]) G h).1⟩

end Example
end SAE
