import SAE.Population

/-! Eliminate the entire learned decoder by completing a vector square. The
rank-one update below is the equality case, and is used to build an encoder. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q k : ℝ}

def denom (q : ℝ) (t : I → ℝ) := 1 + q * squares t

theorem denom_pos (hq : 0 < q) (t : I → ℝ) : 0 < denom q t :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq.le (squares_nn t))

namespace Plant
variable (P : Plant I E)

def risk (q : ℝ) (R : I → E) (t : I → ℝ) :=
  ∑ i, energy (P.D i - R i) + q * energy (P.y - decode R t)

def residual (q : ℝ) (t : I → ℝ) := (denom q t)⁻¹ • (P.y - decode P.D t)

def rotate (q : ℝ) (t : I → ℝ) (i : I) := P.D i + (q * t i) • P.residual q t

theorem residual_eq (hq : 0 < q) (t : I → ℝ) :
    denom q t • P.residual q t = P.y - decode P.D t := by
  rw [residual, smul_inv_smul₀ (denom_pos hq t).ne']

theorem rotate_joint (hq : 0 < q) (t : I → ℝ) :
    P.y - decode (P.rotate q t) t = P.residual q t := by
  have hd : decode (P.rotate q t) t = decode P.D t + (q * squares t) • P.residual q t := by
    unfold decode rotate squares
    simp_rw [smul_add, smul_smul, show ∀ a : ℝ, a * (q * a) = q * a ^ 2 from fun a => by ring]
    rw [sum_add_distrib, mul_sum, sum_smul]
  rw [hd, ← sub_sub, ← P.residual_eq hq, denom, add_smul, one_smul, add_sub_cancel_right]

private theorem sum_shift (q : ℝ) (R : I → E) (t : I → ℝ) (v : E) :
    ∑ i, energy ((P.D i + (q * t i) • v) - R i) =
      (∑ i, energy (P.D i - R i)) +
      2 * q * (⟪decode P.D t, v⟫_ℝ - ⟪decode R t, v⟫_ℝ) + q^2 * squares t * energy v := by
  unfold decode squares
  simp only [sum_inner, real_inner_smul_left, ← sum_sub_distrib, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [energy, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm v (P.D i), real_inner_comm v (R i)]
  ring

/-- Exact residual identity, including all the discarded nonnegative terms. -/
theorem pythagoras (hq : 0 < q) (R : I → E) (t : I → ℝ) :
    P.risk q R t * denom q t - q * energy (P.y - decode P.D t) =
    ((∑ i, energy (P.rotate q t i - R i)) +
      q * energy (P.y - decode R t - P.residual q t)) * denom q t := by
  let v := P.residual q t
  have hr : ⟪P.y, v⟫_ℝ - ⟪decode P.D t, v⟫_ℝ = denom q t * energy v := by
    rw [← inner_sub_left, ← P.residual_eq hq, real_inner_smul_left]; rfl
  rw [← P.residual_eq hq, energy_smul, risk]
  unfold rotate
  rw [P.sum_shift]
  rw [energy_sub (P.y - decode R t) _, inner_sub_left]
  change _ - q * (_ * energy v) = _
  unfold denom at *
  change ⟪P.y, P.residual q t⟫_ℝ - ⟪decode P.D t, P.residual q t⟫_ℝ = _ at hr
  dsimp [v] at *
  rw [sub_eq_iff_eq_add.mp hr]; ring

theorem decoder_bound (hq : 0 < q) (R : I → E) (t : I → ℝ) :
    q * energy (P.y - decode P.D t) ≤ P.risk q R t * denom q t := by
  rw [← sub_nonneg, P.pythagoras hq]
  exact mul_nonneg (add_nonneg (sum_nonneg fun _ _ => energy_nn _)
    (mul_nonneg hq.le (energy_nn _))) (denom_pos hq t).le

theorem decoder_tight (hq : 0 < q) (R : I → E) (t : I → ℝ) :
    q * energy (P.y - decode P.D t) = P.risk q R t * denom q t ↔ R = P.rotate q t := by
  rw [eq_comm, ← sub_eq_zero, P.pythagoras hq, mul_eq_zero_iff_right (denom_pos hq t).ne']
  constructor
  · intro h
    have hs : ∑ i, energy (P.rotate q t i - R i) = 0 := by
      have he := mul_nonneg hq.le (energy_nn (P.y - decode R t - P.residual q t))
      exact le_antisymm (by linarith only [h, he]) (sum_nonneg fun _ _ => energy_nn _)
    funext i
    have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => energy_nn (P.rotate q t i - R i))).mp hs i (mem_univ _)
    exact (sub_eq_zero.mp (energy_eq_zero.mp hi)).symm
  · rintro rfl; simp [P.rotate_joint hq]

namespace Slice
variable {P} (L : P.Slice q k)

theorem risk_le (R : I → E) (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (hk : (support t).card = k) :
    q * L.b ≤ P.risk q R t := by
  apply (mul_le_mul_iff_left₀ (denom_pos L.qp t)).mp
  rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (L.bound t ht hk) L.qp.le).trans
    (P.decoder_bound L.qp R t)

theorem risk_eq [DecidableEq I] (R : I → E) (t : I → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hk : (support t).card = k) (he : q * L.b = P.risk q R t) :
    R = P.rotate q t ∧ support t ⊆ P.S ∧ t = pulse (support t) L.z := by
  have h₁ : q * L.b * denom q t ≤ q * energy (P.y - decode P.D t) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (L.bound t ht hk) L.qp.le
  have h₂ := P.decoder_bound L.qp R t
  have h₃ := le_antisymm h₁ (by rw [he]; exact h₂)
  refine ⟨(P.decoder_tight L.qp R t).mp (by rw [← he, h₃]), L.tight t ht hk ?_⟩
  rw [mul_assoc] at h₃; exact mul_left_cancel₀ L.qp.ne' h₃

theorem risk_attained [DecidableEq I] {T : Finset I} (hT : T ⊆ P.S) (hk : T.card = k) :
    P.risk q (P.rotate q (pulse T L.z)) (pulse T L.z) = q * L.b := by
  apply mul_right_cancel₀ (denom_pos L.qp (pulse T L.z)).ne'
  rw [← (P.decoder_tight L.qp _ _).mpr rfl, ← L.attain hT hk, mul_assoc]; rfl

end Slice
end Plant

namespace Fit.Frame
variable [DecidableEq I] {P : Plant I E} {F : Fit I E} (H : F.Frame)

theorem loss_eq (P : Plant I E) (q l : ℝ) :
    F.loss P q l = Fintype.card I * l + P.risk q H.R H.t + q * l * (support H.t).card := by
  rw [F.decomposition, H.joint_decode, ← H.joint_card, Plant.risk]
  simp only [excess, l0Loss, H.row_decode, H.row_support, card_singleton, Nat.cast_one, mul_one,
    add_sub_cancel_right]; ring

theorem slice_le (L : P.Slice q k) (hk : (support H.t).card = k) (l : ℝ) :
    Fintype.card I * l + q * L.b + q * l * k ≤ F.loss P q l := by
  rw [H.loss_eq, hk]; linarith only [L.risk_le H.R H.t H.t_nn hk]

theorem slice_eq (L : P.Slice q k) (hk : (support H.t).card = k) (l : ℝ)
    (he : Fintype.card I * l + q * L.b + q * l * k = F.loss P q l) :
    H.R = P.rotate q H.t ∧ support H.t ⊆ P.S ∧ H.t = pulse (support H.t) L.z := by
  rw [H.loss_eq, hk] at he
  exact L.risk_eq H.R H.t H.t_nn hk (by linarith only [he])

end Fit.Frame
end SAE
