import SAE.Examples

/-! The one-joint benchmark: exact split measured in a calibrated coordinate.
The probe need be dual on the active block, not on the outside dictionary. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE
variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : Plant I E) {q z : ℝ} {T : Finset I} {j : I}

def Plant.meter (j : I) := P.B⁻¹ • (P.D j - (P.ρ / P.A) • P.y)

omit [Fintype I] [DecidableEq I] in
theorem Plant.meter_hit (hj : j ∈ P.S) : ⟪P.meter j,P.y⟫_ℝ = 1 := by
  rw [meter,real_inner_smul_left,inner_sub_left,real_inner_smul_left,P.hit_in hj,
    ← energy,P.energy_y]
  have h : P.A - P.ρ / P.A * (P.s * P.A) = P.B := by
    rw [show P.ρ / P.A * (P.s * P.A) = P.ρ * P.s by field_simp [P.A_pos.ne']]
    unfold A; ring
  rw [h,inv_mul_cancel₀ P.B_pos.ne']

theorem Plant.partition (hq : 0 < q) (hT : T ⊆ P.S) (hj : j ∈ P.S) (hm : j ∉ T) (z : ℝ) :
    let t := pulse T z
    let v := decode (P.rotate q t) t
    ⟪P.meter j,v⟫_ℝ = q * T.card * z^2 / (1 + q * T.card * z^2) ∧
    ⟪P.meter j,P.y - v⟫_ℝ = 1 / (1 + q * T.card * z^2) := by
  have miss : ⟪P.meter j,decode P.D (pulse T z)⟫_ℝ = 0 := by
    rw [decode_pulse,real_inner_smul_right,inner_sum]
    have zero (i) (hi : i ∈ T) : ⟪P.meter j,P.D i⟫_ℝ = 0 := by
      rw [meter,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
        P.block _ hj _ (by intro e; exact hm (e.symm ▸ hi)),real_inner_comm (P.D i) P.y,
        P.hit_in (hT hi),div_mul_cancel₀ _ P.A_pos.ne',sub_self,mul_zero]
    rw [sum_eq_zero zero,mul_zero]
  have hd : denom q (pulse T z) = 1 + q * T.card * z^2 := by
    simp [denom,squares,pulse,ite_pow,mul_assoc]
  have hp := denom_pos hq (pulse T z); rw [hd] at hp
  have h : ⟪P.meter j,P.y - decode (P.rotate q (pulse T z)) (pulse T z)⟫_ℝ =
      1 / (1 + q * T.card * z^2) := by
    rw [P.rotate_joint hq,residual,hd,real_inner_smul_right,inner_sub_right,
      P.meter_hit hj,miss]; ring
  refine ⟨?_,h⟩
  rw [inner_sub_right,P.meter_hit hj] at h
  have eq (a b : ℝ) (hab : 1 - a = b) : a = 1 - b := by linarith
  rw [eq _ _ h]; generalize q * (T.card:ℝ) * z^2 = x at hp ⊢
  apply (eq_div_iff hp.ne').mpr; rw [sub_mul,div_mul_cancel₀ _ hp.ne']; ring

namespace Example
theorem fractions :
    let G := Example.P.candidate (12/935) {0} one.z_ge
    ⟪Example.P.meter 1, decode G.atom G.joint⟫_ℝ = 33/1393 ∧
    ⟪Example.P.meter 1, Example.P.y - decode G.atom G.joint⟫_ℝ = 1360/1393 := by
  have h := Example.P.partition (q:=12/935) (by norm_num) (T:={0}) (by simp [Example.P])
    (j:=1) (by simp [Example.P]) (by simp) Example.one.z
  norm_num [Example.one] at h
  simpa [Plant.candidate,Example.one] using h
end Example
end SAE
