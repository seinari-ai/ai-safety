import SAE.Threshold

/-! A Gram lower bound sharp on the active block. Equality includes the
support, not just the optimal value. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mass (t : I → ℝ) := ∑ i, t i
def squares (t : I → ℝ) := ∑ i, (t i)^2

theorem squares_nn (t : I → ℝ) : 0 ≤ squares t := sum_nonneg fun _ _ => sq_nonneg _

namespace Plant
variable (P : Plant I E)

omit [Fintype I] in
@[simp] theorem self (i : I) : ⟪P.D i, P.D i⟫_ℝ = 1 := P.unit i

omit [Fintype I] in
theorem block_sum [DecidableEq I] {T : Finset I} (hT : T ⊆ P.S) (i : I) :
    ⟪P.D i, ∑ j ∈ T, P.D j⟫_ℝ = P.ρ * T.card + if i ∈ T then P.B else 0 := by
  rw [inner_sum]
  have h : ∀ j ∈ T, ⟪P.D i, P.D j⟫_ℝ = P.ρ + if i = j then P.B else 0 := by
    intro j hj; by_cases e : i = j
    · subst j; rw [P.self, if_pos rfl, B]; ring
    · rw [if_neg e, add_zero, real_inner_comm, P.block j (hT hj) i (Ne.symm e)]
  rw [sum_congr rfl h, sum_add_distrib]; simp [mul_comm]

omit [Fintype I] in
theorem hit [DecidableEq I] (i : I) : ⟪P.D i, P.y⟫_ℝ = P.ρ * P.s + if i ∈ P.S then P.B else 0 := by
  exact P.block_sum (Subset.refl P.S) i

omit [Fintype I] in
theorem hit_in {i : I} (hi : i ∈ P.S) : ⟪P.D i, P.y⟫_ℝ = P.A := by
  classical rw [P.hit, if_pos hi, add_comm]; rfl

omit [Fintype I] in
theorem hit_out {i : I} (hi : i ∉ P.S) : ⟪P.D i, P.y⟫_ℝ = P.ρ * P.s := by
  classical rw [P.hit, if_neg hi, add_zero]

omit [Fintype I] in
theorem hit_le (i : I) : ⟪P.D i, P.y⟫_ℝ ≤ P.A := by
  by_cases h : i ∈ P.S
  · exact (P.hit_in h).le
  · rw [P.hit_out h, A]; linarith [P.B_pos]

omit [Fintype I] in
theorem hit_eq {i : I} (h : ⟪P.D i, P.y⟫_ℝ = P.A) : i ∈ P.S := by
  by_contra hn; rw [P.hit_out hn, A] at h; linarith [P.B_pos]

omit [Fintype I] in
theorem energy_y : energy P.y = P.s * P.A := by
  change ⟪∑ i ∈ P.S, P.D i, P.y⟫_ℝ = _
  rw [sum_inner, sum_congr rfl (fun i hi => P.hit_in hi)]
  simp [s]

theorem gram_row (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (i : I) :
    P.ρ * mass t + P.B * t i ≤ ⟪P.D i, decode P.D t⟫_ℝ := by
  classical
  have h : ∀ j ∈ (univ : Finset I), P.ρ * t j + (if j = i then P.B * t i else 0) ≤
      ⟪P.D i, t j • P.D j⟫_ℝ := by
    intro j _; rw [real_inner_smul_right]; by_cases he : j = i
    · subst j; rw [if_pos rfl, P.self, B]; linarith
    · rw [if_neg he, add_zero, mul_comm P.ρ]; exact mul_le_mul_of_nonneg_left (P.lo i j (Ne.symm he)) (ht j)
  rw [decode, inner_sum]; simpa [sum_add_distrib, ← mul_sum, mass] using sum_le_sum h

theorem gram (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) :
    P.ρ * (mass t)^2 + P.B * squares t ≤ energy (decode P.D t) := by
  calc
    _ = ∑ i, t i * (P.ρ * mass t + P.B * t i) := by
      simp_rw [mul_add, show ∀ a : ℝ, a * (P.B * a) = P.B * a ^ 2 from fun a => by ring]
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]; unfold squares mass; ring
    _ ≤ ∑ i, t i * ⟪P.D i, decode P.D t⟫_ℝ :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (P.gram_row t ht i) (ht i)
    _ = _ := by simp only [energy, decode, sum_inner, real_inner_smul_left]

theorem cross (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ⟪P.y, decode P.D t⟫_ℝ ≤ P.A * mass t := by
  rw [real_inner_comm, decode, sum_inner, mass, mul_sum]
  exact sum_le_sum fun i _ => by
    rw [real_inner_smul_left, mul_comm P.A]; exact mul_le_mul_of_nonneg_left (P.hit_le i) (ht i)

theorem cross_eq (t : I → ℝ) (ht : ∀ i, 0 ≤ t i)
    (h : ⟪P.y, decode P.D t⟫_ℝ = P.A * mass t) : support t ⊆ P.S := by
  rw [real_inner_comm, decode, sum_inner, mass, mul_sum] at h
  have hz : ∑ i, t i * (P.A - ⟪P.D i, P.y⟫_ℝ) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib, mul_comm _ P.A]; simp_rw [real_inner_smul_left] at h; exact sub_eq_zero.mpr h.symm
  have hall := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (ht i)
    (sub_nonneg.mpr (P.hit_le i)))).mp hz
  intro i hi
  exact P.hit_eq (sub_eq_zero.mp ((mul_eq_zero.mp (hall i (mem_univ i))).resolve_left
    (mem_support.mp hi))).symm

omit [Fintype I] in
theorem energy_block {T : Finset I} (hT : T ⊆ P.S) :
    energy (∑ j ∈ T, P.D j) = (T.card : ℝ) * (P.ρ * T.card + P.B) := by
  classical
  rw [energy, sum_inner, sum_congr rfl (fun i hi => (P.block_sum hT i).trans (by rw [if_pos hi]))]
  simp [mul_add]

omit [Fintype I] in
theorem cross_block {T : Finset I} (hT : T ⊆ P.S) :
    ⟪P.y, ∑ j ∈ T, P.D j⟫_ℝ = (T.card : ℝ) * P.A := by
  rw [real_inner_comm, sum_inner, sum_congr rfl (fun i hi => P.hit_in (hT hi))]; simp

namespace Slice
variable {P} {q k : ℝ} (L : P.Slice q k)

private theorem dispersion (t : I → ℝ) (hk : (support t).card = k) :
    ∑ i ∈ support t, (t i - L.z)^2 = squares t - 2 * L.z * mass t + k * L.z^2 := by
  simp_rw [show ∀ a : ℝ, (a - L.z)^2 = a^2 - 2 * L.z * a + L.z^2 by intro; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_support t _ (by intro i hi; simp [hi]),
    sum_support t _ (fun _ h => h), sum_const, nsmul_eq_mul, hk]; rfl

private theorem complete (t : I → ℝ) (hk : (support t).card = k) :
    P.s * P.A - 2 * P.A * mass t + (P.ρ * (mass t)^2 + P.B * squares t) -
        L.b * (1 + q * squares t) =
      (P.B - q * L.b) * ∑ i ∈ support t, (t i - L.z)^2 + P.ρ * (mass t - k * L.z)^2 := by
  rw [L.dispersion t hk]
  linarith only [L.row, congrArg (fun x => x * (2 * mass t - k * L.z)) L.col]

/-- Arbitrary support, arbitrary nonnegative coefficients, arbitrary ambient dimension. -/
theorem bound (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (hk : (support t).card = k) :
    L.b * (1 + q * squares t) ≤ energy (P.y - decode P.D t) := by
  rw [energy_sub, P.energy_y]
  have h := mul_nonneg L.gap.le (sum_nonneg (s := support t) (fun i _ => sq_nonneg (t i - L.z)))
  linarith only [L.complete t hk, P.gram t ht, P.cross t ht, h,
    mul_nonneg P.rho_nn (sq_nonneg (mass t - k * L.z))]

theorem tight [DecidableEq I] (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (hk : (support t).card = k)
    (he : L.b * (1 + q * squares t) = energy (P.y - decode P.D t)) :
    support t ⊆ P.S ∧ t = pulse (support t) L.z := by
  rw [energy_sub, P.energy_y] at he
  have hd := sum_nonneg (s := support t) (fun i _ => sq_nonneg (t i - L.z))
  have h := mul_nonneg L.gap.le hd
  have hr := mul_nonneg P.rho_nn (sq_nonneg (mass t - k * L.z))
  have hg := P.gram t ht
  have hc := P.cross t ht
  have heq := L.complete t hk
  refine ⟨P.cross_eq t ht (by linarith), ?_⟩
  have hz : ∑ i ∈ support t, (t i - L.z)^2 = 0 := by
    apply le_antisymm _ hd
    apply (mul_le_mul_iff_right₀ L.gap).mp; rw [mul_zero]; linarith
  ext i; by_cases hi : i ∈ support t
  · rw [pulse, if_pos hi]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (t i - L.z)).mp hz i hi))
  · simp [pulse, hi, show t i = 0 by simpa using hi]

theorem attain [DecidableEq I] {T : Finset I} (hT : T ⊆ P.S) (hk : T.card = k) :
    L.b * (1 + q * squares (pulse T L.z)) = energy (P.y - decode P.D (pulse T L.z)) := by
  have hu : squares (pulse T L.z) = k * L.z^2 := by
    simp [squares, pulse, ite_pow, hk]
  rw [hu, decode_pulse, energy_sub, energy_smul, real_inner_smul_right,
    P.energy_y, P.energy_block hT, P.cross_block hT, hk]
  linarith only [L.row, congrArg (fun x => x * (k * L.z)) L.col]

end Slice
end Plant
end SAE
