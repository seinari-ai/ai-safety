import Unlearning.Information
import Mathlib.Tactic.FieldSimp

/-! Shannon entropy is computed from the actual finite posterior masses. This
lets us compare different release channels, including nonlinear ones, without
assuming that their cells are balanced. All logarithms are natural. -/
noncomputable section
namespace Unlearning
open Finset Module LinearMap Real
open scoped Classical

variable {X Y Z W : Type*} [Fintype X]

/-- Conditional Shannon entropy in nats under the uniform law on `X`.
The posterior mass of the realized label is `|joint cell| / |release cell|`. -/
def uncertainty (H : X → Y) (R : X → Z) : ℝ :=
  (∑ x, (log (cell R x).card - log (cell (fun y => (R y, H y)) x).card)) / Fintype.card X

/-- Mutual information, using a constant channel for the prior entropy. -/
def information (H : X → Y) (R : X → Z) : ℝ :=
  uncertainty H (fun _ => ()) - uncertainty H R

private theorem card_pos (R : X → Z) (x : X) : (0 : ℝ) < (cell R x).card := by
  exact_mod_cast (cell_nonempty R x).card_pos

/-- Within one release cell, sum the reciprocal multiplicity of each label. -/
private theorem inverse_sum (H : X → Y) (R : X → Z) (x : X) :
    ∑ y ∈ cell R x, ((cell (fun u => (R u, H u)) y).card : ℝ)⁻¹ = width H (cell R x) := by
  let S := cell R x
  let J := fun u => (R u, H u)
  rw [← sum_fiberwise_of_maps_to (g := H) (t := S.image H) (fun _ hy => mem_image_of_mem H hy)]
  have eq : ∀ b ∈ S.image H, ∑ y ∈ S with H y = b, ((cell J y).card : ℝ)⁻¹ = 1 := by
    intro b hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
    have e : S.filter (fun y => H y = H z) = cell J z := by
      ext y
      simp [S, J, mem_cell.mp hz]
    rw [e]
    calc
      _ = ∑ _ ∈ cell J z, ((cell J z).card : ℝ)⁻¹ :=
        sum_congr rfl fun y hy => by rw [cell_eq (mem_cell.mp hy)]
      _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (card_pos J z).ne']
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- Conditional entropy is bounded by log support uniformly on release cells. -/
theorem uncertainty_le_log [Nonempty X] (H : X → Y) (R : X → Z) {m : ℕ} (hm : 0 < m)
    (hw : ∀ x, width H (cell R x) ≤ m) : uncertainty H R ≤ log m := by
  let J := fun u => (R u, H u)
  let f := fun y => log (cell R y).card - log (cell J y).card
  have pm : (0 : ℝ) < m := by exact_mod_cast hm
  have local_bound : ∀ x, ∑ y ∈ cell R x, f y ≤ ∑ _ ∈ cell R x, log m := by
    intro x
    let a : ℝ := (cell R x).card / (m : ℝ)
    have pa : 0 < a := div_pos (card_pos R x) pm
    calc
      _ ≤ ∑ y ∈ cell R x, (log m + (a * ((cell J y).card : ℝ)⁻¹ - 1)) := by
        apply sum_le_sum
        intro y hy
        have h := log_le_sub_one_of_pos (div_pos pa (card_pos J y))
        rw [log_div pa.ne' (card_pos J y).ne', show log a = _ from
          log_div (card_pos R x).ne' pm.ne', div_eq_mul_inv] at h
        unfold f
        rw [cell_eq (mem_cell.mp hy)]
        linarith
      _ ≤ _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, inverse_sum H R x, sum_const (1 : ℝ),
          nsmul_eq_mul, mul_one, add_le_iff_nonpos_right, sub_nonpos]
        have hwm : (width H (cell R x) : ℝ) ≤ m := by exact_mod_cast hw x
        exact (mul_le_mul_of_nonneg_left hwm pa.le).trans_eq (div_mul_cancel₀ _ pm.ne')
  have total : ∑ y, f y ≤ ∑ _ : X, log m := by
    have ht : ∀ y ∈ (univ : Finset X), R y ∈ univ.image R := fun y hy => mem_image_of_mem R hy
    rw [← sum_fiberwise_of_maps_to ht, ← sum_fiberwise_of_maps_to ht (fun _ => log m)]
    apply sum_le_sum
    intro r hr
    obtain ⟨x, _, rfl⟩ := mem_image.mp hr
    exact local_bound x
  rw [sum_const, card_univ, nsmul_eq_mul] at total
  exact (div_le_iff₀' (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X) :
    (0 : ℝ) < Fintype.card X)).mpr total

/-- Disclosing the utility as well as the target can only refine the posterior. -/
theorem uncertainty_chain (H : X → Y) (U : X → W) (R : X → Z) :
    uncertainty H R ≤ uncertainty U R + uncertainty H (fun x => (R x, U x)) := by
  unfold uncertainty
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  have sub : cell (fun y => ((R y, U y), H y)) x ⊆ cell (fun y => (R y, H y)) x := by
    intro y hy
    simp only [mem_cell, Prod.mk.injEq] at hy ⊢
    exact ⟨hy.1.1, hy.2⟩
  have h := log_le_log (card_pos _ _) (Nat.cast_le.mpr (card_le_card sub))
  linarith

section Linear
variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V] [FiniteDimensional K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

/-- Equal label multiplicities turn an entropy upper bound into an identity. -/
theorem uncertainty_linear (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) :
    uncertainty H R = defect H R * log (Fintype.card K) := by
  have eq : ∀ x : V, log (cell R x).card - log (cell (fun y => (R y, H y)) x).card =
      defect H R * log (Fintype.card K) := by
    intro x
    change log (cell R x).card - log (cell (R.prod H) x).card = _
    have pk : (0 : ℝ) < Fintype.card K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
    rw [cell_balance H R x, Nat.cast_mul, Nat.cast_pow,
      log_mul (card_pos _ _).ne' (pow_pos pk _).ne', log_pow]
    ring
  unfold uncertainty
  simp_rw [eq]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V).ne'

theorem prior_linear (H : V →ₗ[K] Y) :
    uncertainty H (fun _ => ()) = finrank K H.range * log (Fintype.card K) := by
  have he : uncertainty H (fun _ => ()) = uncertainty H (0 : V →ₗ[K] V) := by
    simp [uncertainty, cell]
  rw [he, uncertainty_linear, defect, ker_zero, Submodule.map_top]

theorem information_linear (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) :
    information H R = ((finrank K H.range : ℝ) - defect H R) * log (Fintype.card K) := by
  rw [information, prior_linear, uncertainty_linear, sub_mul]

theorem log_card_pos (K : Type*) [Field K] [Fintype K] : 0 < log (Fintype.card K) :=
  log_pos (by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card K))

/-- Exactly when *every* causal strategy of budget `t` fails on some state. -/
theorem resistance_iff_information (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) (t : ℕ) :
    ¬ Adaptive H R t ↔ information H R <
      ((finrank K H.range : ℝ) - t) * log (Fintype.card K) := by
  rw [adaptive_iff, not_le, information_linear, mul_lt_mul_iff_left₀ (log_card_pos K),
    sub_lt_sub_iff_left, Nat.cast_lt]

/-- The largest possible budget occurs exactly at zero mutual information.
This endpoint has a geometric test valid even if the label space is redundant. -/
theorem erasure_iff (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) :
    information H R = 0 ↔ R.ker.map H = H.range := by
  rw [information_linear, mul_eq_zero, or_iff_left (log_card_pos K).ne', sub_eq_zero,
    Nat.cast_inj, defect]
  constructor
  · intro h
    apply Submodule.eq_of_le_of_finrank_eq _ h.symm
    rw [← Submodule.map_top]
    exact Submodule.map_mono le_top
  · intro h
    rw [h]

end Linear
end Unlearning
