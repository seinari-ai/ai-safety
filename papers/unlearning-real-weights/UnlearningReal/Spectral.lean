import UnlearningReal.Projection
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! Exact linear-algebraic foundation for the isospectral twin construction,
the deterministic and randomized half-error obstructions for spectrum-only
predictors, and the RMSNorm/margin sufficient conditions for top-one token
preservation. -/

noncomputable section
namespace UnlearningReal

open scoped RealInnerProductSpace
open LinearMap Submodule

section Basic

variable {V Y : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Rank-one linear operator `x ↦ ⟪w, x⟫ • y`. -/
def rankOne (y : Y) (w : V) : V →ₗ[ℝ] Y :=
  (innerSL ℝ w).toLinearMap.smulRight y

@[simp]
lemma rankOne_apply (y : Y) (w x : V) : rankOne y w x = ⟪w, x⟫ • y := rfl

lemma rankOne_adjoint [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] (y : Y) (w : V) :
    (rankOne y w).adjoint = rankOne w y := by
  apply LinearMap.ext
  intro z
  apply ext_inner_left ℝ
  intro x
  rw [adjoint_inner_right]
  simp [rankOne_apply, inner_smul_left, inner_smul_right, real_inner_comm]
  ring

/-- Helper vector `a + √(z² - ‖a‖²) • e`. -/
def twinRight (a e : V) (z : ℝ) : V :=
  a + Real.sqrt (z ^ 2 - ‖a‖ ^ 2) • e

lemma twinRight_norm_sq {a e : V} {z : ℝ}
    (hae : ⟪a, e⟫ = 0) (he : ‖e‖ = 1) (hz : ‖a‖ ≤ z) :
    ‖twinRight a e z‖ ^ 2 = z ^ 2 := by
  have hnonneg : 0 ≤ z ^ 2 - ‖a‖ ^ 2 := by
    have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
    nlinarith
  rw [twinRight, norm_add_sq_real, inner_smul_right, hae, mul_zero, mul_zero, add_zero,
    norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), he, mul_one,
    Real.sq_sqrt hnonneg]
  ring

lemma twinRight_inner_self {a e : V} {z : ℝ}
    (hae : ⟪a, e⟫ = 0) (he : ‖e‖ = 1) (hz : ‖a‖ ≤ z) :
    ⟪twinRight a e z, twinRight a e z⟫ = z ^ 2 := by
  rw [real_inner_self_eq_norm_sq, twinRight_norm_sq hae he hz]

/-- The orthogonal involution swapping orthonormal `u` and `v` while fixing `{u, v}ᗮ`. -/
def swapUV (u v : Y) : Y →ₗ[ℝ] Y :=
  LinearMap.id + (innerSL ℝ (v - u)).toLinearMap.smulRight u +
    (innerSL ℝ (u - v)).toLinearMap.smulRight v

lemma swapUV_apply (u v y : Y) :
    swapUV u v y = y + (⟪v, y⟫ - ⟪u, y⟫) • u + (⟪u, y⟫ - ⟪v, y⟫) • v := by
  simp [swapUV]

lemma swapUV_involutive {u v : Y} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (y : Y) :
    swapUV u v (swapUV u v y) = y := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  simp only [swapUV_apply, inner_add_right, inner_smul_right, huu, hvv, huv, hvu]
  module

lemma swapUV_norm {u v : Y} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (y : Y) :
    ‖swapUV u v y‖ = ‖y‖ := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  have hsq : ‖swapUV u v y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [swapUV_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, huu, hvv, huv, hvu, real_inner_comm y u, real_inner_comm y v]
    ring
  nlinarith [norm_nonneg (swapUV u v y), norm_nonneg y]

/-- `swapUV u v` packaged as a linear isometry equivalence `Y ≃ₗᵢ[ℝ] Y`. -/
def swapUVEquiv {u v : Y} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) : Y ≃ₗᵢ[ℝ] Y :=
  { toLinearEquiv := LinearEquiv.ofLinearMap (swapUV u v) (swapUV u v)
      (LinearMap.ext (swapUV_involutive hu hv huv))
      (LinearMap.ext (swapUV_involutive hu hv huv))
    norm_map' := swapUV_norm hu hv huv }

end Basic

section Twins

variable {V Y : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Data for the isospectral twin construction of Section 2. -/
structure TwinConfig (V Y : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] where
  B : V →ₗ[ℝ] Y
  u : Y
  v : Y
  a : V
  e₁ : V
  e₂ : V
  e₃ : V
  s : ℝ
  t : ℝ
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  huv : ⟪u, v⟫ = 0
  he₁ : ‖e₁‖ = 1
  he₂ : ‖e₂‖ = 1
  he₃ : ‖e₃‖ = 1
  he₁₂ : ⟪e₁, e₂⟫ = 0
  he₁₃ : ⟪e₁, e₃⟫ = 0
  he₂₃ : ⟪e₂, e₃⟫ = 0
  hae₁ : ⟪a, e₁⟫ = 0
  hae₂ : ⟪a, e₂⟫ = 0
  hae₃ : ⟪a, e₃⟫ = 0
  hBu : ∀ x, ⟪u, B x⟫ = 0
  hBv : ∀ x, ⟪v, B x⟫ = 0
  hBa : B a = 0
  hBe₁ : B e₁ = 0
  hBe₂ : B e₂ = 0
  hBe₃ : B e₃ = 0
  has : ‖a‖ ≤ s
  hst : s < t
  hBnorm : ∀ x, ‖B x‖ ≤ s * ‖x‖

namespace TwinConfig

variable (c : TwinConfig V Y)

def W₁ : V →ₗ[ℝ] Y :=
  c.B + rankOne c.u (twinRight c.a c.e₁ c.t) + rankOne c.v (c.s • c.e₃)

def W₂ : V →ₗ[ℝ] Y :=
  c.B + rankOne c.u (twinRight c.a c.e₂ c.s) + rankOne c.v (c.t • c.e₃)

lemma s_nonneg : 0 ≤ c.s := (norm_nonneg c.a).trans c.has

lemma hat : ‖c.a‖ ≤ c.t := c.has.trans c.hst.le

lemma B_twinRight₁ : c.B (twinRight c.a c.e₁ c.t) = 0 := by
  simp [twinRight, c.hBa, c.hBe₁]

lemma B_twinRight₂ : c.B (twinRight c.a c.e₂ c.s) = 0 := by
  simp [twinRight, c.hBa, c.hBe₂]

lemma adjoint_u : c.B.adjoint c.u = 0 := by
  apply ext_inner_left ℝ
  intro x
  rw [adjoint_inner_right, real_inner_comm, c.hBu, inner_zero_right]

lemma adjoint_v : c.B.adjoint c.v = 0 := by
  apply ext_inner_left ℝ
  intro x
  rw [adjoint_inner_right, real_inner_comm, c.hBv, inner_zero_right]

lemma inner_twinRight₁_e₃ : ⟪twinRight c.a c.e₁ c.t, c.e₃⟫ = 0 := by
  simp [twinRight, inner_add_left, inner_smul_left, c.hae₃, c.he₁₃]

lemma inner_twinRight₂_e₃ : ⟪twinRight c.a c.e₂ c.s, c.e₃⟫ = 0 := by
  simp [twinRight, inner_add_left, inner_smul_left, c.hae₃, c.he₂₃]

lemma gram₁ (y : Y) :
    (c.W₁.comp c.W₁.adjoint) y =
      (c.B.comp c.B.adjoint) y + (c.t ^ 2 * ⟪c.u, y⟫) • c.u + (c.s ^ 2 * ⟪c.v, y⟫) • c.v := by
  have ha1 : c.W₁.adjoint y =
      c.B.adjoint y + ⟪c.u, y⟫ • twinRight c.a c.e₁ c.t + ⟪c.v, y⟫ • (c.s • c.e₃) := by
    simp [W₁, map_add, rankOne_adjoint]
  have h1 : ⟪twinRight c.a c.e₁ c.t, c.B.adjoint y⟫ = 0 := by
    rw [adjoint_inner_right, c.B_twinRight₁, inner_zero_left]
  have h2 : ⟪c.e₃, c.B.adjoint y⟫ = 0 := by
    rw [adjoint_inner_right, c.hBe₃, inner_zero_left]
  have he₃₃ : ⟪c.e₃, c.e₃⟫ = 1 := by rw [real_inner_self_eq_norm_sq, c.he₃]; norm_num
  have hrr : ⟪twinRight c.a c.e₁ c.t, twinRight c.a c.e₁ c.t⟫ = c.t ^ 2 :=
    twinRight_inner_self c.hae₁ c.he₁ c.hat
  have hr3 : ⟪twinRight c.a c.e₁ c.t, c.e₃⟫ = 0 := c.inner_twinRight₁_e₃
  have h3r : ⟪c.e₃, twinRight c.a c.e₁ c.t⟫ = 0 := by rw [real_inner_comm, hr3]
  change c.W₁ (c.W₁.adjoint y) = _
  rw [ha1]
  simp only [W₁, LinearMap.add_apply, map_add, map_smul, rankOne_apply, c.B_twinRight₁, c.hBe₃,
    inner_smul_left, RCLike.conj_to_real, h1, h2, hrr, hr3, h3r, he₃₃, zero_add, mul_zero,
    mul_one, LinearMap.comp_apply]
  module

lemma gram₂ (y : Y) :
    (c.W₂.comp c.W₂.adjoint) y =
      (c.B.comp c.B.adjoint) y + (c.s ^ 2 * ⟪c.u, y⟫) • c.u + (c.t ^ 2 * ⟪c.v, y⟫) • c.v := by
  have ha2 : c.W₂.adjoint y =
      c.B.adjoint y + ⟪c.u, y⟫ • twinRight c.a c.e₂ c.s + ⟪c.v, y⟫ • (c.t • c.e₃) := by
    simp [W₂, map_add, rankOne_adjoint]
  have h1 : ⟪twinRight c.a c.e₂ c.s, c.B.adjoint y⟫ = 0 := by
    rw [adjoint_inner_right, c.B_twinRight₂, inner_zero_left]
  have h2 : ⟪c.e₃, c.B.adjoint y⟫ = 0 := by
    rw [adjoint_inner_right, c.hBe₃, inner_zero_left]
  have he₃₃ : ⟪c.e₃, c.e₃⟫ = 1 := by rw [real_inner_self_eq_norm_sq, c.he₃]; norm_num
  have hrr : ⟪twinRight c.a c.e₂ c.s, twinRight c.a c.e₂ c.s⟫ = c.s ^ 2 :=
    twinRight_inner_self c.hae₂ c.he₂ c.has
  have hr3 : ⟪twinRight c.a c.e₂ c.s, c.e₃⟫ = 0 := c.inner_twinRight₂_e₃
  have h3r : ⟪c.e₃, twinRight c.a c.e₂ c.s⟫ = 0 := by rw [real_inner_comm, hr3]
  change c.W₂ (c.W₂.adjoint y) = _
  rw [ha2]
  simp only [W₂, LinearMap.add_apply, map_add, map_smul, rankOne_apply, c.B_twinRight₂, c.hBe₃,
    inner_smul_left, RCLike.conj_to_real, h1, h2, hrr, hr3, h3r, he₃₃, zero_add, mul_zero,
    mul_one, LinearMap.comp_apply]
  module

/-- Orthogonal conjugation of `W₁ W₁†` to `W₂ W₂†`: the two twins have the exact
same Gram operator up to the orthogonal swap `Q`, hence the same singular values. -/
theorem gram_conj :
    let Q := swapUVEquiv c.hu c.hv c.huv
    Q.toLinearMap.comp ((c.W₁.comp c.W₁.adjoint).comp Q.symm.toLinearMap) =
      c.W₂.comp c.W₂.adjoint := by
  intro Q
  have huu : ⟪c.u, c.u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, c.hu]; norm_num
  have hvv : ⟪c.v, c.v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, c.hv]; norm_num
  have hvu : ⟪c.v, c.u⟫ = 0 := by rw [real_inner_comm, c.huv]
  apply LinearMap.ext
  intro y
  have hq : ∀ z, Q.toLinearMap z = swapUV c.u c.v z := fun _ => rfl
  have hqsymm : ∀ z, Q.symm.toLinearMap z = swapUV c.u c.v z := fun _ => rfl
  have h1 := c.gram₁ (swapUV c.u c.v y)
  have h2 := c.gram₂ y
  have hBadj : c.B.adjoint (swapUV c.u c.v y) = c.B.adjoint y := by
    simp [swapUV_apply, map_add, map_smul, c.adjoint_u, c.adjoint_v]
  change swapUV c.u c.v ((c.W₁.comp c.W₁.adjoint) (swapUV c.u c.v y)) =
    (c.W₂.comp c.W₂.adjoint) y
  rw [h1, h2, LinearMap.comp_apply, hBadj]
  simp only [swapUV_apply, inner_add_right, inner_smul_right, huu, hvv, c.huv, hvu,
    c.hBu, c.hBv, LinearMap.comp_apply]
  module

/-- Identical characteristic polynomial of `W W†`, certifying identical full spectra. -/
theorem charpoly_eq :
    (c.W₁.comp c.W₁.adjoint).charpoly = (c.W₂.comp c.W₂.adjoint).charpoly := by
  let Q := (swapUVEquiv c.hu c.hv c.huv).toLinearEquiv
  have hconj : Q.conj (c.W₁.comp c.W₁.adjoint) = c.W₂.comp c.W₂.adjoint := c.gram_conj
  rw [← hconj, Q.charpoly_conj]

lemma adjoint_norm_le (y : Y) : ‖c.B.adjoint y‖ ≤ c.s * ‖y‖ := by
  by_cases h0 : c.B.adjoint y = 0
  · rw [h0, norm_zero]
    exact mul_nonneg c.s_nonneg (norm_nonneg y)
  · have hpos : 0 < ‖c.B.adjoint y‖ := norm_pos_iff.mpr h0
    have hsq : ‖c.B.adjoint y‖ ^ 2 ≤ c.s * ‖c.B.adjoint y‖ * ‖y‖ := by
      calc ‖c.B.adjoint y‖ ^ 2
          = ⟪c.B.adjoint y, c.B.adjoint y⟫ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪c.B (c.B.adjoint y), y⟫ := adjoint_inner_right _ _ _
        _ ≤ ‖c.B (c.B.adjoint y)‖ * ‖y‖ := real_inner_le_norm _ _
        _ ≤ (c.s * ‖c.B.adjoint y‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right (c.hBnorm _) (norm_nonneg y)
    nlinarith

/-- `u` is an eigenvector of `W₁ W₁†` with eigenvalue `t²`, and strictly dominates
every orthogonal direction. -/
theorem top_mode₁ :
    (c.W₁.comp c.W₁.adjoint) c.u = c.t ^ 2 • c.u ∧
    ∀ y : Y, ⟪c.u, y⟫ = 0 → y ≠ 0 →
      ⟪y, (c.W₁.comp c.W₁.adjoint) y⟫ < c.t ^ 2 * ‖y‖ ^ 2 := by
  have huu : ⟪c.u, c.u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, c.hu]; norm_num
  have hvu : ⟪c.v, c.u⟫ = 0 := by rw [real_inner_comm, c.huv]
  constructor
  · rw [c.gram₁, LinearMap.comp_apply, c.adjoint_u, map_zero, huu, hvu]
    simp
  · intro y hyu hy0
    rw [c.gram₁, hyu, mul_zero, zero_smul, add_zero, inner_add_right, inner_smul_right,
      LinearMap.comp_apply, ← adjoint_inner_left, real_inner_self_eq_norm_sq]
    have hB : ‖c.B.adjoint y‖ ^ 2 ≤ c.s ^ 2 * (‖y‖ ^ 2 - ⟪c.v, y⟫ ^ 2) := by
      have hdecomp : ‖y - ⟪c.v, y⟫ • c.v‖ ^ 2 = ‖y‖ ^ 2 - ⟪c.v, y⟫ ^ 2 := by
        have hvv : ⟪c.v, c.v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, c.hv]; norm_num
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, c.hv, mul_one,
          sq_abs, real_inner_comm y c.v]
        ring
      have hsame : c.B.adjoint y = c.B.adjoint (y - ⟪c.v, y⟫ • c.v) := by
        simp [map_sub, map_smul, c.adjoint_v]
      rw [hsame, ← hdecomp]
      have hle := c.adjoint_norm_le (y - ⟪c.v, y⟫ • c.v)
      have h0 : 0 ≤ ‖c.B.adjoint (y - ⟪c.v, y⟫ • c.v)‖ := norm_nonneg _
      nlinarith
    have hysq : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
    have hst2 : c.s ^ 2 < c.t ^ 2 := by nlinarith [c.s_nonneg, c.hst]
    have hvy : ⟪y, c.v⟫ = ⟪c.v, y⟫ := real_inner_comm _ _
    rw [hvy]
    nlinarith

/-- `v` is an eigenvector of `W₂ W₂†` with eigenvalue `t²`, and strictly dominates
every orthogonal direction. -/
theorem top_mode₂ :
    (c.W₂.comp c.W₂.adjoint) c.v = c.t ^ 2 • c.v ∧
    ∀ y : Y, ⟪c.v, y⟫ = 0 → y ≠ 0 →
      ⟪y, (c.W₂.comp c.W₂.adjoint) y⟫ < c.t ^ 2 * ‖y‖ ^ 2 := by
  have hvv : ⟪c.v, c.v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, c.hv]; norm_num
  constructor
  · rw [c.gram₂, LinearMap.comp_apply, c.adjoint_v, map_zero, c.huv, hvv]
    simp
  · intro y hyv hy0
    rw [c.gram₂, hyv, mul_zero, zero_smul, add_zero, inner_add_right, inner_smul_right,
      LinearMap.comp_apply, ← adjoint_inner_left, real_inner_self_eq_norm_sq]
    have hB : ‖c.B.adjoint y‖ ^ 2 ≤ c.s ^ 2 * (‖y‖ ^ 2 - ⟪c.u, y⟫ ^ 2) := by
      have hdecomp : ‖y - ⟪c.u, y⟫ • c.u‖ ^ 2 = ‖y‖ ^ 2 - ⟪c.u, y⟫ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, c.hu, mul_one,
          sq_abs, real_inner_comm y c.u]
        ring
      have hsame : c.B.adjoint y = c.B.adjoint (y - ⟪c.u, y⟫ • c.u) := by
        simp [map_sub, map_smul, c.adjoint_u]
      rw [hsame, ← hdecomp]
      have hle := c.adjoint_norm_le (y - ⟪c.u, y⟫ • c.u)
      have h0 : 0 ≤ ‖c.B.adjoint (y - ⟪c.u, y⟫ • c.u)‖ := norm_nonneg _
      nlinarith
    have hysq : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
    have hst2 : c.s ^ 2 < c.t ^ 2 := by nlinarith [c.s_nonneg, c.hst]
    have huy : ⟪y, c.u⟫ = ⟪c.u, y⟫ := real_inner_comm _ _
    rw [huy]
    nlinarith

/-- On the subspace where all three reserved coordinates vanish, the two releases
act identically. -/
theorem subspace_agree {x : V} (h1 : ⟪c.e₁, x⟫ = 0) (h2 : ⟪c.e₂, x⟫ = 0) (h3 : ⟪c.e₃, x⟫ = 0) :
    c.W₁ x = c.B x + ⟪c.a, x⟫ • c.u ∧ c.W₂ x = c.B x + ⟪c.a, x⟫ • c.u := by
  constructor
  · simp [W₁, twinRight, inner_add_left, inner_smul_left, h1, h3]
  · simp [W₂, twinRight, inner_add_left, inner_smul_left, h2, h3]

/-- Deleting the leading left singular component leaves `B x` for `W₁` and
`B x + ⟪a, x⟫ • u` for `W₂`, differing by `⟪a, x⟫ • u`. -/
theorem post_delete_diff {x : V} (h1 : ⟪c.e₁, x⟫ = 0) (h2 : ⟪c.e₂, x⟫ = 0) (h3 : ⟪c.e₃, x⟫ = 0) :
    c.W₁ x - ⟪c.u, c.W₁ x⟫ • c.u = c.B x ∧
    c.W₂ x - ⟪c.v, c.W₂ x⟫ • c.v = c.B x + ⟪c.a, x⟫ • c.u := by
  obtain ⟨hw1, hw2⟩ := c.subspace_agree h1 h2 h3
  have huu : ⟪c.u, c.u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, c.hu]; norm_num
  have hvu : ⟪c.v, c.u⟫ = 0 := by rw [real_inner_comm, c.huv]
  constructor
  · rw [hw1, inner_add_right, inner_smul_right, c.hBu, huu]
    simp
  · rw [hw2, inner_add_right, inner_smul_right, c.hBv, hvu]
    simp

end TwinConfig
end Twins

section Obstruction

/-- Every deterministic predictor seeing identical observations on opposite binary
outcomes makes at least one error on the pair. -/
theorem deterministic_obstruction {State Obs : Type*}
    (obs : State → Obs) (truth : State → Bool)
    {w₁ w₂ : State} (hobs : obs w₁ = obs w₂) (hdiff : truth w₁ ≠ truth w₂)
    (pred : Obs → Bool) :
    pred (obs w₁) ≠ truth w₁ ∨ pred (obs w₂) ≠ truth w₂ := by
  by_contra h
  push Not at h
  exact hdiff (h.1.symm.trans ((congrArg pred hobs).trans h.2))

/-- Expected error of a randomized binary predictor outputting `true` with probability `q`. -/
def binErr (y : Bool) (q : ℝ) : ℝ :=
  if y then 1 - q else q

/-- Every randomized predictor seeing identical observations on opposite binary
outcomes has average error exactly `1/2` over the uniform pair. -/
theorem randomized_half_error {State Obs : Type*}
    (obs : State → Obs) (truth : State → Bool)
    {w₁ w₂ : State} (hobs : obs w₁ = obs w₂) (hdiff : truth w₁ ≠ truth w₂)
    (prob : Obs → ℝ) :
    (binErr (truth w₁) (prob (obs w₁)) + binErr (truth w₂) (prob (obs w₂))) / 2 = 1 / 2 := by
  rw [hobs]
  cases h1 : truth w₁ <;> cases h2 : truth w₂
  · exact absurd (h1.trans h2.symm) hdiff
  · simp [binErr]
  · simp [binErr]
  · exact absurd (h1.trans h2.symm) hdiff

/-- End-to-end isospectral obstruction: `W₁` and `W₂` share the exact Gram
characteristic polynomial and the exact linear action on `{e₁, e₂, e₃}ᗮ`, so any
deterministic predictor seeing only `(charpoly (W W†), W|_{e₁, e₂, e₃}ᗮ)` errs on
at least one twin and any randomized predictor has average error `1/2`. -/
theorem TwinConfig.spectrum_obstruction {V Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (c : TwinConfig V Y)
    (truth : (V →ₗ[ℝ] Y) → Bool) (hdiff : truth c.W₁ ≠ truth c.W₂) :
    let S := {x : V // ⟪c.e₁, x⟫ = 0 ∧ ⟪c.e₂, x⟫ = 0 ∧ ⟪c.e₃, x⟫ = 0}
    let obs : (V →ₗ[ℝ] Y) → Polynomial ℝ × (S → Y) :=
      fun W => ((W.comp W.adjoint).charpoly, fun x => W x.1)
    (∀ pred : Polynomial ℝ × (S → Y) → Bool,
      pred (obs c.W₁) ≠ truth c.W₁ ∨ pred (obs c.W₂) ≠ truth c.W₂) ∧
    (∀ prob : Polynomial ℝ × (S → Y) → ℝ,
      (binErr (truth c.W₁) (prob (obs c.W₁)) +
        binErr (truth c.W₂) (prob (obs c.W₂))) / 2 = 1 / 2) := by
  intro S obs
  have hobs : obs c.W₁ = obs c.W₂ := by
    apply Prod.ext c.charpoly_eq
    funext x
    obtain ⟨h1, h2⟩ := c.subspace_agree x.2.1 x.2.2.1 x.2.2.2
    exact h1.trans h2.symm
  exact ⟨deterministic_obstruction obs truth hobs hdiff,
    randomized_half_error obs truth hobs hdiff⟩

end Obstruction

section LogitMargin

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- RMS denominator `r(h) = √(‖h‖² / d + ε)`. -/
def rmsDenom (d ε : ℝ) (h : Y) : ℝ :=
  Real.sqrt (‖h‖ ^ 2 / d + ε)

omit [InnerProductSpace ℝ Y] in
lemma rmsDenom_le_add {d ε : ℝ} (hd : 0 < d) (hε : 0 ≤ ε) (h δ : Y) :
    rmsDenom d ε (h + δ) ≤ rmsDenom d ε h + ‖δ‖ / Real.sqrt d := by
  unfold rmsDenom
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hr0 : 0 ≤ Real.sqrt (‖h‖ ^ 2 / d + ε) := Real.sqrt_nonneg _
  have hd0 : 0 ≤ ‖δ‖ / Real.sqrt d := div_nonneg (norm_nonneg δ) hsd.le
  rw [Real.sqrt_le_left (add_nonneg hr0 hd0)]
  have hsq_h : ‖h‖ ^ 2 / d + ε = Real.sqrt (‖h‖ ^ 2 / d + ε) ^ 2 :=
    (Real.sq_sqrt (add_nonneg (div_nonneg (sq_nonneg _) hd.le) hε)).symm
  have hnorm_h : ‖h‖ / Real.sqrt d ≤ Real.sqrt (‖h‖ ^ 2 / d + ε) := by
    calc ‖h‖ / Real.sqrt d
        = Real.sqrt (‖h‖ ^ 2) / Real.sqrt d := by rw [Real.sqrt_sq (norm_nonneg h)]
      _ = Real.sqrt (‖h‖ ^ 2 / d) := (Real.sqrt_div (sq_nonneg _) d).symm
      _ ≤ Real.sqrt (‖h‖ ^ 2 / d + ε) := Real.sqrt_le_sqrt (le_add_of_nonneg_right hε)
  have htri : ‖h + δ‖ ^ 2 ≤ (‖h‖ + ‖δ‖) ^ 2 := by
    have := norm_add_le h δ
    nlinarith [norm_nonneg (h + δ), norm_nonneg h, norm_nonneg δ]
  have hdiv : ‖h + δ‖ ^ 2 / d ≤ (‖h‖ + ‖δ‖) ^ 2 / d :=
    div_le_div_of_nonneg_right htri hd.le
  have hsd_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have hexpand : (‖h‖ + ‖δ‖) ^ 2 / d =
      ‖h‖ ^ 2 / d + 2 * (‖h‖ / Real.sqrt d) * (‖δ‖ / Real.sqrt d) + (‖δ‖ / Real.sqrt d) ^ 2 := by
    field_simp [hsd.ne']
    rw [hsd_sq]
    ring
  nlinarith [hdiv, hexpand, hsq_h, hnorm_h, hd0]

omit [InnerProductSpace ℝ Y] in
/-- Lipschitz bound on the RMSNorm denominator: `|r(h + δ) - r(h)| ≤ ‖δ‖ / √d`. -/
theorem rmsDenom_diff_le {d ε : ℝ} (hd : 0 < d) (hε : 0 ≤ ε) (h δ : Y) :
    |rmsDenom d ε (h + δ) - rmsDenom d ε h| ≤ ‖δ‖ / Real.sqrt d := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [rmsDenom_le_add hd hε h δ]
  · have hback := rmsDenom_le_add hd hε (h + δ) (-δ)
    rw [add_neg_cancel_right, norm_neg] at hback
    linarith

/-- Exact logit-coordinate perturbation bound under RMSNorm (Section 3). -/
theorem rmsnorm_logit_diff_le {d ε b : ℝ} (hd : 0 < d) (hε : 0 ≤ ε)
    (g h δ : Y) (hb : ‖δ‖ ≤ b) (hden : b / Real.sqrt d < rmsDenom d ε h) :
    let r := rmsDenom d ε h
    let r' := rmsDenom d ε (h + δ)
    let ℓ := ⟪g, h⟫ / r
    let ℓ' := ⟪g, h + δ⟫ / r'
    |ℓ' - ℓ| ≤ b * (‖g‖ + |ℓ| / Real.sqrt d) / (r - b / Real.sqrt d) := by
  intro r r' ℓ ℓ'
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hb0 : 0 ≤ b := (norm_nonneg δ).trans hb
  have hdiff_r : |r' - r| ≤ b / Real.sqrt d :=
    (rmsDenom_diff_le hd hε h δ).trans (div_le_div_of_nonneg_right hb hsd.le)
  have hr_sub : r - b / Real.sqrt d ≤ r' := by
    have := (abs_sub_le_iff.mp hdiff_r).2
    linarith
  have hden_pos : 0 < r - b / Real.sqrt d := sub_pos.mpr hden
  have hr'_pos : 0 < r' := hden_pos.trans_le hr_sub
  have hr_pos : 0 < r := by
    have : 0 ≤ b / Real.sqrt d := div_nonneg hb0 hsd.le
    linarith
  have hident : ℓ' - ℓ = (⟪g, δ⟫ - ℓ * (r' - r)) / r' := by
    dsimp only [ℓ, ℓ']
    rw [inner_add_right]
    field_simp [hr_pos.ne', hr'_pos.ne']
    ring
  rw [hident, abs_div, abs_of_pos hr'_pos]
  have hnum : |⟪g, δ⟫ - ℓ * (r' - r)| ≤ b * (‖g‖ + |ℓ| / Real.sqrt d) := by
    calc |⟪g, δ⟫ - ℓ * (r' - r)|
        ≤ |⟪g, δ⟫| + |ℓ * (r' - r)| := abs_sub _ _
      _ = |⟪g, δ⟫| + |ℓ| * |r' - r| := by rw [abs_mul]
      _ ≤ ‖g‖ * ‖δ‖ + |ℓ| * (b / Real.sqrt d) := by
          gcongr
          exact abs_real_inner_le_norm g δ
      _ ≤ ‖g‖ * b + |ℓ| * (b / Real.sqrt d) := by gcongr
      _ = b * (‖g‖ + |ℓ| / Real.sqrt d) := by ring
  have hnum_nonneg : 0 ≤ b * (‖g‖ + |ℓ| / Real.sqrt d) :=
    mul_nonneg hb0 (add_nonneg (norm_nonneg g) (div_nonneg (abs_nonneg ℓ) hsd.le))
  exact (div_le_div_of_nonneg_right hnum hr'_pos.le).trans
    (div_le_div_of_nonneg_left hnum_nonneg hden_pos hr_sub)

/-- One-sided top-two margin preservation: if every rival's relative gain over `i`
is strictly below its clean margin, `i` remains the strict argmax. -/
theorem margin_preserves_winner_one_sided {J : Type*} (ℓ ℓ' : J → ℝ) (i : J)
    (h : ∀ j, j ≠ i → (ℓ' j - ℓ j) - (ℓ' i - ℓ i) < ℓ i - ℓ j) :
    ∀ j, j ≠ i → ℓ' j < ℓ' i := by
  intro j hj
  linarith [h j hj]

/-- Two-sided `2‖Δ‖∞` corollary: strict clean top-two margin above `2 M` certifies
winner preservation. -/
theorem margin_preserves_winner_two_sided {J : Type*} (ℓ ℓ' : J → ℝ) (i : J) (M : ℝ)
    (hΔ : ∀ j, |ℓ' j - ℓ j| ≤ M)
    (hm : ∀ j, j ≠ i → 2 * M < ℓ i - ℓ j) :
    ∀ j, j ≠ i → ℓ' j < ℓ' i := by
  apply margin_preserves_winner_one_sided ℓ ℓ' i
  intro j hj
  have h1 := (abs_le.mp (hΔ j)).2
  have h2 := (abs_le.mp (hΔ i)).1
  linarith [hm j hj]

end LogitMargin

end UnlearningReal
