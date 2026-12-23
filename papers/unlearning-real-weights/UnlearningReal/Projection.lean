import UnlearningReal.Recovery
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Two ways to remove a localized edit by orthogonal projection. On the
activation side the collision is between output directions. On the weight
side the collision is between the input directions read by the two maps. -/

namespace UnlearningReal
open Module LinearMap Submodule
variable {F V Y : Type*} [RCLike F]
  [NormedAddCommGroup V] [InnerProductSpace F V] [FiniteDimensional F V]
  [NormedAddCommGroup Y] [InnerProductSpace F Y] [FiniteDimensional F Y]

/-- The clean state `h` and edit `e` may depend nonlinearly on the example. -/
theorem remove_output_iff {I : Type*} (h e : I → Y) (K : Submodule F Y) :
    (∀ i, (h i + e i) - K.starProjection (h i + e i) = h i) ↔
      (∀ i, e i ∈ K) ∧ (∀ i, h i ∈ Kᗮ) := by
  constructor
  · intro he
    constructor
    · intro i
      have p : K.starProjection (h i + e i) = e i := by
        exact add_left_cancel (sub_eq_iff_eq_add.mp (he i)).symm
      exact p ▸ K.starProjection_apply_mem _
    · intro i
      rw [← he i]
      exact sub_starProjection_mem_orthogonal _
  · rintro ⟨he, hh⟩ i
    rw [map_add, (K.starProjection_apply_eq_zero_iff).mpr (hh i),
      starProjection_eq_self_iff.mpr (he i), zero_add, add_sub_cancel_right]

omit [FiniteDimensional F Y]
/-- Removing an input subspace from a merged weight matrix. -/
theorem remove_input_iff (C E : V →ₗ[F] Y) (K : Submodule F V) :
    (∀ v, (C + E) (v - K.starProjection v) = C v) ↔ K ≤ C.ker ∧ Kᗮ ≤ E.ker := by
  constructor
  · intro he
    constructor
    · intro v hv
      have h := he v
      rw [starProjection_eq_self_iff.mpr hv, sub_self, map_zero] at h
      exact h.symm
    · intro v hv
      have h := he v
      rw [(K.starProjection_apply_eq_zero_iff).mpr hv, sub_zero, LinearMap.add_apply] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
  · rintro ⟨hc, he⟩ v
    rw [LinearMap.add_apply, mem_ker.mp (he (sub_starProjection_mem_orthogonal _)), add_zero,
      map_sub, mem_ker.mp (hc (K.starProjection_apply_mem _)), sub_zero]

/-- A clean kernel containing the read subspace is necessary and sufficient
for exact weight recovery by some orthogonal input projection of cost `≤ k`.
The smallest possible cost is the rank of the edit. -/
theorem input_projection_frontier (C E : V →ₗ[F] Y) (k : ℕ) :
    (∃ K : Submodule F V, finrank F K ≤ k ∧ ∀ v, (C + E) (v - K.starProjection v) = C v) ↔
      E.kerᗮ ≤ C.ker ∧ rk E ≤ k := by
  have d : finrank F E.kerᗮ = rk E := by
    have := E.ker.finrank_add_finrank_orthogonal
    have := E.finrank_range_add_finrank_ker
    unfold rk
    omega
  constructor
  · rintro ⟨K, hk, he⟩
    obtain ⟨hc, h⟩ := (remove_input_iff C E K).mp he
    have le := orthogonal_le h
    rw [orthogonal_orthogonal] at le
    exact ⟨le.trans hc, d ▸ (Submodule.finrank_mono le).trans hk⟩
  · rintro ⟨hc, h⟩
    exact ⟨E.kerᗮ, d.trans_le h, (remove_input_iff C E _).mpr ⟨hc, by rw [orthogonal_orthogonal]⟩⟩

end UnlearningReal
