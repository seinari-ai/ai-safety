import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Free

/-! Exact scalar observation complexity, including infinite fields. A strategy chooses
its functional and scalar postprocessing using the release and earlier replies.
The lower bound freezes the strategy along its zero-input path. -/

noncomputable section
namespace Unlearning
open Module LinearMap

variable {K V Y Z : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

/-- The directions of the target `H` that can change while `R` stays fixed. -/
def defect (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) : ℕ := finrank K (R.ker.map H)

theorem rank_split (H : V →ₗ[K] Y) (S : Submodule K V) [FiniteDimensional K S] :
    finrank K (S.map H) + finrank K (S ⊓ H.ker : Submodule K V) = finrank K S := by
  have h := (H.domRestrict S).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← S.finrank_map_subtype_eq,
    Submodule.map_comap_eq, Submodule.range_subtype] at h
  exact h

theorem defect_le [FiniteDimensional K V] (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) :
    defect H R ≤ finrank K H.range := by
  apply Submodule.finrank_mono
  rw [← Submodule.map_top]
  exact Submodule.map_mono le_top

/-- Factorization yields a linear decoder on the entire output space, including
observations off the data manifold. -/
theorem decode_of_ker_le (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) (h : R.ker ≤ H.ker) :
    ∃ D : Z →ₗ[K] Y, ∀ x, D (R x) = H x := by
  let d := (R.ker.liftQ H h).comp R.quotKerEquivRange.symm.toLinearMap
  obtain ⟨D, hD⟩ := d.exists_extend
  refine ⟨D, fun x => ?_⟩
  have he := LinearMap.congr_fun hD ⟨R x, LinearMap.mem_range_self R x⟩
  change D (R x) = R.ker.liftQ H h (R.quotKerEquivRange.symm ⟨R x, _⟩) at he
  rw [quotKerEquivRange_symm_apply_image] at he
  exact he

/-- A tape is a witness to a causal conversation. No look-ahead: `Fin i.val`
contains exactly the earlier indices. Both the scalar response (e.g. a gradient
at a chosen prediction) and the final decoder can be nonlinear. -/
structure Protocol (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) (t : ℕ) where
  ask : (i : Fin t) → Z → (Fin i.val → K) → V →ₗ[K] K
  reply : (i : Fin t) → Z → (Fin i.val → K) → K → K
  tape : V → Fin t → K
  readout : Z → (Fin t → K) → Y
  step : ∀ x i, let past := fun j : Fin i.val => tape x (j.castLE i.isLt.le)
                tape x i = reply i (R x) past (ask i (R x) past x)
  correct : ∀ x, readout (R x) (tape x) = H x

def Adaptive (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) (t : ℕ) : Prop :=
  Nonempty (Protocol H R t)

/-- A stronger form of achievability: ask a fixed bank of scalar measurements of
`H x` and decode linearly, without adapting to the release. -/
def Fixed (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) (t : ℕ) : Prop :=
  ∃ (L : Y →ₗ[K] (Fin t → K)) (D : (Z × (Fin t → K)) →ₗ[K] Y),
    ∀ x, D (R x, L (H x)) = H x

variable {H : V →ₗ[K] Y} {R : V →ₗ[K] Z} {t : ℕ}

theorem Fixed.adaptive (h : Fixed H R t) : Adaptive H R t := by
  obtain ⟨L, D, hD⟩ := h
  exact ⟨⟨fun i _ _ => (LinearMap.proj i).comp (L.comp H), fun _ _ _ => id, fun x => L (H x),
    fun r a => D (r, a), fun _ _ => rfl, hD⟩⟩

def Protocol.query (p : Protocol H R t) (x : V) (i : Fin t) : V →ₗ[K] K :=
  p.ask i (R x) (fun j => p.tape x (j.castLE i.isLt.le))

variable [FiniteDimensional K V]

theorem fixed_of_defect_le (h : defect H R ≤ t) : Fixed H R t := by
  have hd : finrank K (R.ker.map H) ≤ finrank K (Fin t → K) := by
    simpa [finrank_pi, defect] using h
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hd
  obtain ⟨L, hL⟩ := f.exists_extend
  have hk : (R.prod (L.comp H)).ker ≤ H.ker := by
    rw [ker_prod]
    intro x hx
    let y : R.ker.map H := ⟨H x, ⟨x, hx.1, rfl⟩⟩
    have hy : f y = 0 := (LinearMap.congr_fun hL y).symm.trans hx.2
    have hz : y = 0 := hf (hy.trans (map_zero _).symm)
    exact congrArg Subtype.val hz
  obtain ⟨D, hD⟩ := decode_of_ker_le H _ hk
  exact ⟨L, D, hD⟩

omit [FiniteDimensional K V] in
/-- Adaptivity cannot improve the exact worst-case budget, even over the reals.
The common nullspace of the questions asked at zero follows that same path. -/
theorem Protocol.freeze (p : Protocol H R t) :
    R.ker ⊓ (LinearMap.pi (p.query 0)).ker ≤ H.ker := by
    obtain ⟨ask, reply, tape, dec, step, correct⟩ := p
    let Q : V →ₗ[K] (Fin t → K) := LinearMap.pi
      (fun i => ask i 0 (fun j => tape 0 (j.castLE i.isLt.le)))
    dsimp only at step
    unfold Protocol.query
    dsimp only
    rw [map_zero]
    intro x hx
    have hr : R x = 0 := hx.1
    have hq : Q x = 0 := hx.2
    have pre : ∀ n (i : Fin t), i.val < n → tape x i = tape 0 i := by
      intro n
      induction n with
      | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
      | succ n ih =>
        intro i hi
        have past : (fun j : Fin i.val => tape x (j.castLE i.isLt.le)) =
            (fun j => tape 0 (j.castLE i.isLt.le)) := by
          funext j
          exact ih _ (lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp hi))
        rw [step x i, step 0 i, hr, map_zero, past, map_zero]
        exact congrArg (reply i 0 _) (congrFun hq i)
    have ht : tape x = tape 0 := funext (fun i => pre t i i.isLt)
    change H x = 0
    have h0 := correct 0
    rw [map_zero, map_zero] at h0
    rw [← correct, hr, ht, h0]

theorem lower_of_kernel {A : Type*} [Fintype A] (Q : V →ₗ[K] (A → K))
    (hk : R.ker ⊓ Q.ker ≤ H.ker) : defect H R ≤ Fintype.card A := by
  have hdim := Submodule.finrank_mono (le_inf inf_le_left hk : R.ker ⊓ Q.ker ≤ R.ker ⊓ H.ker)
  have bound : finrank K (R.ker.map Q) ≤ Fintype.card A := by
    simpa [finrank_pi] using (R.ker.map Q).finrank_le
  have a := rank_split H R.ker
  have b := rank_split Q R.ker
  unfold defect
  omega

theorem Adaptive.lower (h : Adaptive H R t) : defect H R ≤ t := by
  obtain ⟨p⟩ := h
  simpa using lower_of_kernel _ p.freeze

theorem adaptive_iff : Adaptive H R t ↔ defect H R ≤ t :=
  ⟨Adaptive.lower, fun h => (fixed_of_defect_le h).adaptive⟩

theorem fixed_iff : Fixed H R t ↔ defect H R ≤ t :=
  ⟨fun h => h.adaptive.lower, fixed_of_defect_le⟩

end Unlearning
