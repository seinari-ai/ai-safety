import WhiteBox.Phase

/-! Cell-local interventions and block-sparse signals. A cell can have a
completely different feature null space from every other cell. -/

namespace WhiteBox
open Module
noncomputable section

variable {B D I C : Type} [AddCommGroup D] [Module ℝ D]
  {s p q b f : ℕ}

abbrev Small (B : Type) (s : ℕ) := { t : Finset B // t.card ≤ s }

def Sparse (s : ℕ) (x : B → D) : Prop := ∃ t : Small B s, ∀ i ∉ t.val, x i = 0

/-- Replacing the selector vector by a single active cell exposes its entire row. -/
def localPatch (D : Type) [AddCommGroup D] [Module ℝ D] (i : B) : (B → D) →ₗ[ℝ] D :=
  LinearMap.proj i

@[simp] theorem localPatch_apply (i : B) (x : B → D) : localPatch D i x = x i := rfl

variable (H : B → Submodule ℝ D)

/-- Coefficients in the local invisible spaces, supported in `t`. -/
def blocks (t : Finset B) : Submodule ℝ (B → D) where
  carrier := {x | (∀ i, x i ∈ H i) ∧ ∀ i ∉ t, x i = 0}
  zero_mem' := ⟨fun i => (H i).zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨fun i => (H i).add_mem (hx i) (hy i), fun i hi => by simp [hx' i hi, hy' i hi]⟩
  smul_mem' := by
    rintro r x ⟨hx,hx'⟩
    exact ⟨fun i => (H i).smul_mem r (hx i), fun i hi => by simp [hx' i hi]⟩

def signals (s : ℕ) (t : Small B s) : Submodule ℝ (B → D) := blocks H t.val

private def restrictBlocks (t : Finset B) : blocks H t →ₗ[ℝ] ((i : t) → H i) where
  toFun v i := ⟨v.val i,v.property.1 i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dimension cost of every potential support, including overlaps with
already-known coordinates, is calculated from the subspaces themselves. -/
theorem blocks_rank [FiniteDimensional ℝ D] (t : Finset B) :
    finrank ℝ (blocks H t) = ∑ i : t, finrank ℝ (H i) := by
  classical
  have hi : Function.Bijective (restrictBlocks H t) := by
    constructor
    · intro x y h
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ t
      · exact congrArg Subtype.val (congrFun h ⟨i,hi⟩)
      · exact (x.property.2 i hi).trans (y.property.2 i hi).symm
    · intro y
      let x := fun i => if hi : i ∈ t then (y ⟨i,hi⟩).val else 0
      have hx : x ∈ blocks H t := by
        refine ⟨fun i => ?_,fun i hi => by simp [x,hi]⟩
        by_cases hi : i ∈ t
        · simp [x,hi]
        · simp [x,hi]
      refine ⟨⟨x,hx⟩,?_⟩
      funext i
      apply Subtype.ext
      show x i = _
      simp [x,i.property]
  rw [(LinearEquiv.ofBijective _ hi).finrank_eq, finrank_pi_fintype]

variable [DecidableEq B]

theorem local_residual (t : Finset B) (S : I → Finset B) (J : Finset I) :
    residual (localPatch D) (blocks H t) S J = blocks H (t \ J.biUnion S) := by
  ext x
  constructor
  · rintro ⟨⟨hh,ht⟩,hp⟩
    refine ⟨hh,fun i hi => ?_⟩
    by_cases hm : i ∈ t
    · have h : i ∈ J.biUnion S := by_contra fun hn => hi (Finset.mem_sdiff.mpr ⟨hm,hn⟩)
      obtain ⟨j,hj,hi'⟩ := Finset.mem_biUnion.mp h
      exact hp j hj i hi'
    exact ht i hm
  · rintro ⟨hh,hx⟩
    refine ⟨⟨hh,fun i hi => hx i (fun h => hi (Finset.mem_sdiff.mp h).1)⟩,?_⟩
    intro j hj i hi
    exact hx i fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨j,hj,hi⟩)

variable [Fintype B] [FiniteDimensional ℝ D]

/-- Maximize over *all* supports, not the ones inspected. -/
private theorem worst_support (U : Submodule ℝ D) (covered : Finset B) (n : ℕ) :
    (∀ t : Small B s, finrank ℝ (blocks (fun _ => U) (t.val \ covered)) ≤ n) ↔
      min s (Fintype.card B - covered.card) * finrank ℝ U ≤ n := by
  let rest := Finset.univ \ covered
  have hr : rest.card = Fintype.card B - covered.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have rank (t : Finset B) : finrank ℝ (blocks (fun _ => U) t) = t.card * finrank ℝ U := by
    rw [blocks_rank]
    simp
  rw [← hr]
  constructor
  · intro h
    obtain ⟨t,ht,hc⟩ := Finset.exists_subset_card_eq (min_le_right s rest.card)
    have he : t \ covered = t := by
      ext i
      exact ⟨fun hi => (Finset.mem_sdiff.mp hi).1,
        fun hi => Finset.mem_sdiff.mpr ⟨hi,(Finset.mem_sdiff.mp (ht hi)).2⟩⟩
    have hb := h ⟨t, hc.trans_le (min_le_left ..)⟩
    rw [rank, show (⟨t,_⟩ : Small B s).val = t from rfl, he, hc] at hb
    exact hb
  · intro h t
    rw [rank]
    refine (Nat.mul_le_mul_right _ (le_min ?_ ?_)).trans h
    · exact (Finset.card_le_card Finset.sdiff_subset).trans t.property
    · exact Finset.card_le_card fun i hi => Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩

variable {U : Submodule ℝ D} {obs : (B → D) → C} {bad : (B → D) → Prop}

/-- All real-valued parameters disappear from the randomized local-patch law
except the dimension of one invisible activation space. -/
def Coverage (I B : Type) [Fintype I] [Fintype B] [DecidableEq B] (s r p q b f : ℕ) : Prop :=
  ∃ (L : Finset I) (S : I → Finset B), Fintype.card I ≤ L.card + b ∧
    (∀ i, (S i).card ≤ p) ∧ ∀ J ⊆ L, J.card = f+1 →
      min s (Fintype.card B - (J.biUnion S).card) * r ≤ (f+1)*q

theorem local_law [Fintype I] (h : Hidden obs bad (signals (fun _ => U) s)) :
    CanAudit (localPatch D) obs bad I p q b f ↔ Coverage I B s (finrank ℝ U) p q b f := by
  rw [coalition _ _ h]
  unfold Feasible Coverage signals
  constructor
  · rintro ⟨L,S,hL,hS,hc⟩
    refine ⟨L,S,hL,hS,fun J hJ hj => (worst_support U _ _).mp ?_⟩
    intro t
    have ht := hc J hJ hj t
    rw [local_residual] at ht
    exact ht
  · rintro ⟨L,S,hL,hS,hc⟩
    refine ⟨L,S,hL,hS,fun J hJ hj t => ?_⟩
    rw [local_residual]
    exact (worst_support U _ _).mpr (hc J hJ hj) t

/-- One deterministic inspector. Partial local coverage helps with global
scalar cost precisely when fewer than `s` cells survive. -/
theorem deterministic_local (h : Hidden obs bad (signals (fun _ => U) s)) :
    CanAudit (localPatch D) obs bad Unit p q 0 0 ↔
      min s (Fintype.card B - p) * finrank ℝ U ≤ q := by
  rw [local_law h]
  constructor
  · rintro ⟨L,S,hL,hS,hcut⟩
    have hc := L.card_le_univ
    have hu := L.eq_univ_of_card (by omega)
    have hk := hcut {()} (by simp [hu]) (by simp)
    simp only [Finset.singleton_biUnion,Nat.zero_add,one_mul] at hk
    exact (Nat.mul_le_mul_right _ (min_le_min_left _ (Nat.sub_le_sub_left (hS ()) _))).trans hk
  · intro hq
    obtain ⟨t,_,ht⟩ := Finset.exists_subset_card_eq
      (min_le_right p (Finset.univ : Finset B).card)
    rw [Finset.card_univ] at ht
    refine ⟨Finset.univ,fun _ => t,by simp,fun _ => ht.trans_le (min_le_left ..),?_⟩
    intro J _ hj
    rw [J.eq_univ_of_card (by simp [hj]), Finset.univ_unique, Finset.singleton_biUnion, ht,
      show Fintype.card B - min p (Fintype.card B) = Fintype.card B - p by omega]
    simpa using hq

end
end WhiteBox
