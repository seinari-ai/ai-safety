import UnlearningReal.Recovery
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Common repair under incomplete information. The calibration channel gives
clean-minus-released differences on `S`. A single fixed edit must work for every
completion consistent with this transcript and a rank upper bound. -/

noncomputable section
namespace UnlearningReal
open Module LinearMap

variable {F V W Y Z : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

/-- All hidden corrections compatible with what is known. -/
def Compatible (A : V →ₗ[F] Y) (S : Submodule F V) (r : ℕ) (D : V →ₗ[F] Y) : Prop :=
  rk D ≤ r ∧ ∀ x ∈ S, D x = A x

/-- One adapter with a fixed read and write interface. The subspace and adapter
are chosen before the unknown completion, after the transcript. -/
def Uniform (A : V →ₗ[F] Y) (S : Submodule F V) (r : ℕ)
    (P : V →ₗ[F] W) (B : Z →ₗ[F] Y) (k t : ℕ) (R : Submodule F V) : Prop :=
  ∃ X : W →ₗ[F] Z, Steps k t X ∧
    ∀ D, Compatible A S r D → ∀ x ∈ R, B (X (P x)) = D x

/-- Even a tight rank cap does not extrapolate a single unknown direction.
For a nonzero target we perturb inside its own output space, preserving the cap. -/
theorem ambiguous [FiniteDimensional F V] [Nontrivial Y]
    (A : V →ₗ[F] Y) (S : Submodule F V) {r : ℕ} (hr : 0 < r) (ha : rk A ≤ r)
    {x : V} (hx : x ∉ S) : ∃ D, Compatible A S r D ∧ D x ≠ A x := by
  obtain ⟨f, fx, fs⟩ := S.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have zero : ∀ v ∈ S, f v = 0 := by
    intro v hv
    have hv' : f v ∈ S.map f := ⟨v, hv, rfl⟩
    rwa [fs, Submodule.mem_bot] at hv'
  by_cases h : A = 0
  · subst A
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    refine ⟨f.smulRight y, ⟨?_, fun v hv => by simp [zero v hv]⟩, ?_⟩
    · let g : F →ₗ[F] Y := (LinearMap.id : F →ₗ[F] F).smulRight y
      change rk (g.comp f) ≤ r
      exact (rank_pre _ _).trans (g.finrank_range_le.trans (by simp; omega))
    · simp [fx, hy]
  · obtain ⟨z, hz⟩ : ∃ z, A z ≠ 0 := by
      by_contra! hn
      exact h (LinearMap.ext hn)
    refine ⟨A.comp (LinearMap.id + f.smulRight z), ⟨(rank_pre _ _).trans ha,
      fun v hv => by simp [zero v hv]⟩, ?_⟩
    simp [fx, hz]

/-- Rank–nullity on a subspace, with intersection in the original domain. -/
lemma split_on [FiniteDimensional F V] (A : V →ₗ[F] Y) (S : Submodule F V) :
    finrank F (S.map A) + finrank F ↥(S ⊓ A.ker) = finrank F S := by
  have h := (A.domRestrict S).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← S.finrank_map_subtype_eq,
    Submodule.map_comap_eq, Submodule.range_subtype] at h
  exact h

variable [FiniteDimensional F V] [FiniteDimensional F W] [FiniteDimensional F Z]

/-- Geometric test on any proposed common subspace. -/
theorem uniform_iff [Nontrivial Y] (A : V →ₗ[F] Y) (S : Submodule F V)
    {r : ℕ} (hr : 0 < r) (ha : rk A ≤ r)
    (P : V →ₗ[F] W) (B : Z →ₗ[F] Y) (k t : ℕ) (R : Submodule F V) :
    Uniform A S r P B k t R ↔ R ≤ S ⊓ B.range.comap A ∧
      R ⊓ P.ker ≤ A.ker ∧ finrank F (R.map A) ≤ t * k := by
  constructor
  · rintro ⟨X, hx, he⟩
    have eq := he A ⟨ha, fun _ _ => rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      refine ⟨?_, ⟨X (P v), eq v hv⟩⟩
      by_contra hs
      obtain ⟨D, hd, hne⟩ := ambiguous A S hr ha hs
      exact hne ((he D hd v hv).symm.trans (eq v hv))
    · intro v hv
      rw [mem_ker, ← eq v hv.1, mem_ker.mp hv.2, map_zero, map_zero]
    · have a := (recover_iff (A.domRestrict R) (P.domRestrict R) B k t).mp
        ⟨X, hx, fun v => eq v v.property⟩
      rw [← range_domRestrict]
      exact a.2.2
  · rintro ⟨hs, hp, hq⟩
    have h : (P.domRestrict R).ker ≤ (A.domRestrict R).ker := by
      intro v hv
      exact hp (show (v : V) ∈ R ⊓ P.ker from ⟨v.property, hv⟩)
    have hb : (A.domRestrict R).range ≤ B.range := by
      rintro _ ⟨v, rfl⟩
      exact (hs v.property).2
    obtain ⟨X, hx, he⟩ := (recover_iff (A.domRestrict R) (P.domRestrict R) B k t).mpr
      ⟨h, hb, by rw [rk, range_domRestrict]; exact hq⟩
    exact ⟨X, hx, fun D hd v hv => (he ⟨v, hv⟩).trans (hd.2 v (hs hv).1).symm⟩

/-- `G` is the observed part on which the desired corrections are writable.
Free directions need no correction. The remaining gain is clipped by the step
budget and by the output directions lost to the read channel on `G`. -/
def capacity (A : V →ₗ[F] Y) (G : Submodule F V) (P : V →ₗ[F] W) (q : ℕ) : ℕ :=
  finrank F ↥(G ⊓ A.ker) + min q (finrank F (G.map A) - finrank F ((G ⊓ P.ker).map A))

omit [FiniteDimensional F W] in
lemma capacity_upper (A : V →ₗ[F] Y) (P : V →ₗ[F] W) (G R : Submodule F V) (q : ℕ)
    (hg : R ≤ G) (hp : R ⊓ P.ker ≤ A.ker) (hq : finrank F (R.map A) ≤ q) :
    finrank F R ≤ capacity A G P q := by
  have a := split_on A R
  have b := split_on A G
  have c := split_on A (G ⊓ P.ker)
  have d := split_on P G
  have e := split_on P R
  have j := Submodule.finrank_mono (inf_le_inf_right A.ker hg)
  have l := Submodule.finrank_mono (Submodule.map_mono (f := P) hg)
  have m := Submodule.finrank_mono (le_inf (inf_le_inf_right P.ker hg) hp)
  unfold capacity
  omega

omit [FiniteDimensional F W] in
/-- Pull back an arbitrary selection of independent *writable* response directions.
The full preimage automatically includes every free direction. -/
lemma capacity_attained [FiniteDimensional F Y] (A : V →ₗ[F] Y) (P : V →ₗ[F] W)
    (G : Submodule F V) (q : ℕ) :
    ∃ R : Submodule F V, R ≤ G ∧ R ⊓ P.ker ≤ A.ker ∧ finrank F (R.map A) ≤ q ∧
      finrank F R = capacity A G P q := by
  let D := (G ⊓ P.ker).map A
  have hd : D ≤ G.map A := Submodule.map_mono inf_le_left
  obtain ⟨C, hc, he⟩ := IsModularLattice.exists_disjoint_and_sup_eq hd
  have de := dim_disjoint hc
  rw [he] at de
  obtain ⟨T, ht, dt⟩ := take_subspace C (min q (finrank F C)) (min_le_right _ _)
  have htg : T ≤ G.map A := ht.trans (he ▸ (show C ≤ D ⊔ C from le_sup_right))
  let R := G ⊓ T.comap A
  have rmap : R.map A = T := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact hx.2
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := htg hy
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have rker : R ⊓ A.ker = G ⊓ A.ker := by
    apply le_antisymm (inf_le_inf_right _ inf_le_left)
    intro v hv
    exact ⟨⟨hv.1, (show A v ∈ T by rw [mem_ker.mp hv.2]; exact T.zero_mem)⟩, hv.2⟩
  refine ⟨R, inf_le_left, ?_, by rw [rmap, dt]; exact min_le_left _ _, ?_⟩
  · intro x hx
    have hy : A x ∈ D ⊓ C := ⟨⟨x, ⟨hx.1.1, hx.2⟩, rfl⟩, ht hx.1.2⟩
    rwa [hc.eq_bot, Submodule.mem_bot] at hy
  · have dim := split_on A R
    rw [rmap, rker, dt] at dim
    unfold capacity
    change finrank F R = _ + min q (finrank F (G.map A) - finrank F D)
    omega

/-- Exact worst-case dimension at every rank and step budget, even if the
completion has saturated its rank cap. Expressed without a supremum over
algorithms. Every adapter works on a common subspace of at most this size,
and an adapter and subspace of exactly this size exist. -/
theorem uniform_frontier [Nontrivial Y] [FiniteDimensional F Y]
    (A : V →ₗ[F] Y) (S : Submodule F V) {r : ℕ} (hr : 0 < r) (ha : rk A ≤ r)
    (P : V →ₗ[F] W) (B : Z →ₗ[F] Y) (k t : ℕ) :
    IsGreatest {d | ∃ R : Submodule F V, Uniform A S r P B k t R ∧ finrank F R = d}
      (capacity A (S ⊓ B.range.comap A) P (t * k)) := by
  constructor
  · obtain ⟨R, hg, hp, hq, hd⟩ := capacity_attained A P (S ⊓ B.range.comap A) (t * k)
    exact ⟨R, (uniform_iff A S hr ha P B k t R).mpr ⟨hg, hp, hq⟩, hd⟩
  · rintro _ ⟨R, h, rfl⟩
    obtain ⟨hg, hp, hq⟩ := (uniform_iff A S hr ha P B k t R).mp h
    exact capacity_upper A P _ R _ hg hp hq

end UnlearningReal
