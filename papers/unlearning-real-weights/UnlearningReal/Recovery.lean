import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Free

/-! A budget is a sequence of actual low-rank linear corrections. Each correction
uses the same read and write maps; the correction coefficients may vary. -/

noncomputable section
namespace UnlearningReal
open Module LinearMap

variable {F V W Y Z : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

/-- Rank in natural numbers. Every domain used for a rank comparison below
is finite dimensional. -/
def rk (A : V →ₗ[F] Y) : ℕ := finrank F A.range

/-- `Steps k t X` unfolds to a sum of `t` corrections, each of rank at most `k`.
Zero padding allows unused steps. -/
def Steps (k : ℕ) : ℕ → (W →ₗ[F] Z) → Prop
  | 0, X => X = 0
  | t + 1, X => ∃ L M : W →ₗ[F] Z, rk L ≤ k ∧ Steps k t M ∧ X = L + M

lemma rank_zero_iff [FiniteDimensional F V] (A : V →ₗ[F] Y) : rk A = 0 ↔ A = 0 := by
  rw [rk, Submodule.finrank_eq_zero, range_eq_bot]

lemma rank_sum [FiniteDimensional F V] (A B : V →ₗ[F] Y) : rk (A + B) ≤ rk A + rk B := by
  have h : (A + B).range ≤ A.range ⊔ B.range := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_sup.mpr ⟨A x, mem_range_self _ _, B x, mem_range_self _ _, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rank_post [FiniteDimensional F V] (A : V →ₗ[F] Y) (B : Y →ₗ[F] Z) :
    rk (B.comp A) ≤ rk A := by
  unfold rk
  rw [range_comp]
  exact Submodule.finrank_map_le _ _

lemma rank_pre [FiniteDimensional F Y] (A : V →ₗ[F] Y) (B : Y →ₗ[F] Z) :
    rk (B.comp A) ≤ rk B :=
  Submodule.finrank_mono (range_comp_le_range _ _)

/-- Choose exactly `m` dimensions from a given subspace. -/
lemma take_subspace [FiniteDimensional F V] (S : Submodule F V) (m : ℕ) (h : m ≤ finrank F S) :
    ∃ T : Submodule F V, T ≤ S ∧ finrank F T = m := by
  have hm : finrank F (Fin m → F) ≤ finrank F S := by simpa using h
  obtain ⟨i, hi⟩ := finrank_le_iff_exists_linearMap.mp hm
  refine ⟨i.range.map S.subtype, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.property
  · rw [S.finrank_map_subtype_eq, finrank_range_of_inj hi]
    simp

lemma dim_disjoint [FiniteDimensional F V] {S T : Submodule F V} (h : Disjoint S T) :
    finrank F ↥(S ⊔ T) = finrank F S + finrank F T := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, h.eq_bot, finrank_bot, add_zero]

/-- Split a linear map into two prescribed ranks without spending rank in overlap. -/
theorem split_rank [FiniteDimensional F V] [FiniteDimensional F Y]
    (A : V →ₗ[F] Y) (m : ℕ) (h : m ≤ rk A) :
    ∃ L M : V →ₗ[F] Y, rk L ≤ m ∧ rk M ≤ rk A - m ∧ A = L + M := by
  obtain ⟨T, ht, et⟩ := take_subspace A.range m h
  obtain ⟨C, hc, he⟩ := IsModularLattice.exists_disjoint_and_sup_eq ht
  obtain ⟨D, hd, htd⟩ := hc.symm.exists_isCompl
  let p := T.projection D htd.symm
  have left : (p.comp A).range ≤ T := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.projection_apply_mem htd.symm _
  have right : (A - p.comp A).range ≤ C := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
      (show A x ∈ T ⊔ C by rw [he]; exact mem_range_self _ _)
    change A x - p (A x) ∈ C
    rw [← huv, map_add, show p u = u from Submodule.projection_apply_of_mem_left htd.symm hu,
      show p v = 0 from Submodule.projection_apply_of_mem_right htd.symm (hd hv), add_zero,
      add_sub_cancel_left]
    exact hv
  have dim := dim_disjoint hc
  rw [he, et] at dim
  refine ⟨p.comp A, A - p.comp A, (Submodule.finrank_mono left).trans_eq et,
    (Submodule.finrank_mono right).trans ?_, ?_⟩
  · unfold rk; omega
  · exact (add_sub_cancel _ _).symm

/-- No assumption of a single preassembled update: split or aggregate any
sequence. The result also covers `k = 0` and `t = 0`. -/
theorem steps_iff [FiniteDimensional F W] [FiniteDimensional F Z]
    (k t : ℕ) (X : W →ₗ[F] Z) : Steps k t X ↔ rk X ≤ t * k := by
  induction t generalizing X with
  | zero => simp [Steps, rank_zero_iff]
  | succ t ih =>
    rw [Steps, Nat.succ_mul]
    constructor
    · rintro ⟨L, M, hl, hm, rfl⟩
      have := (ih M).mp hm
      have := rank_sum L M
      omega
    · intro h
      obtain ⟨L, M, hl, hm, e⟩ := split_rank X (min k (rk X)) (min_le_right _ _)
      exact ⟨L, M, hl.trans (min_le_left _ _), (ih M).mpr (by omega), e⟩

/-- The rank budget coincides with two actual LoRA factors of inner width `k`. -/
theorem lora_iff [FiniteDimensional F V] (A : V →ₗ[F] Y) (k : ℕ) :
    (∃ (L : V →ₗ[F] (Fin k → F)) (M : (Fin k → F) →ₗ[F] Y), M.comp L = A) ↔ rk A ≤ k := by
  constructor
  · rintro ⟨L, M, rfl⟩
    exact (rank_pre _ _).trans (M.finrank_range_le.trans (by simp))
  · intro h
    have d : finrank F A.range ≤ finrank F (Fin k → F) := by simpa [rk] using h
    obtain ⟨i, hi⟩ := finrank_le_iff_exists_linearMap.mp d
    obtain ⟨j, hj⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
    refine ⟨i.comp A.rangeRestrict, A.range.subtype.comp j, ?_⟩
    ext x
    exact congrArg Subtype.val (LinearMap.congr_fun hj (A.rangeRestrict x))

/-- Pull a prescribed response through an observation map without assigning
any response outside the prescribed output space. -/
lemma factor_read (P : V →ₗ[F] W) (C : V →ₗ[F] Z) (h : P.ker ≤ C.ker) :
    ∃ L : W →ₗ[F] Z, ∀ x, L (P x) = C x := by
  obtain ⟨s, hs⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  obtain ⟨L, hl⟩ := (C.comp s).exists_extend
  refine ⟨L, fun x => ?_⟩
  have e : P (s (P.rangeRestrict x)) = P x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (P.rangeRestrict x))
  have d : s (P.rangeRestrict x) - x ∈ P.ker := by rw [mem_ker, map_sub, e, sub_self]
  have z := mem_ker.mp (h d)
  rw [map_sub, sub_eq_zero] at z
  exact (LinearMap.congr_fun hl (P.rangeRestrict x)).trans z

/-- Site geometry. `A` is the required clean-minus-release response, `P` the
observable feature, `B` the fixed write path. A rank-minimal adapter exists
exactly when no feature collision or unreachable output obstructs it. -/
theorem transport [FiniteDimensional F V] [FiniteDimensional F W]
    (A : V →ₗ[F] Y) (P : V →ₗ[F] W) (B : Z →ₗ[F] Y) (q : ℕ) :
    (∃ X : W →ₗ[F] Z, rk X ≤ q ∧ ∀ v, B (X (P v)) = A v) ↔
      P.ker ≤ A.ker ∧ A.range ≤ B.range ∧ rk A ≤ q := by
  constructor
  · rintro ⟨X, hq, he⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rw [mem_ker, ← he, mem_ker.mp hv, map_zero, map_zero]
    · rintro _ ⟨v, rfl⟩; exact ⟨_, he v⟩
    · have eq : B.comp (X.comp P) = A := LinearMap.ext he
      rw [← eq]
      exact (rank_post _ _).trans ((rank_pre _ _).trans hq)
  · rintro ⟨hp, hb, hq⟩
    obtain ⟨L, hl⟩ := factor_read P A.rangeRestrict (by rwa [ker_rangeRestrict])
    obtain ⟨s, hs⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
    let J := s.comp (Submodule.inclusion hb)
    refine ⟨J.comp L, (rank_pre _ _).trans (J.finrank_range_le.trans hq), fun v => ?_⟩
    rw [comp_apply, hl]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (Submodule.inclusion hb (A.rangeRestrict v)))

/-- Sharp count of rank-`k` steps at the fixed site. -/
theorem recover_iff [FiniteDimensional F V] [FiniteDimensional F W] [FiniteDimensional F Z]
    (A : V →ₗ[F] Y) (P : V →ₗ[F] W) (B : Z →ₗ[F] Y) (k t : ℕ) :
    (∃ X : W →ₗ[F] Z, Steps k t X ∧ ∀ v, B (X (P v)) = A v) ↔
      P.ker ≤ A.ker ∧ A.range ≤ B.range ∧ rk A ≤ t * k := by
  simp_rw [steps_iff]
  exact transport A P B _

end UnlearningReal
