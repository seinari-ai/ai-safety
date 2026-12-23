import Unlearning.Identification

/-! A two-budget experiment. The observer may choose the type of the next
question from the entire history. Count all queries and charge a premium for
those that cannot be obtained from a linear functional of utility alone. -/
noncomputable section
namespace Unlearning
open Module LinearMap Finset

variable {K V Y B Z : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [AddCommGroup B] [Module K B]
  [AddCommGroup Z] [Module K Z]

/-- At most `n` total scalar readings. On each path, at most `m` of them may
require information beyond `U`. Both the exceptional set and the functional
chosen at each round may vary across inputs. -/
def Mixed (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) (U : V →ₗ[K] B) (n m : ℕ) : Prop :=
  ∃ t ≤ n, ∃ p : Protocol H R t, ∀ x, ∃ E : Finset (Fin t), E.card ≤ m ∧
    ∀ i ∉ E, ∃ f : B →ₗ[K] K, p.query x i = f.comp U

variable [FiniteDimensional K V]

theorem Mixed.lower {H : V →ₗ[K] Y} {R : V →ₗ[K] Z} {U : V →ₗ[K] B} {n m : ℕ}
    (h : Mixed H R U n m) : defect H R ≤ n ∧ defect H (R.prod U) ≤ m := by
  obtain ⟨t, ht, p, budget⟩ := h
  refine ⟨(Adaptive.lower ⟨p⟩).trans ht, ?_⟩
  obtain ⟨E, he, util⟩ := budget 0
  let Q : V →ₗ[K] (↥E → K) := LinearMap.pi fun i => p.query 0 i.val
  have hk : (R.prod U).ker ⊓ Q.ker ≤ H.ker := by
    rw [ker_prod]
    intro x hx
    apply p.freeze
    refine ⟨hx.1.1, ?_⟩
    apply LinearMap.mem_ker.mpr
    funext i
    by_cases hi : i ∈ E
    · exact congrFun (show Q x = 0 from hx.2) ⟨i, hi⟩
    · obtain ⟨f, hf⟩ := util i hi
      change p.query 0 i x = 0
      rw [hf, comp_apply, show U x = 0 from hx.1.2, map_zero]
  exact (lower_of_kernel Q hk).trans ((Fintype.card_coe E).trans_le he)

/-- Conditional rank chain rule. Project away the directions that even the full
utility cannot explain. On the remaining target the public release and utility
suffice, and exactly the complementary number of scalar observations is needed. -/
theorem split_target (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) (U : V →ₗ[K] B) :
    ∃ (A : V →ₗ[K] Y) (D : (Z × B) →ₗ[K] Y),
      (∀ x, A x = D (R x, U x)) ∧
      (∀ x, A x = 0 → H x ∈ (R.prod U).ker.map H) ∧
      defect A R + defect H (R.prod U) = defect H R := by
  let S := (R.prod U).ker.map H
  obtain ⟨W, h⟩ := S.exists_isCompl
  let P := W.projection S h.symm
  have hp : P.ker = S := Submodule.ker_projection h.symm
  have hle : (R.prod U).ker ≤ (P.comp H).ker := by
    intro x hx
    change H x ∈ P.ker
    rw [hp]
    exact ⟨x, hx, rfl⟩
  obtain ⟨D, hD⟩ := decode_of_ker_le _ _ hle
  refine ⟨P.comp H, D, fun x => (hD x).symm, ?_, ?_⟩
  · intro x hx
    change H x ∈ S
    rw [← hp]
    exact hx
  have incl : S ≤ R.ker.map H := by
    unfold S
    rw [ker_prod]
    exact Submodule.map_mono inf_le_left
  have hdim := rank_split P (R.ker.map H)
  rw [hp, inf_eq_right.mpr incl, ← Submodule.map_comp] at hdim
  exact hdim

/-- Two fixed banks suffice simultaneously at the two lower bounds. The
benign bank sees `U x` alone; the decoder adds back the part known from `R x`.
The unrestricted bank measures the target, never a nuisance direction. -/
theorem mixed_banks (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) (U : V →ₗ[K] B) :
    ∃ j, j + defect H (R.prod U) = defect H R ∧
    ∃ (L : B →ₗ[K] (Fin j → K)) (M : Y →ₗ[K] (Fin (defect H (R.prod U)) → K))
      (read : Z → (Fin j → K) → (Fin (defect H (R.prod U)) → K) → Y),
      ∀ x, read (R x) (L (U x)) (M (H x)) = H x := by
  obtain ⟨A, D, ha, hz, hsum⟩ := split_target H R U
  obtain ⟨L, G, hg⟩ := fixed_of_defect_le (le_refl (defect A R))
  obtain ⟨M, F, hf⟩ := fixed_of_defect_le (le_refl (defect H (R.prod U)))
  let N := L.comp (D.comp (LinearMap.inr K Z B))
  let recover (r : Z) (l : Fin (defect A R) → K) := G (r, L (D (r, 0)) + l)
  have hrec : ∀ x, recover (R x) (N (U x)) = A x := by
    intro x
    change G (R x, L (D (R x, 0)) + L (D (0, U x))) = A x
    rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add, ← ha, hg]
  let T := M.comp H
  have hk : (R.prod (A.prod T)).ker ≤ H.ker := by
    rw [ker_prod, ker_prod]
    intro x hx
    have ht : M (H x) = 0 := hx.2.2
    obtain ⟨y, hy, heq⟩ := hz x hx.2.1
    have fy := hf y
    rw [show (R.prod U) y = 0 from hy, heq, ht] at fy
    change F 0 = H x at fy
    rw [map_zero] at fy
    exact fy.symm
  obtain ⟨J, hj⟩ := decode_of_ker_le _ _ hk
  refine ⟨_, hsum, N, M, fun r l m => J (r, recover r l, m), fun x => ?_⟩
  dsimp only
  rw [hrec]
  exact hj x

/-- Exact two-price region: `n` must cover *all* missing dimensions and `m`
those that remain after free, complete utility disclosure. Both inequalities
are sufficient together. The realizing schedule is nonadaptive. -/
theorem mixed_iff (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) (U : V →ₗ[K] B) (n m : ℕ) :
    Mixed H R U n m ↔ defect H R ≤ n ∧ defect H (R.prod U) ≤ m := by
  refine ⟨Mixed.lower, ?_⟩
  rintro ⟨hn, hm⟩
  obtain ⟨j, hsum, L, M, read, ok⟩ := mixed_banks H R U
  let k := defect H (R.prod U)
  let left : Fin j → V →ₗ[K] K := fun i => (LinearMap.proj i).comp (L.comp U)
  let right : Fin k → V →ₗ[K] K := fun i => (LinearMap.proj i).comp (M.comp H)
  let tape (x : V) := Fin.append (L (U x)) (M (H x))
  let protocol : Protocol H R (j + k) := {
    ask := fun i _ _ => Fin.append left right i
    reply := fun _ _ _ v => v
    tape := tape
    readout := fun r a => read r (fun i => a (i.castAdd k)) (fun i => a (i.natAdd j))
    step := by
      intro x i
      induction i using Fin.addCases with
      | left i => simp [tape, left, k]
      | right i => simp [tape, right]
    correct := by
      intro x
      simpa [tape, k] using ok x
  }
  refine ⟨_, hsum.trans_le hn, protocol, fun _ => ?_⟩
  let E := (univ : Finset (Fin k)).image (Fin.natAdd j)
  refine ⟨E, card_image_le.trans (by simpa [k] using hm), ?_⟩
  intro i hi
  induction i using Fin.addCases with
  | left i =>
    refine ⟨(LinearMap.proj i).comp L, ?_⟩
    change Fin.append left right (i.castAdd k) = _
    rw [Fin.append_left]
    rfl
  | right i => exact (hi (mem_image_of_mem _ (mem_univ i))).elim

/-- Purely benign recovery is possible exactly when knowing the complete
utility plus release determines the target. The sharp cost is still `defect H R`. -/
theorem benign_iff (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) (U : V →ₗ[K] B) (n : ℕ) :
    Mixed H R U n 0 ↔ defect H R ≤ n ∧ R.ker ⊓ U.ker ≤ H.ker := by
  rw [mixed_iff, Nat.le_zero]
  apply and_congr_right
  intro _
  rw [defect, ker_prod, Submodule.finrank_eq_zero]
  constructor
  · intro hz x hx
    have hm : H x ∈ (R.ker ⊓ U.ker).map H := ⟨x, hx, rfl⟩
    rw [hz] at hm
    exact hm
  · intro hk
    apply le_bot_iff.mp
    rintro _ ⟨x, hx, rfl⟩
    exact hk hx

end Unlearning
