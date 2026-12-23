import Unlearning.Entropy
import Unlearning.Mixed

/-! Utility and target tasks may share arbitrary linear directions. The defender
chooses a representation; the observer sees its entire value, not just a head.
One projection simultaneously optimizes all query budgets. -/
noncomputable section
namespace Unlearning
open Finset Module LinearMap Real
open scoped Classical

variable {K V Y B Z : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [AddCommGroup B] [Module K B]
  [FiniteDimensional K V]

/-- Maximum hidden target dimension when the utility ambiguity budget is `e`. -/
def frontier (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (e : ℕ) : ℕ :=
  min (finrank K H.range) (defect H U + e)

/-- Dimension of the shared task directions: the amount of target information
present in a perfect utility readout. -/
def overlap (H : V →ₗ[K] Y) (U : V →ₗ[K] B) : ℕ := finrank K H.range - defect H U

theorem overlap_eq (H : V →ₗ[K] Y) (U : V →ₗ[K] B) :
    overlap H U = finrank K H.range + finrank K U.range - finrank K (U.prod H).range := by
  have h := (U.prod H).finrank_range_add_finrank_ker
  rw [ker_prod] at h
  have a := U.finrank_range_add_finrank_ker
  have b := rank_split H U.ker
  unfold overlap defect
  omega

/-- Rank-theoretic converse, independent of the cardinality of the field. -/
theorem defect_frontier [AddCommGroup Z] [Module K Z]
    (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (R : V →ₗ[K] Z) {e : ℕ} (hu : defect U R ≤ e) :
    defect H R ≤ frontier H U e := by
  refine le_min (defect_le H R) ?_
  have h₁ := rank_split H R.ker
  have h₂ := rank_split U R.ker
  have h₃ := rank_split H (R.ker ⊓ U.ker)
  have h₄ := Submodule.finrank_mono (Submodule.map_mono (f := H)
    (show R.ker ⊓ U.ker ≤ U.ker from inf_le_right))
  have h₅ := Submodule.finrank_mono
    (show (R.ker ⊓ U.ker) ⊓ H.ker ≤ R.ker ⊓ H.ker from inf_le_inf_right _ inf_le_left)
  unfold defect at hu ⊢
  omega

private theorem choose_directions (W : Submodule K V) {r : ℕ} (h : r ≤ finrank K W) :
    ∃ C : Submodule K V, C ≤ W ∧ finrank K C = r := by
  have he : finrank K (Fin r → K) ≤ finrank K W := by simpa [finrank_pi] using h
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp he
  refine ⟨(W.subtype.comp f).range, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (f x).property
  · have inj : Function.Injective (W.subtype.comp f) := fun _ _ h => hf (Subtype.ext h)
    rw [finrank_range_of_inj inj, finrank_pi, Fintype.card_fin]

/-- Construction. Erase `ker U` for free, then spend one utility dimension for
each additional target dimension, up to the dimension of the shared part. -/
theorem projection_attains (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (e : ℕ) :
    ∃ P : Module.End K V, IsIdempotentElem P ∧ U.ker ≤ P.ker ∧
      defect U P = min (overlap H U) e ∧ defect H P = frontier H U e := by
  obtain ⟨W, hW⟩ := (U.ker ⊔ H.ker).exists_isCompl
  have size : finrank K W = overlap H U := by
    have a := (U.ker ⊔ H.ker).finrank_sup_add_finrank_inf_eq W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot] at a
    have b := U.ker.finrank_sup_add_finrank_inf_eq H.ker
    have c := rank_split H U.ker
    have d := H.finrank_range_add_finrank_ker
    unfold overlap defect
    omega
  obtain ⟨C, hc, hdim⟩ := choose_directions W (show min (overlap H U) e ≤ finrank K W by
    rw [size]; exact min_le_left _ _)
  have dis : Disjoint C (U.ker ⊔ H.ker) := hW.symm.disjoint.mono_left hc
  have cut : (U.ker ⊔ C) ⊓ H.ker = U.ker ⊓ H.ker := by
    have aux : (U.ker ⊔ C) ⊓ (U.ker ⊔ H.ker) = U.ker := by
      rw [sup_inf_assoc_of_le C le_sup_left, dis.eq_bot, sup_bot_eq]
    have eq := congrArg (fun S => S ⊓ H.ker) aux
    simpa only [inf_assoc, inf_eq_right.mpr (show H.ker ≤ U.ker ⊔ H.ker from le_sup_right)] using eq
  obtain ⟨D, hD⟩ := (U.ker ⊔ C).exists_isCompl
  refine ⟨D.projection _ hD.symm, Submodule.isIdempotentElem_projection hD.symm, ?_⟩
  rw [defect, defect, Submodule.ker_projection]
  refine ⟨le_sup_left, ?_⟩
  have a := U.ker.finrank_sup_add_finrank_inf_eq C
  rw [(dis.symm.mono_left (show U.ker ≤ U.ker ⊔ H.ker from le_sup_left)).eq_bot, finrank_bot] at a
  have b := rank_split H U.ker
  have c := rank_split H (U.ker ⊔ C)
  rw [cut] at c
  have d := rank_split U (U.ker ⊔ C)
  rw [inf_eq_right.mpr le_sup_left] at d
  have bound := defect_le H U
  unfold frontier overlap defect at *
  omega

/-- A full equivalence for linear releases and adaptive scalar linear queries. -/
theorem feasible_iff (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (e t : ℕ) :
    (∃ P : Module.End K V, defect U P ≤ e ∧ ¬ Adaptive H P t) ↔ t < frontier H U e := by
  simp only [adaptive_iff, not_le]
  constructor
  · rintro ⟨P, hu, ht⟩
    exact ht.trans_le (defect_frontier H U P hu)
  · intro ht
    obtain ⟨P, _, _, hu, hp⟩ := projection_attains H U e
    exact ⟨P, hu.trans_le (min_le_right _ _), hp.symm ▸ ht⟩

/-- The same scrub maximizes total and non-utility query requirements jointly.
For every pair of budgets it is recoverable exactly when *every* feasible linear
release is recoverable. The comparison includes arbitrary output spaces via
`defect_frontier`; here the quantified family lives in the original space. -/
theorem mixed_frontier (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (e : ℕ) :
    ∃ P : Module.End K V, IsIdempotentElem P ∧ defect U P ≤ e ∧
      ∀ n m, (Mixed H P U n m ↔ frontier H U e ≤ n ∧ defect H U ≤ m) ∧
        (Mixed H P U n m ↔ ∀ R : Module.End K V, defect U R ≤ e → Mixed H R U n m) := by
  obtain ⟨P, hi, hk, hu, hp⟩ := projection_attains H U e
  have ule := hu.trans_le (min_le_right _ _)
  have eq : defect H (P.prod U) = defect H U := by
    rw [defect, ker_prod, inf_eq_right.mpr hk]
    rfl
  refine ⟨P, hi, ule, fun n m => ?_⟩
  have h : Mixed H P U n m ↔ frontier H U e ≤ n ∧ defect H U ≤ m := by
    rw [mixed_iff, hp, eq]
  refine ⟨h, fun win R hr => ?_, fun win => win P ule⟩
  obtain ⟨hn, hm⟩ := h.mp win
  rw [mixed_iff]
  refine ⟨(defect_frontier H U R hr).trans hn, le_trans ?_ hm⟩
  unfold defect
  rw [ker_prod]
  exact Submodule.finrank_mono (Submodule.map_mono inf_le_right)

/-- A fixed replacement activation after projection, including zero scrubbing. -/
def scrub (P : Module.End K V) (anchor : V) (x : V) : V := P x + anchor

omit [FiniteDimensional K V] in
theorem scrub_cell [Fintype V] (P : Module.End K V) (anchor x : V) :
    cell (scrub P anchor) x = cell P x := by ext; simp [scrub]

section Finite
variable [Fintype K] [Fintype V]

/-- Count target labels in an arbitrary subset by grouping by the utility label.
The release producing this subset need not be linear. -/
theorem width_transfer (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (s : Finset V) :
    width H s ≤ width U s * Fintype.card K ^ defect H U := by
  let group (b : B) := (s.filter fun x => U x = b).image H
  have cover : s.image H ⊆ (s.image U).biUnion group := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact mem_biUnion.mpr ⟨U x, mem_image_of_mem U hx, mem_image_of_mem H (mem_filter.mpr ⟨hx, rfl⟩)⟩
  refine (card_le_card cover).trans (card_biUnion_le_card_mul _ group _ ?_)
  intro b hb
  obtain ⟨x, _, rfl⟩ := mem_image.mp hb
  rw [← width_linear H U x]
  apply card_le_card
  apply image_mono H
  exact fun _ hy => mem_cell.mpr (mem_filter.mp hy).2

theorem width_absolute (H : V →ₗ[K] Y) (s : Finset V) :
    width H s ≤ Fintype.card K ^ finrank K H.range := by
  have h := width_linear H (0 : V →ₗ[K] V) 0
  rw [defect, ker_zero, Submodule.map_top] at h
  rw [← h]
  apply card_le_card
  apply image_mono H
  simp [cell]

/-- Uniform support converse against *all* deterministic release functions. -/
theorem width_frontier (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (s : Finset V) {e : ℕ}
    (hu : width U s ≤ Fintype.card K ^ e) :
    width H s ≤ Fintype.card K ^ frontier H U e := by
  unfold frontier
  rcases le_total (finrank K H.range) (defect H U + e) with h | h
  · rw [min_eq_left h]; exact width_absolute H s
  · rw [min_eq_right h, pow_add, mul_comm]
    exact (width_transfer H U s).trans (Nat.mul_le_mul_right _ hu)

/-- Every admissible release yields at least this success fraction in *each* cell.
`projection_attains`, `wins_converse` and `exact_curve` give the matching witness. -/
theorem universal_curve (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (R : V → Z) {e : ℕ}
    (hu : ∀ x, width U (cell R x) ≤ Fintype.card K ^ e) (t : ℕ) :
    ∃ policy : Z → ((Y → Fin t → K) × ((Fin t → K) → Y)), ∀ x,
      (cell R x).card ≤ wins H (cell R x) ((policy (R x)).1 ∘ H) (policy (R x)).2 *
        Fintype.card K ^ (frontier H U e - t) := by
  apply public_choice (B := (Y → Fin t → K) × ((Fin t → K) → Y)) R
    (fun s p => s.card ≤ wins H s (p.1 ∘ H) p.2 * Fintype.card K ^ (frontier H U e - t))
  intro x
  have cap : width H (cell R x) ≤ Fintype.card K ^ (frontier H U e - t) *
      Fintype.card (Fin t → K) := by
    rw [Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact (width_frontier H U _ (hu x)).trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))
  obtain ⟨send, read, ok⟩ := pack (cell_nonempty R x) H (Nat.pow_pos Fintype.card_pos) cap
  exact ⟨(send, read), ok⟩

/-- For the Shannon objective even the weaker *mean entropy* utility constraint
forces this much leakage. No balance or linearity is assumed of `R`. -/
theorem information_frontier (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (R : V → Z) {e : ℕ}
    (hu : uncertainty U R ≤ e * log (Fintype.card K)) :
    (↑(overlap H U - e) : ℝ) * log (Fintype.card K) ≤ information H R := by
  have habs := uncertainty_le_log H R (Nat.pow_pos Fintype.card_pos) (fun x => width_absolute H _)
  have hcond := uncertainty_le_log H (fun x => (R x, U x))
    (m := Fintype.card K ^ defect H U) (Nat.pow_pos Fintype.card_pos) (by
      intro x
      rw [← width_linear H U x]
      apply card_le_card
      apply image_mono
      intro y hy
      exact mem_cell.mpr (congrArg Prod.snd (mem_cell.mp hy)))
  rw [Nat.cast_pow, log_pow] at habs hcond
  have chain := uncertainty_chain H U R
  rw [information, prior_linear]
  by_cases h : overlap H U ≤ e
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul]
    linarith
  · rw [Nat.cast_sub (le_of_not_ge h), overlap, Nat.cast_sub (defect_le H U)]
    linarith

/-- A single projection meets the nonlinear lower envelope at every transcript
budget, and attains the entropy frontier for the same `e`. -/
theorem simultaneous_optimum (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (e : ℕ) :
    ∃ P : Module.End K V, IsIdempotentElem P ∧
      (∀ x, width U (cell P x) ≤ Fintype.card K ^ e) ∧
      uncertainty U P ≤ e * log (Fintype.card K) ∧
      information H P = (↑(overlap H U - e) : ℝ) * log (Fintype.card K) ∧
      ∀ (t : ℕ) (x : V) (send : V → Fin t → K) (read : (Fin t → K) → Y),
        wins H (cell P x) send read * Fintype.card K ^ (frontier H U e - t) ≤ (cell P x).card := by
  obtain ⟨P, hi, _, hu, hp⟩ := projection_attains H U e
  have ule := hu.trans_le (min_le_right _ _)
  refine ⟨P, hi, fun x => ?_, ?_, ?_, fun t x send read => ?_⟩
  · rw [width_linear]
    exact Nat.pow_le_pow_right Fintype.card_pos ule
  · rw [uncertainty_linear]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ule) (log_card_pos K).le
  · have eq : overlap H U - e = finrank K H.range - defect H P := by
      unfold overlap
      rw [hp, frontier]
      omega
    rw [eq, Nat.cast_sub (defect_le H P), information_linear]
  · rw [← hp]
    exact wins_converse H P x t send read

end Finite
end Unlearning
