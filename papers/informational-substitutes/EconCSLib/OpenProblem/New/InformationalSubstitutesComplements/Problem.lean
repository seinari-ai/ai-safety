/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Copyright (c) 2026 Seinari Research (proofs) and EconCSLib contributors (upstream theorem headers).
Released under Apache 2.0 license as described in the repository LICENSE.
Modified by Seinari Research (December 2026) for Lean 4.33.0 / Mathlib v4.33.0:
complete proofs of all four target theorems and auxiliary results against upstream EconCSLib
commit 343df1d29c8339bb51f633c035992c53131f04cf.
-/

import EconCSLib.OpenProblem.New.InformationalSubstitutesComplements.Supporting
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Set.Finite.List

/-!
# Informational substitutes and complements

Solutions to the four questions. See PROOF_NOTE.md for the upstream source split,
mathematical statements and verification commands.
-/

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.LocalTest

/-! ### Whole signals: two-coordinate squares suffice -/

section Weak
variable {I : Type} [DecidableEq I] {f : Finset I → ℝ}

/-- The upper edge of every two-dimensional face has the smaller increment. -/
def Squares (v : Finset I → ℝ) : Prop :=
  ∀ S : Finset I, ∀ i j : I, i ∉ S → j ∉ S → i ≠ j →
    v (insert i (insert j S)) - v (insert j S) ≤ v (insert i S) - v S

private theorem edge (h : Squares f) (S T : Finset I) (hST : S ⊆ T) (i : I) (hi : i ∉ T) :
    f (insert i T) - f T ≤ f (insert i S) - f S := by
  have aux (U : Finset I) (hu : i ∉ U ∪ S) :
      f (insert i (U ∪ S)) - f (U ∪ S) ≤ f (insert i S) - f S := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert j U _ ih =>
      rw [Finset.insert_union] at hu ⊢
      have hh := mt Finset.mem_insert.mpr hu
      have hi' : i ∉ U ∪ S := fun hm => hh (.inr hm)
      by_cases hj : j ∈ U ∪ S
      · rw [Finset.insert_eq_of_mem hj]
        exact ih hi'
      exact (h _ i j hi' hj (fun he => hh (.inl he))).trans (ih hi')
  simpa only [Finset.union_eq_left.mpr hST] using aux T (by simpa [Finset.union_eq_left.mpr hST])

theorem squares_iff : Squares f ↔ IsLatticeSubmodular f := by
  constructor
  · intro h S T U hl hs
    change T ∩ U ⊆ S at hl
    change f (U ∪ T) - f T ≤ f (U ∪ S) - f S
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i U hi ih =>
      have smaller : T ∩ U ⊆ S :=
        fun _ hx => hl (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
          Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).2⟩)
      rw [Finset.insert_union, Finset.insert_union]
      by_cases hit : i ∈ T
      · have his := hl (Finset.mem_inter.mpr ⟨hit, Finset.mem_insert_self _ _⟩)
        rw [Finset.insert_eq_of_mem (Finset.mem_union_right _ hit),
          Finset.insert_eq_of_mem (Finset.mem_union_right _ his)]
        exact ih smaller
      have hstep := edge h (U ∪ S) (U ∪ T) (Finset.union_subset_union_right hs)
        i (by simp [hi, hit])
      linarith [ih smaller]
  · intro h S i j _ _ hij
    have hl : insert j S ∩ ({i} : Finset I) ⊆ S := by
      intro x hx
      obtain ⟨hx', hx''⟩ := Finset.mem_inter.mp hx
      exact (Finset.mem_insert.mp hx').resolve_left (fun he =>
        hij ((Finset.mem_singleton.mp hx'').symm.trans he))
    specialize h S (insert j S) {i} hl (Finset.subset_insert _ _)
    change f ({i} ∪ insert j S) - f (insert j S) ≤ f ({i} ∪ S) - f S at h
    simpa only [Finset.singleton_union] using h

theorem neg_squares_iff : Squares (fun s => -f s) ↔ IsLatticeSupermodular f := by
  rw [squares_iff]
  constructor <;> intro h S T U hl hs <;> linarith [h S T U hl hs]
end Weak

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.LocalTest

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.LocalTest

open FiniteWitness

/-! ### Perspective geometry of a weighted cloud on the simplex -/

section
variable {E : Type} [Fintype E]

/-- Homogeneous lift of a score. A null ray has height zero. -/
noncomputable def height (G : SimplexExpectedScore E) (z : E → ℝ) : ℝ := by
  classical
  exact (∑ e, z e) * (if hp : IsProbabilityVector (fun e => z e / ∑ j, z j)
    then G ⟨_, hp⟩ else 0)

theorem height_scale (G : SimplexExpectedScore E) (z : E → ℝ) (k : ℝ) :
    height G (fun e => k * z e) = k * height G z := by
  classical
  by_cases hk : k = 0
  · simp [height, hk]
  simp only [height, ← Finset.mul_sum, mul_div_mul_left _ _ hk, mul_assoc]

theorem height_eval (g : (E → ℝ) → ℝ) (z : E → ℝ) (hz : ∀ e, 0 ≤ z e) :
    height (fun p => g p.1) z = (∑ e, z e) * g (fun e => z e / ∑ j, z j) := by
  classical
  rcases (Finset.sum_nonneg (s := Finset.univ) (fun e _ => hz e)).eq_or_lt with h | h
  · simp [height, ← h]
  rw [height, dif_pos (probabilityVector_of_normalized_masses z hz h)]
end

section
variable {E I : Type} {X : I → Type}
  [Fintype E] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
local notation "Ω" => SignalProfile I X

/-- One vertex in weight space. The index type includes unused observation labels. -/
def unitRow {Y : Type} [DecidableEq Y] (x y : Y) : ℝ := if y = x then 1 else 0

/-- Sum of the marked rays; the coefficients depend on A alone. -/
noncomputable def bundle (P : Ω → E → ℝ) (A : Finset I) (t : Ω → ℝ) (e : E) : ℝ :=
  ∑ a, P a e * t (maskedSignalProfile A a)

/-- Cut by one B-cell before summing. -/
noncomputable def cut (P : Ω → E → ℝ) (A B : Finset I) (t : Ω → ℝ) (y : Ω) (e : E) : ℝ :=
  ∑ a, P a e * (if maskedSignalProfile B a = y then t (maskedSignalProfile A a) else 0)

/-- Jensen gap from cutting the bundle into B-cells. -/
noncomputable def spread (P : Ω → E → ℝ) (G : SimplexExpectedScore E)
    (A B : Finset I) (t : Ω → ℝ) : ℝ :=
  (∑ y, height G (cut P A B t y)) - height G (bundle P A t)

/-- Vertical displacement from the plane interpolating the vertex gaps. -/
noncomputable def offset (P : Ω → E → ℝ) (G : SimplexExpectedScore E)
    (A B : Finset I) (t : Ω → ℝ) : ℝ :=
  spread P G A B t - ∑ x, t x * spread P G A B (unitRow x)

/-- Sum of the heights at one coordinate partition. -/
noncomputable def roof (P : Ω → E → ℝ) (G : SimplexExpectedScore E) (A : Finset I) : ℝ :=
  ∑ x, height G (bundle P A (unitRow x))

theorem spread_scale (P : Ω → E → ℝ) (G : SimplexExpectedScore E)
    (A B : Finset I) (t : Ω → ℝ) (k : ℝ) :
    spread P G A B (fun x => k * t x) = k * spread P G A B t := by
  have h (e : E) : bundle P A (fun x => k * t x) e = k * bundle P A t e := by
    simp only [bundle, Finset.mul_sum, mul_left_comm k]
  have h' (y : Ω) (e : E) : cut P A B (fun x => k * t x) y e = k * cut P A B t y e := by
    unfold cut
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp [mul_left_comm k]
  unfold spread
  rw [funext h]
  simp only [funext (h' _), height_scale, ← Finset.mul_sum, mul_sub]

variable (s : FiniteBayesianInformation E I X)

/-- The unnormalized belief cloud of a prior. -/
def rays (s : FiniteBayesianInformation E I X) (a : Ω) (e : E) : ℝ := s.jointPrior.val (e, a)

def onSimplex (s : FiniteBayesianInformation E I X) : SimplexExpectedScore E :=
  fun p => s.score p.1

theorem bundle_nonneg (A : Finset I) {t : Ω → ℝ} (ht : ∀ x, 0 ≤ t x) (e : E) :
    0 ≤ bundle (rays s) A t e :=
  Finset.sum_nonneg fun a _ => mul_nonneg (s.jointPrior.property.1 (e, a)) (ht _)

theorem cut_nonneg (A B : Finset I) {t : Ω → ℝ} (ht : ∀ x, 0 ≤ t x) (y : Ω) (e : E) :
    0 ≤ cut (rays s) A B t y e := by
  apply Finset.sum_nonneg
  intro a _
  apply mul_nonneg (s.jointPrior.property.1 (e, a))
  split
  · exact ht _
  exact le_rfl

theorem unit_nonneg {Y : Type} [DecidableEq Y] (x y : Y) : 0 ≤ unitRow x y := by
  unfold unitRow
  split <;> norm_num

theorem roof_eq (A : Finset I) : roof (rays s) (onSimplex s) A = weakSignalValue s A := by
  rw [weakSignalValue_groupConditional s A A]
  apply Finset.sum_congr rfl
  intro x _
  have hb (e : E) : bundle (rays s) A (unitRow x) e = ∑ y, groupJointMass s A A x e y := by
    rw [sum_groupJointMass_state]
    simp only [bundle, rays, unitRow, mul_ite, mul_one, mul_zero]
  unfold onSimplex
  rw [height_eval s.score _ (bundle_nonneg s A (unit_nonneg x)), funext hb, sum_groupJointMass]
  simp only [groupConditional, ← Finset.sum_div]

theorem vertex_sum (A B : Finset I) :
    (∑ x, spread (rays s) (onSimplex s) A B (unitRow x)) =
      weakSignalValue s (A ∪ B) - weakSignalValue s A := by
  unfold spread
  rw [Finset.sum_sub_distrib, ← roof_eq s A, weakSignalValue_union_groupJoint s A B]
  apply congrArg (· - roof (rays s) (onSimplex s) A)
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have hc (e : E) : cut (rays s) A B (unitRow x) y e = groupJointMass s A B x e y := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : maskedSignalProfile A a = x <;> simp [ha, unitRow, rays, mul_ite]
  unfold onSimplex
  rw [height_eval s.score _ (cut_nonneg s A B (unit_nonneg x) y), funext hc]
  rfl
end

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.LocalTest

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.LocalTest

/-! ### One column at a time -/

/-- The coordinates of one pooling vector are retention probabilities. -/
def InBox {Y : Type} (t : Y → ℝ) : Prop := ∀ x, 0 ≤ t x ∧ t x ≤ 1

section
variable {E I : Type} {X : I → Type}
  [Fintype E] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
local notation "Ω" => SignalProfile I X

/-- Positive rows pool inside one common cell. At moderate strength they are either
fully in or fully out. Unused labels impose no restrictions besides the box. -/
def Fits (binary : Prop) (P : Ω → E → ℝ) (A B : Finset I) (t : Ω → ℝ) : Prop :=
  InBox t ∧
  (∃ c : Ω, ∀ a, 0 < ∑ e, P a e → 0 < t (maskedSignalProfile A a) →
    maskedSignalProfile (A ∩ B) a = c) ∧
  (binary → ∀ a, 0 < ∑ e, P a e →
    t (maskedSignalProfile A a) = 0 ∨ t (maskedSignalProfile A a) = 1)

/-- A collection of linear-plane tests on the Jensen gap. -/
def Blocks (binary : Prop) (sign : ℝ) (P : Ω → E → ℝ) (G : SimplexExpectedScore E) : Prop :=
  ∀ A B : Finset I, ∀ t : Ω → ℝ, Fits binary P A B t → 0 ≤ sign * offset P G A B t

variable (s : FiniteBayesianInformation E I X)

/-- A factor table need agree with the disclosure on supported inputs. -/
def Rows (A : Finset I) (d : SignalDisclosure I X) (K : Ω → Lottery ℝ d.Output) : Prop :=
  ∀ a, 0 < signalProfileProbability s a → ∀ z,
    (d.kernel a).val z = (K (maskedSignalProfile A a)).val z

/-- The upper comparison is just factorization through the A-label. -/
theorem rows_iff (A : Finset I) (d : SignalDisclosure I X) :
    IsBlackwellBelowOn s d (wholeSignalDisclosure A) ↔ ∃ K, Rows s A d K := by
  have aux (K : Ω → Lottery ℝ d.Output) (a : Ω) (z : d.Output) :
      (∑ x, ((wholeSignalDisclosure A).kernel a).val x * (K x).val z) =
        (K (maskedSignalProfile A a)).val z := by
    change (∑ x, (Lottery.pure (𝕜 := ℝ) (maskedSignalProfile A a)).val x * (K x).val z) = _
    simp [stdSimplex.pure]
  constructor
  · rintro ⟨K, hk⟩
    exact ⟨K, fun a ha z => (hk a ha z).trans (aux K a z)⟩
  · rintro ⟨K, hk⟩
    exact ⟨K, fun a ha z => (hk a ha z).trans (aux K a z).symm⟩

/-- Every column obeys the one-cell restriction: a positive coordinate of the
recovery row identifies the unique cell to which the column may contribute. -/
theorem fits_of_rows {A B : Finset I} {d : SignalDisclosure I X} {binary : Prop}
    {K : Ω → Lottery ℝ d.Output} (rows : Rows s A d K)
    (lo : IsBlackwellBelowOn s (wholeSignalDisclosure (A ∩ B)) d)
    (hd : binary → d.IsDeterministicOn s) (z : d.Output) :
    Fits binary (rays s) A B (fun x => (K x).val z) := by
  refine ⟨fun x => ⟨(K x).property.1 z, (Finset.single_le_sum
    (fun w _ => (K x).property.1 w) (Finset.mem_univ z)).trans_eq (K x).property.2⟩, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := lo
    obtain ⟨c, _, hc⟩ := (Finset.sum_pos_iff_of_nonneg
      (s := Finset.univ) (fun y _ => (g z).property.1 y)).mp
        (show 0 < ∑ y, (g z).val y by rw [(g z).property.2]; exact zero_lt_one)
    refine ⟨c, fun a ha hz => ?_⟩
    have pos : 0 < (d.kernel a).val z := (rows a ha z).symm ▸ hz
    have hsum := (mul_pos pos hc).trans_le (Finset.single_le_sum
      (f := fun w => (d.kernel a).val w * (g w).val c)
      (fun w _ => mul_nonneg ((d.kernel a).property.1 w) ((g w).property.1 c))
      (Finset.mem_univ z))
    rw [← hg a ha c] at hsum
    change 0 < (Lottery.pure (𝕜 := ℝ) (maskedSignalProfile (A ∩ B) a)).val c at hsum
    by_contra hne
    simp [stdSimplex.pure, Ne.symm hne] at hsum
  · intro h a ha
    obtain ⟨summary, he⟩ := hd h
    dsimp only
    rw [← rows a ha z, he a ha]
    by_cases hz : z = summary a <;> simp [stdSimplex.pure, hz]

/-- The two evaluations on a finite report column are precisely its two heights. -/
theorem sum_spread {A : Finset I} (B : Finset I) {d : SignalDisclosure I X}
    {K : Ω → Lottery ℝ d.Output} (rows : Rows s A d K) :
    (∑ z, spread (rays s) (onSimplex s) A B (fun x => (K x).val z)) =
      disclosureWithWholeValue s B d - disclosureValue s d := by
  classical
  have hb (z : d.Output) (e : E) :
      bundle (rays s) A (fun x => (K x).val z) e = disclosureJointMass s d e z := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : 0 < signalProfileProbability s a
    · rw [rows a ha z]; rfl
    simp [rays, jointPrior_eq_zero_of_not_supported s e a ha]
  have hc (z : d.Output) (y : Ω) (e : E) :
      cut (rays s) A B (fun x => (K x).val z) y e = disclosureWithWholeJointMass s B d e (y, z) := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : 0 < signalProfileProbability s a
    · dsimp only
      rw [rows a ha z]; rfl
    simp [rays, jointPrior_eq_zero_of_not_supported s e a ha]
  have hn (z : d.Output) (x : Ω) : 0 ≤ (K x).val z := (K x).property.1 z
  unfold spread disclosureWithWholeValue disclosureValue onSimplex
  rw [Finset.sum_sub_distrib, Fintype.sum_prod_type_right]
  apply congrArg₂ (fun x y : ℝ => x - y)
  · apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro y _
    rw [height_eval s.score _ (cut_nonneg s A B (hn z) y), funext (hc z y)]
    rfl
  apply Finset.sum_congr rfl
  intro z _
  rw [height_eval s.score _ (bundle_nonneg s A (hn z)), funext (hb z)]
  rfl

/-- The signed comparison decomposes additively over columns. -/
theorem sum_offset {A : Finset I} (B : Finset I) {d : SignalDisclosure I X}
    {K : Ω → Lottery ℝ d.Output} (rows : Rows s A d K) :
    (∑ z, offset (rays s) (onSimplex s) A B (fun x => (K x).val z)) =
      (disclosureWithWholeValue s B d - disclosureValue s d) -
        (weakSignalValue s (A ∪ B) - weakSignalValue s A) := by
  unfold offset
  rw [Finset.sum_sub_distrib, sum_spread s B rows, ← vertex_sum s A B, Finset.sum_comm]
  simp only [← Finset.sum_mul, (K _).property.2, one_mul]
end

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.LocalTest

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.LocalTest

open FiniteWitness

/-! ### Realizing a single displacement, without other losses -/

section
variable {R Y : Type} [Fintype Y] [DecidableEq Y] (l : Option R ≃ Y)
  {t : R → ℝ} (ht : InBox t)

/-- Pool a selected fraction of each row, and reveal its label on the remainder. -/
noncomputable def poolRow (x : R) : Lottery ℝ Y :=
  Lottery.mix (t x) (ht x).1 (ht x).2 (Lottery.pure (l none)) (Lottery.pure (l (some x)))

theorem poolRow_none (x : R) : (poolRow l ht x).val (l none) = t x := by
  simp [poolRow, stdSimplex.pure]

theorem poolRow_some [DecidableEq R] (x y : R) :
    (poolRow l ht x).val (l (some y)) = (1 - t y) * unitRow y x := by
  by_cases h : x = y <;> simp [poolRow, stdSimplex.pure, unitRow, h, Ne.symm]

theorem poolRow_expectation (x : R) (f : Y → ℝ) :
    (∑ z, (poolRow l ht x).val z * f z) = t x * f (l none) + (1 - t x) * f (l (some x)) := by
  change wsum (poolRow l ht x) f = _
  rw [poolRow, wsum_mix, wsum_pure_apply, wsum_pure_apply]
end

section
variable {E I : Type} {X : I → Type}
  [Fintype E] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
local notation "Ω" => SignalProfile I X
variable {Y : Type} [Fintype Y] [DecidableEq Y] (l : Option (SignalProfile I X) ≃ Y) {t : SignalProfile I X → ℝ}

noncomputable def pool (A : Finset I) (ht : InBox t) : SignalDisclosure I X where
  Output := Y
  outputFintype := inferInstance
  outputDecidableEq := inferInstance
  kernel a := poolRow l ht (maskedSignalProfile A a)

theorem offset_vertex (P : Ω → E → ℝ) (G : SimplexExpectedScore E) (A B : Finset I)
    (k : ℝ) (y : Ω) : offset P G A B (fun x => k * unitRow y x) = 0 := by
  rw [offset, spread_scale]
  simp only [mul_assoc, ← Finset.mul_sum]
  simp [unitRow, ite_mul]

variable (s : FiniteBayesianInformation E I X) {A B : Finset I} {binary : Prop}

theorem pool_lo (h : Fits binary (rays s) A B t) :
    IsBlackwellBelowOn s (wholeSignalDisclosure (A ∩ B)) (pool l A h.1) := by
  obtain ⟨c, hc⟩ := h.2.1
  let r : Y → Ω := fun z => recover (maskedSignalProfile (A ∩ B)) c (l.symm z)
  refine ⟨fun z => Lottery.pure (r z), fun a ha y => ?_⟩
  let f := fun z => (Lottery.pure (𝕜 := ℝ) (r z)).val y
  change (Lottery.pure (𝕜 := ℝ) (maskedSignalProfile (A ∩ B) a)).val y =
    ∑ z, (poolRow l h.1 (maskedSignalProfile A a)).val z * f z
  rw [poolRow_expectation]
  simp only [f, r, Equiv.symm_apply_apply, recover,
    maskedSignalProfile_subset_comp _ _ Finset.inter_subset_left]
  rcases (h.1 (maskedSignalProfile A a)).1.eq_or_lt with hz | hp
  · simp [← hz]
  rw [hc a ha hp]
  ring

theorem pool_det (h : Fits binary (rays s) A B t) (hd : binary) :
    (pool l A h.1).IsDeterministicOn s := by
  refine ⟨fun a => if t (maskedSignalProfile A a) = 0 then l (some (maskedSignalProfile A a))
    else l none, fun a ha => ?_⟩
  apply Subtype.ext
  funext z
  change (poolRow l h.1 (maskedSignalProfile A a)).val z =
    (Lottery.pure (𝕜 := ℝ) (if t (maskedSignalProfile A a) = 0 then l (some (maskedSignalProfile A a))
    else l none)).val z
  rcases h.2.2 hd a ha with hz | hz <;> simp [poolRow, Lottery.mix, stdSimplex.mix, hz] <;> rfl

theorem pool_gap (A B : Finset I) (ht : InBox t) :
    (disclosureWithWholeValue s B (pool l A ht) - disclosureValue s (pool l A ht)) -
      (weakSignalValue s (A ∪ B) - weakSignalValue s A) = offset (rays s) (onSimplex s) A B t := by
  have rows : Rows s A (pool l A ht) (poolRow l ht) := fun _ _ _ => rfl
  rw [← sum_offset s B rows]
  change (∑ z : Y, offset (rays s) (onSimplex s) A B (fun x => (poolRow l ht x).val z)) = _
  rw [← Equiv.sum_comp l, Fintype.sum_option]
  simp only [poolRow_none, poolRow_some, offset_vertex, Finset.sum_const_zero, add_zero]

theorem pool_hi (A : Finset I) (ht : InBox t) :
    IsBlackwellBelowOn s (pool l A ht) (wholeSignalDisclosure A) :=
  (rows_iff s A _).mpr ⟨poolRow l ht, fun _ _ _ => rfl⟩

/-- The single-bundle tests are exact, in both directions and both strengths. -/
theorem blocks_iff_finite (binary : Prop) (sign : ℝ) :
    Blocks binary sign (rays s) (onSimplex s) ↔
    ∀ A B : Finset I, ∀ d : SignalDisclosure I X,
      (binary → d.IsDeterministicOn s) →
      IsBlackwellBelowOn s (wholeSignalDisclosure (A ∩ B)) d →
      IsBlackwellBelowOn s d (wholeSignalDisclosure A) →
      0 ≤ sign * ((disclosureWithWholeValue s B d - disclosureValue s d) -
        (weakSignalValue s (A ∪ B) - weakSignalValue s A)) := by
  constructor
  · intro test A B d hd lo hi
    obtain ⟨K, rows⟩ := (rows_iff s A d).mp hi
    rw [← sum_offset s B rows, Finset.mul_sum]
    exact Finset.sum_nonneg fun z _ => test A B _ (fits_of_rows s rows lo hd z)
  intro check A B t h
  let l := Equiv.refl (Option Ω)
  rw [← pool_gap l s A B h.1]
  exact check A B _ (pool_det l s h) (pool_lo l s h) (pool_hi l s A h.1)
end

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.LocalTest

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.LocalTest

open Filter Topology

/-! ### Rational approximations that stay on the exact face -/

/-- Convergence preserving nonnegativity and the zero pattern. -/
private structure Stable (u : ℕ → ℝ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  each : ∀ n, 0 ≤ u n
  pos : ∀ n, 0 < u n ↔ 0 < a
  lim : Tendsto u atTop (𝓝 a)

private theorem Stable.const {a : ℝ} (ha : 0 ≤ a) : Stable (fun _ => a) a :=
  ⟨ha, fun _ => ha, fun _ => Iff.rfl, tendsto_const_nhds⟩

private theorem Stable.scale {u : ℕ → ℝ} {a b : ℝ} (h : Stable u a) (hb : 0 ≤ b) :
    Stable (fun n => b * u n) (b * a) := by
  refine ⟨mul_nonneg hb h.nonneg, fun n => mul_nonneg hb (h.each n), ?_, h.lim.const_mul b⟩
  intro n
  rcases hb.eq_or_lt with hz | hp
  · simp [← hz]
  simp only [mul_pos_iff_of_pos_left hp, h.pos n]

private theorem Stable.total {R : Type} [Fintype R] {u : ℕ → R → ℝ} {a : R → ℝ}
    (h : ∀ i, Stable (fun n => u n i) (a i)) :
    Stable (fun n => ∑ i, u n i) (∑ i, a i) := by
  have ha := fun i (_ : i ∈ Finset.univ) => (h i).nonneg
  have hn := fun n i (_ : i ∈ Finset.univ) => (h i).each n
  refine ⟨Finset.sum_nonneg ha, fun n => Finset.sum_nonneg (hn n), ?_,
    tendsto_finsetSum _ (fun i _ => (h i).lim)⟩
  intro n
  simp only [Finset.sum_pos_iff_of_nonneg (hn n), Finset.sum_pos_iff_of_nonneg ha, (h _).pos]

/-- No continuity is required across support faces, including at zero mass. -/
private theorem height_limit {E : Type} [Fintype E] (g : (E → ℝ) → ℝ)
    (hg : ConvexOn ℝ {p | IsProbabilityVector p} g) {u : ℕ → E → ℝ} {a : E → ℝ}
    (h : ∀ e, Stable (fun n => u n e) (a e)) :
    Tendsto (fun n => height (fun p => g p.1) (u n)) atTop (𝓝 (height (fun p => g p.1) a)) := by
  classical
  have m := Stable.total h
  have hn (n : ℕ) (e : E) : 0 ≤ u n e := (h e).each n
  simp only [height_eval g a (fun e => (h e).nonneg), height_eval g _ (hn _)]
  rcases m.nonneg.eq_or_lt with h0 | hm
  · have hz (n : ℕ) : ∑ e, u n e = 0 := le_antisymm
      (le_of_not_gt fun hp => (ne_of_lt ((m.pos n).mp hp)) h0) (m.each n)
    simp only [hz, ← h0, zero_mul]
    exact tendsto_const_nhds
  let S := Finset.univ.filter (fun e => 0 < a e)
  let F : Set (E → ℝ) := {p | IsProbabilityVector p ∧ ∀ e, e ∈ S ↔ 0 < p e}
  let norm := fun z : E → ℝ => fun e => z e / ∑ j, z j
  have ha : norm a ∈ F := by
    refine ⟨probabilityVector_of_normalized_masses _ (fun e => (h e).nonneg) hm, ?_⟩
    intro e
    simp [S, norm, div_pos_iff_of_pos_right hm]
  have hu (n : ℕ) : norm (u n) ∈ F := by
    have hmn := (m.pos n).mpr hm
    refine ⟨probabilityVector_of_normalized_masses _ (hn n) hmn, ?_⟩
    intro e
    simp [S, norm, div_pos_iff_of_pos_right hmn, (h e).pos n]
  have ht : Tendsto (fun n => norm (u n)) atTop (𝓝 (norm a)) :=
    tendsto_pi_nhds.mpr fun e => (h e).lim.div m.lim hm.ne'
  have hc : ContinuousWithinAt g F (norm a) := convexScore_continuousOn_supportFace g hg S _ ha
  exact m.lim.mul (hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,
    Eventually.of_forall hu⟩))

private theorem rat_seq {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ u : ℕ → ℚ, Stable (fun n => (u n : ℝ)) a ∧
      ∀ n, (u n : ℝ) ≤ a ∧ (a = 1 → (u n : ℝ) = 1) := by
  rcases ha.eq_or_lt with h | hp
  · subst a
    exact ⟨fun _ => 0, by simpa using (Stable.const (le_refl (0 : ℝ))), by simp⟩
  rcases ha'.eq_or_lt with h | hl
  · subst a
    exact ⟨fun _ => 1, by simpa using (Stable.const (zero_le_one : (0 : ℝ) ≤ 1)), by simp⟩
  have bounds (n : ℕ) := exists_rat_btwn (show max 0 (a - 1 / ((n : ℝ) + 1)) < a from
    max_lt hp (sub_lt_self _ (by positivity)))
  choose u hu using bounds
  have hu0 (n) : 0 < (u n : ℝ) := lt_of_le_of_lt (le_max_left _ _) (hu n).1
  refine ⟨u, ⟨ha, fun n => (hu0 n).le, fun n => iff_of_true (hu0 n) hp, ?_⟩,
    fun n => ⟨(hu n).2.le, fun he => (hl.ne he).elim⟩⟩
  have lb := (tendsto_const_nhds (x := a) (f := atTop (α := ℕ))).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at lb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lb tendsto_const_nhds
    (fun n => le_trans (le_max_right _ _) (hu n).1.le) (fun n => (hu n).2.le)

section
variable {E I : Type} {X : I → Type}
  [Fintype E] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
local notation "Ω" => SignalProfile I X
variable (s : FiniteBayesianInformation E I X)

private theorem offset_limit (A B : Finset I) {u : ℕ → Ω → ℝ} {t : Ω → ℝ}
    (h : ∀ x, Stable (fun n => u n x) (t x)) :
    Tendsto (fun n => offset (rays s) (onSimplex s) A B (u n)) atTop
      (𝓝 (offset (rays s) (onSimplex s) A B t)) := by
  unfold offset spread onSimplex
  refine Tendsto.sub (Tendsto.sub (tendsto_finsetSum _ ?_) ?_) (tendsto_finsetSum _ ?_)
  · intro y _
    apply height_limit _ s.convexOn_score
    intro e
    unfold cut
    apply Stable.total
    intro a
    by_cases hya : maskedSignalProfile B a = y
    · simp only [hya, ite_true]
      exact (h _).scale (s.jointPrior.property.1 (e, a))
    simp only [hya, ite_false, mul_zero]
    exact Stable.const le_rfl
  · apply height_limit _ s.convexOn_score
    intro e
    unfold bundle
    exact Stable.total fun a => (h _).scale (s.jointPrior.property.1 (e, a))
  intro x _
  exact (h x).lim.mul_const _

/-- Strict violations persist for rational coordinates. This applies even to real
priors and scores with discontinuities at the boundary of the simplex. -/
theorem rational_violation {A B : Finset I} {t : Ω → ℝ} {binary : Prop} {sign : ℝ}
    (h : Fits binary (rays s) A B t) (neg : sign * offset (rays s) (onSimplex s) A B t < 0) :
    ∃ r : Ω → ℚ, Fits binary (rays s) A B (fun x => (r x : ℝ)) ∧
      sign * offset (rays s) (onSimplex s) A B (fun x => (r x : ℝ)) < 0 := by
  choose q hq bound using fun x => rat_seq (h.1 x).1 (h.1 x).2
  let u : ℕ → Ω → ℝ := fun n x => (q x n : ℝ)
  have lim := (offset_limit s A B (u := u) (t := t) hq).const_mul sign
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const neg).exists
  refine ⟨fun x => q x n, ⟨fun x => ⟨(hq x).each n, (bound x n).1.trans (h.1 x).2⟩, ?_, ?_⟩, hn⟩
  · obtain ⟨c, hc⟩ := h.2.1
    exact ⟨c, fun a ha hp => hc a ha (((hq _).pos n).mp hp)⟩
  intro hb a ha
  rcases h.2.2 hb a ha with hz | hone
  · exact Or.inl (le_antisymm ((bound _ n).1.trans_eq hz) ((hq _).each n))
  exact Or.inr ((bound _ n).2 hone)
end

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.LocalTest

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.LocalTest

open FiniteWitness

/-! ### The tests: rational stencils independent of the prior and of the score -/

section
variable {E I : Type} {X : I → Type}
  [Fintype E] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
local notation "Ω" => SignalProfile I X

/-- A rational stencil in a single cell of the overlap. For deterministic pooling
these are just indicators of subsets of that cell. -/
def Stencil (binary : Prop) (A B : Finset I) (r : Ω → ℚ) : Prop :=
  (∀ x, 0 ≤ r x ∧ r x ≤ 1) ∧
  (∃ c : Ω, ∀ x, 0 < r x → maskedSignalProfile (A ∩ B) x = c) ∧
  (binary → ∀ x, r x = 0 ∨ r x = 1)

/-- Test the two sides of a plane by evaluating the score at rationally marked
barycentres. The beliefs and their masses can be real. -/
def Planes (binary : Prop) (sign : ℝ) (P : Ω → E → ℝ) (G : SimplexExpectedScore E) : Prop :=
  ∀ A B : Finset I, ∀ r : Ω → ℚ, Stencil binary A B r →
    0 ≤ sign * offset P G A B (fun x => (r x : ℝ))

/-- Six independent checks, using sums, projections, and simplex evaluations. -/
def cloudTest (property : InformationalProperty) (P : Ω → E → ℝ) (G : SimplexExpectedScore E) : Prop :=
  match property with
  | .weakSubstitutes => Squares (roof P G)
  | .weakComplements => Squares (fun A => -roof P G A)
  | .moderateSubstitutes => Planes True 1 P G
  | .moderateComplements => Planes True (-1) P G
  | .strongSubstitutes => Planes False 1 P G
  | .strongComplements => Planes False (-1) P G

variable (s : FiniteBayesianInformation E I X) {A B : Finset I} {binary : Prop}

theorem Stencil.fits {r : Ω → ℚ} (h : Stencil binary A B r) :
    Fits binary (rays s) A B (fun x => (r x : ℝ)) := by
  refine ⟨fun x => by dsimp only; exact_mod_cast h.1 x, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := h.2.1
    refine ⟨c, fun a _ ha => ?_⟩
    rw [← maskedSignalProfile_subset_comp _ A Finset.inter_subset_left a]
    exact hc _ (by simpa using ha)
  intro hb a _
  dsimp only
  exact_mod_cast h.2.2 hb (maskedSignalProfile A a)

theorem spread_congr {t u : Ω → ℝ} (B : Finset I)
    (h : ∀ a, 0 < signalProfileProbability s a → t (maskedSignalProfile A a) = u (maskedSignalProfile A a)) :
    spread (rays s) (onSimplex s) A B t = spread (rays s) (onSimplex s) A B u := by
  have hb : bundle (rays s) A t = bundle (rays s) A u := by
    funext e
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : 0 < signalProfileProbability s a
    · rw [h a ha]
    simp [rays, jointPrior_eq_zero_of_not_supported s e a ha]
  have hc : cut (rays s) A B t = cut (rays s) A B u := by
    funext y e
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : 0 < signalProfileProbability s a
    · rw [h a ha]
    simp [rays, jointPrior_eq_zero_of_not_supported s e a ha]
  rw [spread, spread, hb, hc]

theorem offset_congr {t u : Ω → ℝ} (B : Finset I)
    (h : ∀ a, 0 < signalProfileProbability s a → t (maskedSignalProfile A a) = u (maskedSignalProfile A a)) :
    offset (rays s) (onSimplex s) A B t = offset (rays s) (onSimplex s) A B u := by
  rw [offset, offset, spread_congr s B h]
  apply congrArg (spread (rays s) (onSimplex s) A B u - ·)
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : t x = u x
  · rw [he]
  have hz : spread (rays s) (onSimplex s) A B (unitRow x) = 0 := by
    have vanish (a : Ω) (ha : 0 < signalProfileProbability s a) :
        unitRow x (maskedSignalProfile A a) = 0 * unitRow x (maskedSignalProfile A a) := by
      have hne : maskedSignalProfile A a ≠ x := fun hx => he (hx ▸ h a ha)
      simp [unitRow, hne]
    rw [spread_congr s (A := A) (t := unitRow x) (u := fun y => 0 * unitRow x y) B vanish,
      spread_scale, zero_mul]
  simp only [hz, mul_zero]

/-- Discard unused labels to get a prior-independent test domain. -/
theorem stencil_violation {sign : ℝ} {t : Ω → ℝ} (h : Fits binary (rays s) A B t)
    (neg : sign * offset (rays s) (onSimplex s) A B t < 0) :
    ∃ r : Ω → ℚ, Stencil binary A B r ∧
      sign * offset (rays s) (onSimplex s) A B (fun x => (r x : ℝ)) < 0 := by
  classical
  obtain ⟨r, hr, hneg⟩ := rational_violation s h neg
  let used (x : Ω) := ∃ a, 0 < signalProfileProbability s a ∧ maskedSignalProfile A a = x
  let u := fun x => if used x then r x else 0
  refine ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    by_cases hx : used x
    · rw [show u x = r x from if_pos hx]
      have hh := hr.1 x
      dsimp only at hh
      exact_mod_cast hh
    simp [u, hx]
  · obtain ⟨c, hc⟩ := hr.2.1
    refine ⟨c, fun x hx => ?_⟩
    have hu : used x := by by_contra hn; simp [u, hn] at hx
    rw [show u x = r x from if_pos hu] at hx
    obtain ⟨a, ha, rfl⟩ := hu
    rw [maskedSignalProfile_subset_comp _ _ Finset.inter_subset_left]
    exact hc a ha (by simpa using hx)
  · intro hb x
    by_cases hu : used x
    · rw [show u x = r x from if_pos hu]
      obtain ⟨a, ha, rfl⟩ := hu
      have hh := hr.2.2 hb a ha
      dsimp only at hh
      exact_mod_cast hh
    simp [u, hu]
  · have hh (a : Ω) (ha : 0 < signalProfileProbability s a) :
        (u (maskedSignalProfile A a) : ℝ) = (r (maskedSignalProfile A a) : ℝ) := by
      have hu : used (maskedSignalProfile A a) := ⟨a, ha, rfl⟩
      simp [u, hu]
    rw [offset_congr s (A := A) (t := fun x => (u x : ℝ)) (u := fun x => (r x : ℝ)) B hh]
    exact hneg

theorem planes_iff (binary : Prop) (sign : ℝ) :
    Planes binary sign (rays s) (onSimplex s) ↔ Blocks binary sign (rays s) (onSimplex s) := by
  constructor
  · intro test A B t h
    by_contra hn
    obtain ⟨r, hr, neg⟩ := stencil_violation s h (lt_of_not_ge hn)
    exact (test A B r hr).not_gt neg
  intro h A B r hr
  exact h A B _ (hr.fits s)

/-- The original six properties, including arbitrary report spaces. -/
theorem cloud_iff (property : InformationalProperty) :
    cloudTest property (rays s) (onSimplex s) ↔ HasInformationalProperty s property := by
  have hw : roof (rays s) (onSimplex s) = weakSignalValue s := funext (roof_eq s)
  cases property with
  | weakSubstitutes => rw [cloudTest, hw, squares_iff]; rfl
  | weakComplements => rw [cloudTest, hw, neg_squares_iff]; rfl
  | moderateSubstitutes =>
    rw [cloudTest, planes_iff, blocks_iff_finite, HasInformationalProperty, IsModerateSubstitutes]
    simp only [true_implies, one_mul, sub_nonneg]
  | moderateComplements =>
    rw [cloudTest, planes_iff, blocks_iff_finite, HasInformationalProperty, IsModerateComplements]
    simp only [true_implies, neg_one_mul, neg_sub, sub_nonneg]
  | strongSubstitutes =>
    rw [cloudTest, planes_iff, blocks_iff_finite, HasInformationalProperty, isStrongSubstitutes_iff_finite]
    simp only [false_implies, true_implies, one_mul, sub_nonneg]
  | strongComplements =>
    rw [cloudTest, planes_iff, blocks_iff_finite, HasInformationalProperty, isStrongComplements_iff_finite]
    simp only [false_implies, true_implies, neg_one_mul, neg_sub, sub_nonneg]

omit [∀ i, Nonempty (X i)] in
/-- The masses and beliefs of the *full* observation alone determine all cuts. -/
theorem full_ray (a : Ω) (e : E) :
    observationProbability s Finset.univ a * posterior s Finset.univ a e = rays s a e := by
  classical
  have same (b : Ω) : SameOn Finset.univ a b ↔ b = a :=
    ⟨fun h => funext fun i => (h i (Finset.mem_univ i)).symm, fun h _ _ => by rw [h]⟩
  have hm : observationProbability s Finset.univ a = signalProfileProbability s a := by
    simp [observationProbability, same, signalProfileProbability]
  rw [posterior, hm]
  simp only [same, Finset.sum_ite_eq', Finset.mem_univ, ite_true, rays]
  by_cases ha : 0 < signalProfileProbability s a
  · exact mul_div_cancel₀ _ ha.ne'
  simp [jointPrior_eq_zero_of_not_supported s e a ha]
end

/-- On a joint probability table, the rays are its unnormalized columns. -/
def structural (property : InformationalProperty) : StructuralCriterion :=
  fun _ _ _ => fun prior G => cloudTest property (fun a e => prior.val (e, a)) G

/-- On posterior data, take the full observations with their original weights.
No report law, arbitrary kernel, or evaluations of the property enter the test. -/
def geometric (property : InformationalProperty) : PosteriorGeometricCriterion :=
  fun _ _ _ => fun g => cloudTest property
    (fun a e => g.wholeMass Finset.univ a * g.wholePosterior Finset.univ a e) g.score

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.LocalTest

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.LocalTest

/-! ### Writing a rational counterexample in the exact upstream alphabet -/

section
variable {a : InformationAlphabet} {A B : Finset a.Index}
  {r : a.Profile → ℚ} {binary : Prop}

/-- Number the pooled label and all residual labels. -/
noncomputable def labels (a : InformationAlphabet) := Fintype.equivFin (Option a.Profile)

/-- Each row writes two rational weights, with zero in every other column. -/
noncomputable def encodePool (h : Stencil binary A B r) : RationalGarbling a where
  reports := Fintype.card (Option a.Profile)
  kernel v :=
    let x := maskedSignalProfile A v
    Lottery.mix (r x) (h.1 x).1 (h.1 x).2
      (Lottery.pure (labels a none)) (Lottery.pure (labels a (some x)))

theorem encodePool_disclosure (s : FiniteBayesianInformation a.State a.Index a.Signal)
    (h : Stencil binary A B r) :
    (encodePool (a := a) h).disclosure = pool (labels a) A (h.fits s).1 := by
  let emit : (a.Profile → Lottery ℝ (Fin (Fintype.card (Option a.Profile)))) →
      SignalDisclosure a.Index a.Signal := fun k =>
    { Output := Fin (Fintype.card (Option a.Profile)), kernel := k }
  change emit (fun v => lotteryToReal ((encodePool h).kernel v)) =
    emit (fun v => poolRow (labels a) (h.fits s).1 (maskedSignalProfile A v))
  apply congrArg emit
  funext v
  apply Subtype.ext
  funext z
  simp [encodePool, poolRow, lotteryToReal, Lottery.mix, stdSimplex.mix, Lottery.pure,
    stdSimplex.pure, apply_ite Rat.cast]
end

/-- Direction of the supporting-plane comparison. -/
def orientation : InformationalProperty → ℝ
  | .weakSubstitutes | .moderateSubstitutes | .strongSubstitutes => 1
  | .weakComplements | .moderateComplements | .strongComplements => -1

def IsModerate (p : InformationalProperty) : Prop :=
  p = .moderateSubstitutes ∨ p = .moderateComplements

def IsPartial (p : InformationalProperty) : Prop :=
  p = .moderateSubstitutes ∨ p = .moderateComplements ∨
  p = .strongSubstitutes ∨ p = .strongComplements

/-- The negative tests may use this restricted format. For moderate labels
all entries, including rows outside the support, are bits. -/
def Normal {a : InformationAlphabet} (p : InformationalProperty) : CertificationOutput a → Prop
  | .disclosureViolation _ _ g => IsModerate p →
      g.reports = Fintype.card (Option a.Profile) ∧
      ∀ x z, (g.kernel x).val z = 0 ∨ (g.kernel x).val z = 1
  | _ => True

private theorem reject_pool (I : RationalInformationInput) {p : InformationalProperty}
    (kind : IsPartial p) (hn : ¬ Planes (IsModerate p) (orientation p)
      (rays I.source) (onSimplex I.source)) :
    ∃ c : CertificationOutput I.alphabet, c ≠ .accept ∧ c.Valid I p ∧ Normal p c := by
  unfold Planes at hn
  push Not at hn
  obtain ⟨A, B, r, h, bad⟩ := hn
  have hh := h.fits I.source
  refine ⟨.disclosureViolation A B (encodePool (a := I.alphabet) h), by simp, ?_, ?_⟩
  case refine_2 =>
    intro hm
    refine ⟨rfl, fun x z => ?_⟩
    rcases h.2.2 hm (maskedSignalProfile A x) with hz | hz <;>
      simp [encodePool, Lottery.mix, stdSimplex.mix, Lottery.pure, stdSimplex.pure, hz] <;>
      exact (Classical.em _).symm
  rw [CertificationOutput.Valid, encodePool_disclosure I.source h]
  refine ⟨kind, pool_det _ _ hh, pool_lo _ _ hh, pool_hi _ _ _ hh.1, ?_⟩
  rw [← pool_gap (labels I.alphabet) I.source A B hh.1] at bad
  rcases kind with rfl | rfl | rfl | rfl <;>
    simpa only [orientation, ViolatesMarginal, one_mul, neg_one_mul, neg_sub, sub_neg] using bad

theorem normal_negative (I : RationalInformationInput) (p : InformationalProperty)
    (hn : ¬ HasInformationalProperty I.source p) :
    ∃ c : CertificationOutput I.alphabet, c ≠ .accept ∧ c.Valid I p ∧ Normal p c := by
  cases p with
  | weakSubstitutes =>
    change ¬ IsLatticeSubmodular (weakSignalValue I.source) at hn
    unfold IsLatticeSubmodular at hn
    push Not at hn
    obtain ⟨S, T, U, hlo, hhi, h⟩ := hn
    exact ⟨.weakViolation S T U, by simp, ⟨Or.inl rfl, hlo, hhi, h⟩, trivial⟩
  | weakComplements =>
    change ¬ IsLatticeSupermodular (weakSignalValue I.source) at hn
    unfold IsLatticeSupermodular at hn
    push Not at hn
    obtain ⟨S, T, U, hlo, hhi, h⟩ := hn
    exact ⟨.weakViolation S T U, by simp, ⟨Or.inr rfl, hlo, hhi, h⟩, trivial⟩
  | moderateSubstitutes | moderateComplements | strongSubstitutes | strongComplements =>
    apply reject_pool I (by simp [IsPartial])
    rw [← cloud_iff] at hn
    simpa [cloudTest, IsModerate, orientation] using hn

/-- The explicit negative constructor with rational entries is complete for all six
properties. Soundness uses the upstream arbitrary-output model. -/
theorem rational_negative_iff (I : RationalInformationInput) (p : InformationalProperty) :
    (∃ c : CertificationOutput I.alphabet, c ≠ .accept ∧ c.Valid I p) ↔
      ¬ HasInformationalProperty I.source p := by
  constructor
  · rintro ⟨c, hc, hv⟩
    exact hv.rejects hc
  intro hn
  obtain ⟨c,hc,hv,_⟩ := normal_negative I p hn
  exact ⟨c,hc,hv⟩

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.LocalTest

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Audit
open WordRAM WordRAM.FiniteData

/-! ### Charging the original Word-RAM interpreter -/

private theorem step_pos (w : ℕ) (p : Program) (s : MachineState) :
    0 < (WordRAM.step w p s).cost := by
  unfold WordRAM.step
  cases p.code[s.pc]? with
  | none => exact Nat.zero_lt_succ _
  | some i =>
    cases i <;> try exact Nat.zero_lt_succ _
    case halt a b =>
      by_cases h : s.registers a + s.registers b ≤ wordModulus w <;>
        simp only [h, ite_true, ite_false] <;> exact Nat.zero_lt_succ _
    case div dst left right | mod dst left right =>
      conv => rhs; arg 1; whnf
      by_cases h : s.registers right = 0 <;> simp only [h, ite_true, ite_false] <;>
        exact Nat.zero_lt_succ _

/-- A cheaper halting run is reproduced exactly using the cost ceiling as fuel. -/
theorem execute_again {w n m : ℕ} {p : Program} {s : MachineState} {out : List ℕ}
    (h : (execute w p n s).termination = .halted out) (hc : (execute w p n s).cost ≤ m) :
    execute w p m s = execute w p n s := by
  induction n generalizing s m with
  | zero => simp [execute] at h
  | succ n ih =>
    have hp := step_pos w p s
    cases hst : (WordRAM.step w p s).status with
    | running =>
      simp only [execute, hst] at h hc
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      have hr := ih (m := k) h (by omega)
      simp only [execute, hst, hr]
    | halted o =>
      simp only [execute, hst] at hc
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      simp only [execute, hst]
    | faulted => simp [execute, hst] at h

/-- One bounded simulation; reject faults, overruns and non-bit output words. -/
def readAt (model : Model) (p : Program) (budget : ℕ) (x : Code) : Option Code :=
  let r := Search.execution model p budget x
  if r.cost ≤ budget then
    match r.termination with
    | .halted ys => ofWords ys
    | _ => none
  else none

private theorem ofWords_only {u : List ℕ} {y : Code} (h : ofWords u = some y) : u = words y := by
  induction u generalizing y with
  | nil => simp [ofWords] at h; subst y; rfl
  | cons b u ih =>
    match b with
    | 0 | 1 =>
      simp only [ofWords, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      rw [ih ht]
      rfl
    | _ + 2 => simp [ofWords] at h

theorem readAt_iff {model : Model} {p : Program} {budget : ℕ} {x y : Code} :
    readAt model p budget x = some y ↔
      (Search.execution model p budget x).termination = .halted (words y) ∧
      (Search.execution model p budget x).cost ≤ budget := by
  unfold readAt
  dsimp only
  constructor
  · split
    · rename_i h
      split
      · rename_i z hz
        intro he
        exact ⟨hz.trans (congrArg Termination.halted (ofWords_only he)), h⟩
      · simp
    · simp
  rintro ⟨he, hc⟩
  rw [if_pos hc, he]
  exact encoding.decode_encode y

theorem readAt_of_halts {model : Model} {p : Program} {budget fuel : ℕ} {x y : Code}
    (h : (Search.execution model p fuel x).termination = .halted (words y))
    (hc : (Search.execution model p fuel x).cost ≤ budget) : readAt model p budget x = some y := by
  have he : Search.execution model p budget x = Search.execution model p fuel x := execute_again h hc
  rw [readAt_iff, he]
  exact ⟨h, hc⟩

/-- One executable test for a positive certificate, with an explicit fuel value. -/
def check (v : PositiveInformationVerifier) (x y : Code) : Bool :=
  let z := pairCode x y
  readAt v.model v.program (v.coefficient * (bitSize v.model z + 1) ^ v.exponent) z == some [true]

theorem check_iff {v : PositiveInformationVerifier} {x y : Code} :
    check v x y = true ↔ v.Accepts x y := by
  simp only [check, beq_iff_eq]
  constructor
  · intro h
    exact ⟨_, readAt_iff.mp h⟩
  rintro ⟨_, h, hc⟩
  exact readAt_of_halts h hc

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Audit

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Audit
open WordRAM WordRAM.FiniteData

private abbrev Op := ℕ × ℕ × ℕ × ℕ

/-- Enumerate the original instruction set by opcode and operand fields. -/
private def readOp : Op → Instruction
  | (0, a, b, _) => .halt a b
  | (1, a, b, _) => .constant a b
  | (2, a, b, _) => .move a b
  | (3, a, b, _) => .load a b
  | (4, a, b, _) => .store a b
  | (5, a, b, c) => .add a b c
  | (6, a, b, c) => .sub a b c
  | (7, a, b, c) => .mul a b c
  | (8, a, b, c) => .div a b c
  | (9, a, b, c) => .mod a b c
  | (10, a, b, c) => .equal a b c
  | (11, a, b, c) => .notEqual a b c
  | (12, a, b, c) => .lessThan a b c
  | (13, a, b, c) => .lessEqual a b c
  | (14, a, b, c) => .greaterThan a b c
  | (15, a, b, c) => .greaterEqual a b c
  | (16, a, b, _) => .bitNot a b
  | (17, a, b, c) => .bitAnd a b c
  | (18, a, b, c) => .bitOr a b c
  | (19, a, b, c) => .bitXor a b c
  | (20, a, b, c) => .shiftLeft a b c
  | (21, a, b, c) => .shiftRight a b c
  | (22, a, _, _) => .jump a
  | (23, a, b, c) => .branch a b c
  | _ => .jump 0

private theorem readOp_surjective : Function.Surjective readOp := by
  intro i
  cases i with
  | halt a b => exact ⟨(0, a, b, 0), rfl⟩
  | constant a b => exact ⟨(1, a, b, 0), rfl⟩
  | move a b => exact ⟨(2, a, b, 0), rfl⟩
  | load a b => exact ⟨(3, a, b, 0), rfl⟩
  | store a b => exact ⟨(4, a, b, 0), rfl⟩
  | add a b c => exact ⟨(5, a, b, c), rfl⟩
  | sub a b c => exact ⟨(6, a, b, c), rfl⟩
  | mul a b c => exact ⟨(7, a, b, c), rfl⟩
  | div a b c => exact ⟨(8, a, b, c), rfl⟩
  | mod a b c => exact ⟨(9, a, b, c), rfl⟩
  | equal a b c => exact ⟨(10, a, b, c), rfl⟩
  | notEqual a b c => exact ⟨(11, a, b, c), rfl⟩
  | lessThan a b c => exact ⟨(12, a, b, c), rfl⟩
  | lessEqual a b c => exact ⟨(13, a, b, c), rfl⟩
  | greaterThan a b c => exact ⟨(14, a, b, c), rfl⟩
  | greaterEqual a b c => exact ⟨(15, a, b, c), rfl⟩
  | bitNot a b => exact ⟨(16, a, b, 0), rfl⟩
  | bitAnd a b c => exact ⟨(17, a, b, c), rfl⟩
  | bitOr a b c => exact ⟨(18, a, b, c), rfl⟩
  | bitXor a b c => exact ⟨(19, a, b, c), rfl⟩
  | shiftLeft a b c => exact ⟨(20, a, b, c), rfl⟩
  | shiftRight a b c => exact ⟨(21, a, b, c), rfl⟩
  | jump a => exact ⟨(22, a, 0, 0), rfl⟩
  | branch a b c => exact ⟨(23, a, b, c), rfl⟩

/-- A fixed enumeration of timed programs. The width field stores the factor minus one. -/
structure Ticket where
  width : ℕ
  instructions : List Instruction
  multiplier : ℕ
  degree : ℕ
  deriving Inhabited

private abbrev Record := ℕ × List Op × ℕ × ℕ

private def unpack (r : Record) : Ticket :=
  ⟨r.1, r.2.1.map readOp, r.2.2.1, r.2.2.2⟩

/-- Invalid serializations denote the empty instruction list. -/
def ticket (i : ℕ) : Ticket := ((Encodable.decode (α := Record) i).map unpack).getD default

theorem ticket_surjective : Function.Surjective ticket := by
  rintro ⟨w, ops, k, d⟩
  have he : ∃ xs, List.map readOp xs = ops := by
    induction ops with
    | nil => exact ⟨[], rfl⟩
    | cons x xs ih =>
      obtain ⟨a, rfl⟩ := readOp_surjective x
      obtain ⟨ys, rfl⟩ := ih
      exact ⟨a :: ys, rfl⟩
  obtain ⟨xs, rfl⟩ := he
  exact ⟨Encodable.encode ((w, xs, k, d) : Record), by simp [ticket, unpack]⟩

def Ticket.model (t : Ticket) : Model := ⟨t.width + 1, Nat.succ_pos _⟩

def Ticket.program (t : Ticket) : Program := ⟨t.instructions.toArray⟩

def Ticket.time (t : Ticket) (x : Code) : ℕ := t.multiplier * (1 + bitSize t.model x) ^ t.degree

def Ticket.output (t : Ticket) (x : Code) : Option Code := readAt t.model t.program (t.time x) x

/-- Every actual program and width have an exact serializable representation. -/
theorem represent (m : Model) (p : Program) (k d : ℕ) :
    ∃ t : Ticket, t.model = m ∧ t.program = p ∧ t.multiplier = k ∧ t.degree = d := by
  obtain ⟨n, hn⟩ := m
  obtain ⟨a⟩ := p
  refine ⟨⟨n.pred, a.toList, k, d⟩, ?_, ?_, rfl, rfl⟩
  · simp [Ticket.model]; omega
  simp [Ticket.program]

private theorem length_le (m : Model) (x : Code) : x.length ≤ bitSize m x := by
  have hu : 0 < encoding.width m x := Nat.mul_pos m.widthFactor_pos (Nat.succ_pos _)
  have hl : encoding.size x = x.length := by simp [Encoding.size, encoding, words]
  rw [← hl]
  exact Nat.le_mul_of_pos_right _ hu

/-- Convert the upstream eventual real polynomial to a pointwise integer clock.
The small-size exception is finite because each input bit occupies one word. -/
theorem integer_bound {valid : Code → Prop} {cost : Code → ℕ} {m : Model}
    (h : StrictCostCore.IsEventuallyBoundedByPolynomial
      (fun x : {x // valid x} => bitSize m x.val) (fun x => cost x.val)) :
    ∃ k d : ℕ, ∀ x, valid x → cost x ≤ k * (1 + bitSize m x) ^ d := by
  obtain ⟨c, _, d, n, tail⟩ := h
  obtain ⟨K, hK⟩ := exists_nat_gt c
  obtain ⟨M, hM⟩ := ((List.finite_length_lt Bool n).image cost).exists_le
  refine ⟨K + M, d, fun x hx => ?_⟩
  by_cases hb : n ≤ bitSize m x
  · have bound := tail ⟨x, hx⟩ hb
    have hcoef : c ≤ ((K + M : ℕ) : ℝ) := hK.le.trans (by norm_cast; omega)
    have hu : (cost x : ℝ) ≤ ((K + M : ℕ) : ℝ) * (1 + (bitSize m x : ℝ)) ^ d :=
      bound.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
    exact_mod_cast hu
  have hs := (length_le m x).trans_lt (lt_of_not_ge hb)
  have hm := hM (cost x) ⟨x, hs, rfl⟩
  exact (hm.trans (Nat.le_add_left M K)).trans (Nat.le_mul_of_pos_right _ (by positivity))

/-- A ticket and the polynomial solver interface are equivalent for every bitstream
search relation; no uncharged fuel function is needed in the ticket. -/
theorem ticket_iff (valid : Code → Prop) (sol : Code → Code → Prop) :
    (∃ t : Ticket, ∀ x, valid x → ∃ y, t.output x = some y ∧ sol x y) ↔
      Search.PolynomiallySolvable valid sol := by
  constructor
  · rintro ⟨t, ht⟩
    have hc : ∀ x, valid x → ∃ y,
        (Search.execution t.model t.program (t.time x) x).termination = .halted (words y) ∧ sol x y := by
      intro x hx
      obtain ⟨y, hy, soly⟩ := ht x hx
      exact ⟨y, (readAt_iff.mp hy).1, soly⟩
    refine ⟨t.model, ⟨t.program, t.time, hc⟩, t.multiplier, by positivity, t.degree, 0, ?_⟩
    intro x _
    obtain ⟨_, hy, _⟩ := ht x.val x.property
    have h := (readAt_iff.mp hy).2
    unfold Ticket.time at h
    exact_mod_cast h
  rintro ⟨m, solver, hp⟩
  obtain ⟨k, d, bound⟩ := integer_bound (m := m) (valid := valid)
    (cost := fun x => (Search.execution m solver.program (solver.fuel x) x).cost) hp
  obtain ⟨t, hm, hprog, hk, hd⟩ := represent m solver.program k d
  refine ⟨t, fun x hx => ?_⟩
  obtain ⟨y, hhalt, hy⟩ := solver.correct x hx
  refine ⟨y, ?_, hy⟩
  unfold Ticket.output Ticket.time
  rw [hm, hprog, hk, hd]
  exact readAt_of_halts hhalt (bound x hx)

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Audit

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Audit
open WordRAM WordRAM.FiniteData

/-! ### A two-sided test with finite rational data -/

/-- A counterexample bitstream. Both arms specify the actual data and strict
inequality. In particular there is no semantic accept arm. -/
def Red (I : RationalInformationInput) (p : InformationalProperty) (y : Code) : Prop :=
  (∃ S T U : Finset I.alphabet.Index,
    (CertificationOutput.weakViolation (a := I.alphabet) S T U).code = y ∧
    (p = .weakSubstitutes ∨ p = .weakComplements) ∧ T ∩ U ⊆ S ∧ S ⊆ T ∧
    ViolatesMarginal p
      (weakSignalValue I.source (U ∪ S) - weakSignalValue I.source S)
      (weakSignalValue I.source (U ∪ T) - weakSignalValue I.source T)) ∨
  (∃ (A B : Finset I.alphabet.Index) (g : RationalGarbling I.alphabet),
    (CertificationOutput.disclosureViolation A B g).code = y ∧
    LocalTest.IsPartial p ∧ (LocalTest.IsModerate p → g.disclosure.IsDeterministicOn I.source) ∧
    IsBlackwellBelowOn I.source (wholeSignalDisclosure (A ∩ B)) g.disclosure ∧
    IsBlackwellBelowOn I.source g.disclosure (wholeSignalDisclosure A) ∧
    ViolatesMarginal p
      (disclosureWithWholeValue I.source B g.disclosure - disclosureValue I.source g.disclosure)
      (weakSignalValue I.source (A ∪ B) - weakSignalValue I.source A))

variable {I : RationalInformationInput} {v : PositiveInformationVerifier}
  {p : InformationalProperty} {y : Code}

theorem red_iff : Red I p y ↔
    ∃ c : CertificationOutput I.alphabet, c.code = y ∧ c ≠ .accept ∧ c.Valid I p := by
  constructor
  · rintro (⟨S, T, U, he, hv⟩ | ⟨A, B, g, he, hv⟩)
    · exact ⟨.weakViolation S T U, he, by simp, hv⟩
    exact ⟨.disclosureViolation A B g, he, by simp, hv⟩
  rintro ⟨c, he, hn, hv⟩
  cases c with
  | accept => exact (hn rfl).elim
  | weakViolation S T U => exact Or.inl ⟨S, T, U, he, hv⟩
  | disclosureViolation A B g => exact Or.inr ⟨A, B, g, he, hv⟩

theorem Red.rejects (h : Red I p y) : ¬ HasInformationalProperty I.source p := by
  obtain ⟨_, _, hn, hv⟩ := red_iff.mp h
  exact hv.rejects hn

theorem red_exists (h : ¬ HasInformationalProperty I.source p) : ∃ y, Red I p y := by
  obtain ⟨c, hn, hv⟩ := (LocalTest.rational_negative_iff I p).mpr h
  exact ⟨c.code, red_iff.mpr ⟨c, rfl, hn, hv⟩⟩

/-- A challenger supplies one input and one forbidden response. `none` covers
fault, timeout, excess cost and a non-bit output. -/
structure Trial where
  input : Code
  forbidden : Option Code

/-- A positive answer loses to a checker rejection or a concrete negative witness.
A negative answer loses to a malformed or invalid counterexample or to *any*
checker-accepted certificate. The rival bitstream is fixed for this challenge. -/
def Dispute (v : PositiveInformationVerifier) (p : InformationalProperty)
    (I : RationalInformationInput) (rival : Code) : Option Code → Prop
  | none | some [] => True
  | some (true :: y) => check v (I.code p) y ≠ true ∨ Red I p rival
  | some (false :: y) => ¬ Red I p y ∨ check v (I.code p) rival = true

/-- Admissible forbidden responses, specified without an oracle for any of the six
properties. The learner never reads the witness to admissibility. -/
def Legal (v : PositiveInformationVerifier) (p : InformationalProperty) (e : Trial) : Prop :=
  ∃ (I : RationalInformationInput) (rival : Code), I.code p = e.input ∧
    Dispute v p I rival e.forbidden

/-- The fixed mistake-driven process sees just a pair of bitstrings or a fault. -/
def update (k : ℕ) (e : Trial) : ℕ :=
  if (ticket k).output e.input = e.forbidden then k + 1 else k

def mistakes (xs : List Trial) : ℕ := xs.foldl update 0

/-- A uniform mistake bound over adversarial finite streams. -/
def bounded (v : PositiveInformationVerifier) (p : InformationalProperty) : Prop :=
  ∃ b : ℕ, ∀ xs : List Trial, (∀ e ∈ xs, Legal v p e) → mistakes xs ≤ b

private def Avoids (v : PositiveInformationVerifier) (p : InformationalProperty) (t : Ticket) : Prop :=
  ∀ e, Legal v p e → t.output e.input ≠ e.forbidden

/-- The greatest reachable count indexes a ticket that cannot be challenged. -/
private theorem bounded_iff_avoids : bounded v p ↔ ∃ t, Avoids v p t := by
  classical
  constructor
  · rintro ⟨b, hb⟩
    let reached := fun n => ∃ xs : List Trial, (∀ e ∈ xs, Legal v p e) ∧ mistakes xs = n
    have base : reached 0 := ⟨[], by simp, rfl⟩
    let k := Nat.findGreatest reached b
    obtain ⟨xs, hs, hx⟩ : reached k := Nat.findGreatest_spec (Nat.zero_le b) base
    refine ⟨ticket k, fun e he heq => ?_⟩
    have hall : ∀ a ∈ xs ++ [e], Legal v p a := by
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact hs a h
      exact (List.mem_singleton.mp h).symm ▸ he
    have hnext : mistakes (xs ++ [e]) = k + 1 := by
      change xs.foldl update 0 = k at hx
      simp only [mistakes, List.foldl_append, hx, List.foldl_cons, List.foldl_nil, update, heq, ite_true]
    exact Nat.findGreatest_is_greatest (P := reached) (Nat.lt_succ_self k)
      (hnext.symm.trans_le (hb _ hall)) ⟨_, hall, hnext⟩
  rintro ⟨t, ht⟩
  obtain ⟨k, rfl⟩ := ticket_surjective t
  refine ⟨k, fun xs hx => ?_⟩
  have aux (l : List Trial) (hl : ∀ e ∈ l, Legal v p e) (n : ℕ) (hn : n ≤ k) :
      l.foldl update n ≤ k := by
    induction l generalizing n with
    | nil => exact hn
    | cons e l ih =>
      rw [List.foldl_cons]
      apply ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
      rcases hn.eq_or_lt with rfl | lt
      · simp [update, ht e (hl e (by simp))]
      unfold update
      split <;> omega
  exact aux xs hx 0 (Nat.zero_le _)

private theorem outcome {t : Ticket} (ht : Avoids v p t) (J : RationalInformationInput) :
    (∀ y, v.Accepts (J.code p) y → HasInformationalProperty J.source p) ∧
    (HasInformationalProperty J.source p → ∃ y, v.Accepts (J.code p) y) ∧
    ∃ c : CheckedCertificationOutput J.alphabet,
      t.output (J.code p) = some c.code ∧ c.Valid v p J := by
  have h (z : Code) : ¬ Dispute v p J z (t.output (J.code p)) :=
    fun hd => ht ⟨J.code p, t.output (J.code p)⟩ ⟨J, z, rfl, hd⟩ rfl
  cases ho : t.output (J.code p) with
  | none => exact (h [] (by rw [ho]; trivial)).elim
  | some bits =>
    cases bits with
    | nil => exact (h [] (by rw [ho]; trivial)).elim
    | cons tag y =>
      simp only [ho] at h
      cases tag with
      | true =>
        have ok : v.Accepts (J.code p) y := check_iff.mp (by_contra fun hn => h [] (Or.inl hn))
        have pos : HasInformationalProperty J.source p := by
          by_contra hn
          obtain ⟨z, hz⟩ := red_exists hn
          exact h z (Or.inr hz)
        exact ⟨fun _ _ => pos, fun _ => ⟨y, ok⟩, .positive y, rfl, ok⟩
      | false =>
        have bad : Red J p y := by by_contra hn; exact h [] (Or.inl hn)
        obtain ⟨c, heq, hn, hv⟩ := red_iff.mp bad
        exact ⟨fun z hz => (h z (Or.inr (check_iff.mpr hz))).elim,
          fun hp => (bad.rejects hp).elim, .negative c, by rw [CheckedCertificationOutput.code, heq], hn, hv⟩

/-- Bounded mistakes give a fixed clocked solver with no access to the stream at
run time. Conversely any certified solver bounds the mistakes by its index. -/
theorem bounded_iff (v : PositiveInformationVerifier) (p : InformationalProperty) :
    bounded v p ↔ CheckedRationalExpressionCertificationQuestion v p := by
  rw [bounded_iff_avoids, CheckedRationalExpressionCertificationQuestion, ← ticket_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun J => (outcome ht J).1, fun J => (outcome ht J).2.1, t, ?_⟩
    rintro x ⟨I, rfl⟩
    obtain ⟨c, hc, _⟩ := (outcome ht I).2.2
    refine ⟨c.code, hc, fun J heq => ?_⟩
    obtain ⟨d, hd, hv⟩ := (outcome ht J).2.2
    rw [heq, hc] at hd
    exact ⟨d, (Option.some.inj hd).symm, hv⟩
  rintro ⟨sound, _, t, ht⟩
  refine ⟨t, ?_⟩
  rintro e ⟨J, rival, heq, dispute⟩ hu
  obtain ⟨z, hz, hs⟩ := ht e.input ⟨J, heq⟩
  obtain ⟨c, rfl, hv⟩ := hs J heq
  rw [← hu, hz] at dispute
  cases c with
  | positive y =>
    change v.Accepts (J.code p) y at hv
    exact dispute.elim (fun hn => hn (check_iff.mpr hv))
      (fun hr => hr.rejects (sound J y hv))
  | negative c =>
    obtain ⟨hne, valid⟩ := hv
    have hr : Red J p c.code := red_iff.mpr ⟨c, rfl, hne, valid⟩
    exact dispute.elim (fun hn => hn hr)
      (fun hyes => hr.rejects (sound J rival (check_iff.mp hyes)))

/-- Negative dual: for every length the challenger can force a mistake on *every*
round, using only a finite stream of that length. -/
theorem unbounded_iff : ¬ bounded v p ↔ ∀ n : ℕ, ∃ xs : List Trial,
    xs.length = n ∧ (∀ e ∈ xs, Legal v p e) ∧ mistakes xs = n := by
  constructor
  · intro hn n
    rw [bounded_iff_avoids] at hn
    induction n with
    | zero => exact ⟨[], rfl, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨xs, hlen, hlegal, hmist⟩ := ih
      have bad : ¬ Avoids v p (ticket n) := fun h => hn ⟨_, h⟩
      unfold Avoids at bad
      push Not at bad
      obtain ⟨e, he, hy⟩ := bad
      refine ⟨xs ++ [e], by simp [hlen], ?_, ?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact hlegal a h
        exact (List.mem_singleton.mp h).symm ▸ he
      change xs.foldl update 0 = n at hmist
      simp [mistakes, hmist, update, hy]
  rintro h ⟨b, hb⟩
  obtain ⟨xs, _, he, hm⟩ := h (b + 1)
  exact Nat.not_succ_le_self b (hm.symm.trans_le (hb xs he))

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Audit

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Needle
open LocalTest

/-! ### A three-state family with a narrow interval of strict violations

Each profile has probability 1/4. Half of its conditional state law records
whether the first bit is zero, half records whether the second bit is zero.
The score's nonlinear part changes branch at exp(-K), while K costs O(log K)
bits in the prescribed input grammar. -/

def alphabet : InformationAlphabet := ⟨3, by decide, 2, fun _ => 2, fun _ => by decide⟩
abbrev Bit := Fin 2
abbrev Point := Bit → Bit
abbrev Vec := Fin 3 → ℝ

def point (i j : Bit) : Point := fun b => if b = 0 then i else j

@[simp] theorem point_zero (i j : Bit) : point i j 0 = i := rfl
@[simp] theorem point_one (i j : Bit) : point i j 1 = j := rfl

def pairEquiv : (Bit × Bit) ≃ Point where
  toFun x := point x.1 x.2
  invFun x := (x 0, x 1)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

theorem sum_four {R : Type} [AddCommMonoid R] (f : Point → R) :
    ∑ a, f a = (f (point 0 0) + f (point 0 1)) + (f (point 1 0) + f (point 1 1)) := by
  rw [← Equiv.sum_comp pairEquiv, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rfl

def table (e : Fin 3) (a : Point) : ℚ :=
  (if e = (if a 0 = 0 then 0 else 2) then 1/8 else 0) +
  (if e = (if a 1 = 0 then 1 else 2) then 1/8 else 0)

def fair : Lottery ℚ (Fin 3 × Point) := by
  refine ⟨fun x => table x.1 x.2, fun x => by dsimp only [table]; split_ifs <;> norm_num, ?_⟩
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [sum_four]
  simp [table, point]; norm_num

/-- The branch selected by `true` targets substitutes, `false` complements. -/
def label (s : Bool) : InformationalProperty := if s then .strongSubstitutes else .strongComplements

def expr (s : Bool) (k : ℕ) : ScoreExpression (Fin 3) :=
  let f := ScoreExpression.add (.xlogx 0) (.multiply (.constant k) (.coordinate 0))
  let y := ScoreExpression.multiply (.constant 4) (.coordinate 1)
  if s then
    .maximum (.add f (.maximum (.add y (.constant (-1)))
      (.add (.constant 1) (.multiply (.constant (-1)) y)))) (.constant 0)
  else .maximum f (.add y (.constant (-2)))

noncomputable def entropy (k : ℕ) (x : ℝ) : ℝ := x * Real.log x + k * x

noncomputable def value (s : Bool) (k : ℕ) (x y : ℝ) : ℝ :=
  if s then max (entropy k x + max (4*y-1) (1-4*y)) 0
  else max (entropy k x) (4*y-2)

theorem evaluate (s : Bool) (k : ℕ) (p : Vec) :
    (expr s k).evaluate p = value s k (p 0) (p 1) := by
  cases s <;> simp [expr, ScoreExpression.evaluate, value, entropy, sub_eq_add_neg]

private theorem convex_max {a b c d e f t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : a ≤ t * b + (1-t) * c) (h' : d ≤ t * e + (1-t) * f) :
    max a d ≤ t * max b e + (1-t) * max c f :=
  max_le (h.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht'))))
    (h'.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr ht'))))

theorem convex (s : Bool) (k : ℕ) : IsConvexScoreExpression (expr s k) := by
  intro p q hp hq t ht ht'
  simp only [evaluate, value]
  have h : entropy k (t*p 0+(1-t)*q 0) ≤ t * entropy k (p 0) + (1-t) * entropy k (q 0) := by
    have g := Real.convexOn_mul_log.2 (show p 0 ∈ Set.Ici (0 : ℝ) from hp.1 _)
      (show q 0 ∈ Set.Ici (0 : ℝ) from hq.1 _) ht (sub_nonneg.mpr ht') (by ring)
    simp only [smul_eq_mul] at g
    unfold entropy
    linarith
  split
  · refine convex_max ht ht' ?_ (by linarith)
    have g : max (4*(t*p 1+(1-t)*q 1)-1) (1-4*(t*p 1+(1-t)*q 1)) ≤
        t*max (4*p 1-1) (1-4*p 1) + (1-t)*max (4*q 1-1) (1-4*q 1) :=
      convex_max ht ht' (by linarith) (by linarith)
    linarith
  exact convex_max ht ht' h (by linarith)

def input (s : Bool) (k : ℕ) : RationalInformationInput :=
  ⟨alphabet, fair, expr s k, convex s k⟩

noncomputable abbrev src (s : Bool) (k : ℕ) : FiniteBayesianInformation (Fin 3) Bit (fun _ => Bit) :=
  (input s k).source

theorem mass (s : Bool) (k : ℕ) (a : Point) : signalProfileProbability (src s k) a = 1/4 := by
  change (∑ e : Fin 3, (table e a : ℝ)) = _
  rw [Fin.sum_univ_three]
  unfold table
  by_cases h : a 0 = 0 <;> by_cases h' : a 1 = 0 <;> simp [h, h'] <;> norm_num

theorem mass_pos (s : Bool) (k : ℕ) (a : Point) : 0 < signalProfileProbability (src s k) a := by
  rw [mass]; norm_num

/-- The normal branch is used wherever x is zero or at least 2^(-k). -/
theorem safe {k : ℕ} {x : ℝ} (hx : x = 0 ∨ (2:ℝ)^k * x ≥ 1) : 0 ≤ entropy k x := by
  rcases hx with rfl | h
  · simp [entropy]
  have hp : 0 < x := pos_of_mul_pos_right (zero_lt_one.trans_le h) (by positivity)
  have hl := Real.log_nonneg h
  rw [Real.log_mul (by positivity) hp.ne', Real.log_pow] at hl
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hk : 0 ≤ Real.log x + k := by nlinarith [(show (0:ℝ) ≤ k by positivity)]
  unfold entropy
  nlinarith [mul_nonneg hp.le hk]

theorem half_safe {k : ℕ} (hk : 2 ≤ k) : 0 ≤ entropy k (1/2) := by
  apply safe
  right
  have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk
  linarith

theorem tiny (k : ℕ) : ∃ x : ℝ, 0 < x ∧ x < 1/2 ∧ entropy k x < 0 := by
  let x := Real.exp (-(k : ℝ) - 2)
  have hx : 0 < x := Real.exp_pos _
  have hl : Real.log x = -(k : ℝ) - 2 := Real.log_exp _
  refine ⟨x, hx, ?_, ?_⟩
  · by_contra! h
    have hh := Real.log_le_log (show (0:ℝ) < 1/2 by norm_num) h
    rw [one_div, Real.log_inv] at hh
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num),
      (show (0:ℝ) ≤ k by positivity)]
  unfold entropy
  rw [hl]
  linarith

theorem guard {x : ℝ} (k : ℕ) (hx : 0 ≤ x) : -1 ≤ entropy k x := by
  unfold entropy
  linarith [Real.self_sub_one_le_mul_log hx, mul_nonneg (show (0:ℝ) ≤ k by positivity) hx]

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Needle

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Needle
open LocalTest FiniteWitness

/-! ### Evaluating every cut of the two-bit source -/

variable {s : Bool} {k : ℕ} {A B : Finset Bit} {t : Point → ℝ}

noncomputable def mask (A : Finset Bit) (a : Point) : Point :=
  maskedSignalProfile (Signal := fun _ => Bit) A a

theorem same (i : Bit) (a b : Point) : mask {i} a = mask {i} b ↔ a i = b i := by
  rw [mask, mask, masked_eq_iff_sameOn]
  simp [SameOn, eq_comm]

noncomputable def first (i : Bit) : Point := mask {0} (point i 0)
noncomputable def second (i : Bit) : Point := mask {1} (point 0 i)

theorem mask₀ (a : Point) : mask {0} a = first (a 0) := (same _ _ _).2 rfl
theorem mask₁ (a : Point) : mask {1} a = second (a 1) := (same _ _ _).2 rfl

theorem distinct₀ : first 0 ≠ first 1 := fun h => (by decide : (0 : Bit) ≠ 1) ((same _ _ _).mp h)
theorem distinct₁ : second 0 ≠ second 1 := fun h => (by decide : (0 : Bit) ≠ 1) ((same _ _ _).mp h)

noncomputable def gain (s : Bool) (k : ℕ) (A B : Finset Bit) (t : Point → ℝ) : ℝ :=
  spread (rays (src s k)) (onSimplex (src s k)) A B t

noncomputable def gap (s : Bool) (k : ℕ) (A B : Finset Bit) (t : Point → ℝ) : ℝ :=
  offset (rays (src s k)) (onSimplex (src s k)) A B t

/-- Nested sets contribute zero: in one direction a report identifies its A-label. -/
theorem nested_left (h : Fits False (rays (src s k)) A B t) (hs : A ⊆ B) :
    gap s k A B t = 0 := by
  obtain ⟨c, hc⟩ := h.2.1
  rw [Finset.inter_eq_left.mpr hs] at hc
  unfold gap
  rw [← offset_vertex (rays (src s k)) (onSimplex (src s k)) A B (t c) c]
  apply offset_congr
  intro a ha
  by_cases he : mask A a = c
  · simp [← show maskedSignalProfile A a = c from he, unitRow]
  have hz := le_antisymm (le_of_not_gt fun hp => he (hc a ha hp)) (h.1 _).1
  simp only [hz, unitRow, if_neg (show maskedSignalProfile A a ≠ c from he), mul_zero]

private theorem gain_fixed (c : Point)
    (h : ∀ a : Point, t (mask A a) ≠ 0 → mask B a = c) : gain s k A B t = 0 := by
  have he (y : Point) : cut (rays (src s k)) A B t y =
      fun e => (if c = y then 1 else 0) * bundle (rays (src s k)) A t e := by
    funext e
    simp only [cut, bundle, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hz : t (mask A a) = 0
    · simp [show t (maskedSignalProfile A a) = 0 from hz]
    rw [show maskedSignalProfile B a = c from h a hz]
    split <;> simp
  unfold gain spread
  simp only [he, height_scale]
  simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq, sub_self]

/-- In the other direction each report already fixes the B-label. -/
theorem nested_right (h : Fits False (rays (src s k)) A B t) (hs : B ⊆ A) :
    gap s k A B t = 0 := by
  obtain ⟨c, hc⟩ := h.2.1
  rw [Finset.inter_eq_right.mpr hs] at hc
  have ht : gain s k A B t = 0 := gain_fixed c fun a ha =>
    hc a (mass_pos _ _ _) (lt_of_le_of_ne (h.1 _).1 (Ne.symm ha))
  have hu (x : Point) : gain s k A B (unitRow x) = 0 := by
    apply gain_fixed (mask B x)
    intro a ha
    have he : mask A a = x := by by_contra hn; simp [unitRow, hn] at ha
    rw [← he]
    exact (maskedSignalProfile_subset_comp B A hs a).symm
  change gain s k A B t - ∑ x, t x * gain s k A B (unitRow x) = 0
  simp only [ht, hu, mul_zero, Finset.sum_const_zero, sub_self]

/-- Height of an arbitrary nonnegative weighting of the four equiprobable cells. -/
noncomputable def pay (s : Bool) (k : ℕ) (w : Point → ℝ) : ℝ :=
  height (onSimplex (src s k)) (fun e => ∑ a, rays (src s k) a e * w a)

noncomputable def four (s : Bool) (k : ℕ) (a b c d : ℝ) : ℝ :=
  let m := (a+b+c+d)/4
  m * value s k ((a+b)/8 / m) ((a+c)/8 / m)

theorem pay_eq (s : Bool) (k : ℕ) {w : Point → ℝ} (h : ∀ a, 0 ≤ w a) :
    pay s k w = four s k (w (point 0 0)) (w (point 0 1)) (w (point 1 0)) (w (point 1 1)) := by
  let v := fun e => ∑ a, rays (src s k) a e * w a
  have hn (e) : 0 ≤ v e := Finset.sum_nonneg fun a _ =>
    mul_nonneg ((src s k).jointPrior.property.1 (e,a)) (h a)
  have hm : ∑ e, v e = (w (point 0 0)+w (point 0 1)+w (point 1 0)+w (point 1 1))/4 := by
    unfold v
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    change (∑ a, signalProfileProbability (src s k) a * w a) = _
    rw [sum_four]
    simp only [mass]
    ring
  have h0 : v 0 = (w (point 0 0)+w (point 0 1))/8 := by
    change (∑ a : Point, (table 0 a : ℝ) * w a) = _
    rw [sum_four]
    simp [table, point]; norm_num
    ring
  have h1 : v 1 = (w (point 0 0)+w (point 1 0))/8 := by
    change (∑ a : Point, (table 1 a : ℝ) * w a) = _
    rw [sum_four]
    simp [table, point]; norm_num
    ring
  change height (fun p => (expr s k).evaluate p.val) v = _
  rw [height_eval _ v hn, evaluate, hm, h0, h1]; rfl

private theorem two_cuts (s : Bool) (k : ℕ) {g : Point → Point} {a b : Point}
    (hab : a ≠ b) (hg : ∀ x, g x = a ∨ g x = b) (w : Point → ℝ) :
    (∑ y, pay s k (fun x => if g x = y then w x else 0)) =
      pay s k (fun x => if g x = a then w x else 0) +
      pay s k (fun x => if g x = b then w x else 0) := by
  let f (y : Point) := pay s k (fun x => if g x = y then w x else 0)
  have he (y : Point) : f y = (if a = y then f a else 0) + (if b = y then f b else 0) := by
    by_cases ha : a = y
    · subst y; simp [hab.symm]
    by_cases hb : b = y
    · subst y; simp [hab]
    have hn (x : Point) : g x ≠ y := by rcases hg x with h|h <;> simp [h, ha, hb]
    simp [f, hn, ha, hb, pay, height]
  change ∑ y, f y = f a + f b
  rw [show f = (fun y => (if a = y then f a else 0) + (if b = y then f b else 0)) from funext he]
  simp [Finset.sum_add_distrib, hab, hab.symm]

private theorem gain_cuts {u v : Point} (hu : u ≠ v)
    (hb : ∀ x, mask B x = u ∨ mask B x = v) (ht : ∀ x, 0 ≤ t x) :
    gain s k A B t =
      let w := fun a => t (mask A a)
      let a := fun p => if mask B p = u then w p else 0
      let b := fun p => if mask B p = v then w p else 0
      four s k (a (point 0 0)) (a (point 0 1)) (a (point 1 0)) (a (point 1 1)) +
      four s k (b (point 0 0)) (b (point 0 1)) (b (point 1 0)) (b (point 1 1)) -
      four s k (w (point 0 0)) (w (point 0 1)) (w (point 1 0)) (w (point 1 1)) := by
  let w := fun a => t (mask A a)
  have hw (z x) : 0 ≤ if mask B x = z then w x else 0 := by split; exact ht _; exact le_rfl
  change (∑ y, pay s k (fun x => if mask B x = y then w x else 0)) - pay s k w = _
  rw [two_cuts _ _ hu hb, pay_eq s k (hw u), pay_eq s k (hw v),
    pay_eq s k (w := w) (fun _ => ht _)]

theorem forward_table (s : Bool) (k : ℕ) (ht : ∀ x, 0 ≤ t x) :
    gain s k {0} {1} t =
      let a := t (first 0)
      let b := t (first 1)
      four s k a 0 b 0 + four s k 0 a 0 b - four s k a a b b := by
  have hb (x : Point) : mask {1} x = second 0 ∨ mask {1} x = second 1 := by
    rw [mask₁]; generalize x 1 = i; fin_cases i <;> simp
  rw [gain_cuts distinct₁ hb ht]
  simp [mask₀, mask₁, distinct₁, distinct₁.symm]

theorem reverse_table (s : Bool) (k : ℕ) (ht : ∀ x, 0 ≤ t x) :
    gain s k {1} {0} t =
      let a := t (second 0)
      let b := t (second 1)
      four s k a b 0 0 + four s k 0 0 a b - four s k a b a b := by
  have hb (x : Point) : mask {0} x = first 0 ∨ mask {0} x = first 1 := by
    rw [mask₀]; generalize x 0 = i; fin_cases i <;> simp
  rw [gain_cuts distinct₀ hb ht]
  simp [mask₀, mask₁, distinct₀, distinct₀.symm]

noncomputable def ratio (a b : ℝ) := a / (2*(a+b))

theorem bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ ratio a b ∧ ratio a b ≤ 1/2 := by
  unfold ratio
  refine ⟨by positivity, ?_⟩
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · rw [← h]; norm_num
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem forward (s : Bool) (k : ℕ) (ht : ∀ x, 0 ≤ t x) :
    gain s k {0} {1} t =
      let a := t (first 0)
      let b := t (first 1)
      let x := ratio a b
      (a+b)/4 * (value s k x (1/2) + value s k x 0 - 2 * value s k x (1/4)) := by
  rw [forward_table s k ht]
  generalize t (first 0) = a, t (first 1) = b
  dsimp only [four, ratio]
  by_cases h : a+b = 0
  · have h' : a+a+b+b = 0 := by linarith
    simp [h, h']
  have ha : a+a+b+b = 2*(a+b) := by ring
  simp only [ha, add_zero, zero_add, zero_div]
  rw [show a / 8 / ((a+b)/4) = a/(2*(a+b)) by field_simp; ring,
    show (a+b)/8 / ((a+b)/4) = 1/2 by field_simp; ring,
    show (a+a)/8 / (2*(a+b)/4) = a/(2*(a+b)) by field_simp; ring,
    show (a+b)/8 / (2*(a+b)/4) = 1/4 by field_simp; ring]
  ring

theorem backward (s : Bool) (k : ℕ) (ht : ∀ x, 0 ≤ t x) :
    gain s k {1} {0} t =
      let a := t (second 0)
      let b := t (second 1)
      let y := ratio a b
      (a+b)/4 * (value s k (1/2) y + value s k 0 y - 2 * value s k (1/4) y) := by
  rw [reverse_table s k ht]
  generalize t (second 0) = a, t (second 1) = b
  dsimp only [four, ratio]
  by_cases h : a+b = 0
  · simp [h]
  have ha : a+b+a+b = 2*(a+b) := by ring
  simp only [ha, add_zero, zero_add, zero_div]
  rw [show a / 8 / ((a+b)/4) = a/(2*(a+b)) by field_simp; ring,
    show (a+b)/8 / ((a+b)/4) = 1/2 by field_simp; ring,
    show (a+a)/8 / (2*(a+b)/4) = a/(2*(a+b)) by field_simp; ring,
    show (a+b)/8 / (2*(a+b)/4) = 1/4 by field_simp; ring]
  ring

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Needle

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Needle
open LocalTest FiniteWitness

/-! ### A short rational column always has zero displacement -/

variable {s : Bool} {k : ℕ} {A B : Finset Bit} {t : Point → ℝ}

noncomputable def penalty (s : Bool) (k : ℕ) (x : ℝ) : ℝ :=
  (if s then -2 else 1) * (max (entropy k x) 0 - entropy k x)

private theorem forward_dif (s : Bool) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    value s k x (1/2) + value s k x 0 - 2 * value s k x (1/4) =
      (if s then 2 else 0) + penalty s k x := by
  have g := guard k hx
  cases s <;> norm_num [value, penalty]
  · rw [max_eq_left (show -2 ≤ entropy k x by linarith), max_eq_left g]; ring
  rw [max_eq_left (show 0 ≤ entropy k x + 1 by linarith)]; ring

private theorem flat {x y : ℝ} (s : Bool) (h : 0 ≤ entropy k x) (hy : y ≤ 1/2) :
    value s k x y = entropy k x + (if s then max (4*y-1) (1-4*y) else 0) := by
  cases s <;> simp only [value, Bool.false_eq_true, ↓reduceIte, add_zero]
  · exact max_eq_left (by linarith)
  apply max_eq_left
  linarith [le_max_left (4*y-1) (1-4*y), le_max_right (4*y-1) (1-4*y)]

theorem penalty_zero (s : Bool) {x : ℝ} (hx : 0 ≤ entropy k x) : penalty s k x = 0 := by
  simp [penalty, max_eq_left hx]

private theorem reverse_dif (s : Bool) (hk : 2 ≤ k) {y : ℝ} (hy : y ≤ 1/2) :
    value s k (1/2) y + value s k 0 y - 2 * value s k (1/4) y =
      entropy k (1/2) + entropy k 0 - 2 * entropy k (1/4) := by
  have hq : 0 ≤ entropy k (1/4) := by
    apply safe
    right
    linarith [pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk]
  rw [flat s (half_safe hk) hy, flat s (safe (Or.inl rfl)) hy, flat s hq hy]
  ring

private theorem subtract_line {f : Point → Point} {v : ℝ} (P : Point → ℝ)
    (h : ∀ x, gain s k A B (unitRow x) = (unitRow x (f (point 0 0)) +
      unitRow x (f (point 1 1))) / 4 * v) :
    gap s k A B P = gain s k A B P -
      (P (f (point 0 0)) + P (f (point 1 1))) / 4 * v := by
  change gain s k A B P - ∑ x, P x * gain s k A B (unitRow x) = _
  simp only [h, ← mul_assoc, ← mul_div_assoc, mul_add, ← Finset.sum_mul,
    ← Finset.sum_div, Finset.sum_add_distrib]
  simp [unitRow, mul_ite]

theorem backward_zero (s : Bool) (hk : 2 ≤ k) (ht : ∀ x, 0 ≤ t x) : gap s k {1} {0} t = 0 := by
  let c := entropy k (1/2) + entropy k 0 - 2 * entropy k (1/4)
  have he (u : Point → ℝ) (h : ∀ x, 0 ≤ u x) :
      gain s k {1} {0} u = (u (second 0)+u (second 1))/4*c := by
    rw [backward s k h]
    dsimp only
    rw [reverse_dif s hk (bounds (h _) (h _)).2]
  rw [subtract_line (f := fun a => second (a 1)) (v := c) t (fun x => he _ (unit_nonneg x)),
    he t ht]; exact sub_self _

theorem forward_gap (s : Bool) (hk : 2 ≤ k) (ht : ∀ x, 0 ≤ t x) :
    gap s k {0} {1} t = (t (first 0)+t (first 1))/4 *
      penalty s k (ratio (t (first 0)) (t (first 1))) := by
  have he (x : Point) : gain s k {0} {1} (unitRow x) =
      (unitRow x (first 0)+unitRow x (first 1))/4 * (if s then 2 else 0) := by
    rw [forward s k (unit_nonneg x)]
    dsimp only
    have h : 0 ≤ entropy k (ratio (unitRow x (first 0)) (unitRow x (first 1))) := by
      by_cases hx : first 0 = x
      · subst x; simpa [ratio, unitRow, distinct₀.symm] using half_safe hk
      apply safe; left; simp [unitRow, ratio, hx]
    rw [forward_dif s k (bounds (unit_nonneg x _) (unit_nonneg x _)).1, penalty_zero s h, add_zero]
  rw [subtract_line (f := fun a => first (a 0)) t he, forward s k ht]
  dsimp only [point_zero, point_one]
  rw [forward_dif s k (bounds (ht _) (ht _)).1]
  ring

/-- A forbidden score branch is attained by pooling an arbitrarily small positive
fraction of first-bit zeros. -/
theorem fails (s : Bool) (hk : 2 ≤ k) : ¬HasInformationalProperty (src s k) (label s) := by
  obtain ⟨x, hx, hx', hneg⟩ := tiny k
  let t := fun a : Point => if a 0 = 0 then 2*x else 1-2*x
  have h : Fits False (rays (src s k)) {0} {1} t := by
    refine ⟨fun a => ?_, ⟨mask ∅ (point 0 0), fun a _ _ => ?_⟩, False.elim⟩
    · unfold t; split <;> constructor <;> linarith
    have hz : ({0} : Finset Bit) ∩ {1} = ∅ := by decide
    rw [hz]; apply (masked_eq_iff_sameOn _ _ _).mpr; simp [SameOn]
  have hg := forward_gap s hk (t := t) (fun i => (h.1 i).1)
  have h0 : t (first 0) = 2*x := by simp [t, first, mask, maskedSignalProfile]
  have h1 : t (first 1) = 1-2*x := by simp [t, first, mask, maskedSignalProfile]
  rw [h0, h1, show 2*x+(1-2*x) = 1 by ring,
    show ratio (2*x) (1-2*x) = x by unfold ratio; rw [show 2*x+(1-2*x) = 1 by ring]; ring,
    penalty, max_eq_right hneg.le] at hg
  rw [← cloud_iff]
  cases s <;> simp only [label, Bool.false_eq_true, ↓reduceIte, cloudTest, planes_iff] at hg ⊢ <;>
    intro hh <;> specialize hh {0} {1} t h <;> unfold gap at hg <;> linarith

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Needle

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Needle
open LocalTest WordRAM WordRAM.FiniteData

/-! ### Lower bound for the exact output codec -/

variable {s : Bool} {k : ℕ} {t : Point → ℝ} {A B : Finset Bit}

theorem incomparable (h : ¬A ⊆ B) (g : ¬B ⊆ A) :
    (A = {0} ∧ B = {1}) ∨ (A = {1} ∧ B = {0}) := by
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp h
  obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp g
  fin_cases i <;> fin_cases j <;> simp_all
  · left; constructor <;> ext x <;> fin_cases x <;> simp_all
  · right; constructor <;> ext x <;> fin_cases x <;> simp_all

/-- A column consisting of zeros and entries at least 4/2^k is neutral, for
all 16 ordered pairs of subsets. -/
theorem column_flat (hk : 2 ≤ k) (h : Fits False (rays (src s k)) A B t)
    (hs : ∀ a : Point, t (mask A a) = 0 ∨ 4 ≤ 2^k * t (mask A a)) : gap s k A B t = 0 := by
  by_cases l : A ⊆ B
  · exact nested_left h l
  by_cases r : B ⊆ A
  · exact nested_right h r
  rcases incomparable l r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [forward_gap s hk fun i => (h.1 i).1]
    suffices hh : 0 ≤ entropy k (ratio (t (first 0)) (t (first 1))) by rw [penalty_zero s hh, mul_zero]
    apply safe
    rcases (show t (first 0) = 0 ∨ 4 ≤ 2^k*t (first 0) from hs (point 0 0)) with hz | hp
    · left; simp [ratio, hz]
    right
    have ha := h.1 (first 0)
    have hb := h.1 (first 1)
    have hx : 0 < t (first 0) := pos_of_mul_pos_right (by linarith : 0 < 2^k*t (first 0)) (by positivity)
    unfold ratio
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (show 0 < 2*(t (first 0)+t (first 1)) by linarith)).mpr
    linarith
  exact backward_zero s hk fun i => (h.1 i).1

/-- Every positive rational in the table has at least the reciprocal of its
explicit denominator as mass. -/
theorem weight_size (q : ℚ) (hq : 0 ≤ q) (h : (ratCode q).length + 2 ≤ k) :
    (q : ℝ) = 0 ∨ 4 ≤ 2^k * (q : ℝ) := by
  rcases hq.eq_or_lt with hz|hp
  · left; simp [← hz]
  have hd : q.den < 2 ^ (ratCode q).length := by
    have hl : (q.den+1).log2 + 1 ≤ (ratCode q).length := by
      simp only [ratCode, List.length_append, natCode, List.length_ofFn, List.length_replicate]
      omega
    exact (Nat.lt_succ_self q.den).trans (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hl))
  have hb : 4 * q.den ≤ 2^k := by
    have hh := Nat.pow_le_pow_right (show 0 < 2 by decide) h
    rw [pow_add] at hh
    omega
  have hnum : (1:ℝ) ≤ q.num := by exact_mod_cast (show (1:ℤ) ≤ q.num from Rat.num_pos.mpr hp)
  have hd' : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have hb' : 4*(q.den:ℝ) ≤ 2^k := by exact_mod_cast hb
  right
  rw [Rat.cast_def, ← mul_div_assoc]
  exact (le_div_iff₀ hd').mpr (hb'.trans (le_mul_of_one_le_right (by positivity) hnum))

theorem member_profiles (a : Point) : a ∈ alphabet.profiles := by
  unfold InformationAlphabet.profiles finiteProfiles
  refine List.mem_flatMap.mpr ⟨a 0, List.mem_ofFn.mpr ⟨a 0, rfl⟩, List.mem_map.mpr ?_⟩
  refine ⟨fun _ => a 1, ?_, ?_⟩
  · rw [finiteProfiles]
    refine List.mem_flatMap.mpr ⟨a 1, List.mem_ofFn.mpr ⟨a 1, rfl⟩, List.mem_map.mpr ?_⟩
    exact ⟨fun i => Fin.elim0 i, by rw [finiteProfiles]; simp, by funext i; fin_cases i; rfl⟩
  · funext i; fin_cases i <;> rfl

private theorem part_length {X Y : Type} (f : X → List Y) {x : X} {l : List X} (hx : x ∈ l) :
    (f x).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hx with rfl|hx
    · omega
    exact (ih hx).trans (Nat.le_add_left _ _)

/-- The serializer includes each cell, even in a sparse table. -/
theorem cell_length (A B : Finset alphabet.Index) (g : RationalGarbling alphabet)
    (a : Point) (z : Fin g.reports) :
    (ratCode ((g.kernel a).val z)).length + 2 ≤
      (CertificationOutput.disclosureViolation A B g).code.length := by
  have h : Atom.rational ((g.kernel a).val z) ∈ (CertificationOutput.disclosureViolation A B g).atoms := by
    rw [CertificationOutput.atoms]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨a, member_profiles a, List.mem_append_right _ ?_⟩
    exact List.mem_ofFn.mpr ⟨z, rfl⟩
  have hh := part_length Atom.code h
  rw [Atom.code, List.length_append] at hh
  rw [CertificationOutput.code, tableCode, List.length_append]
  simp only [List.length_cons, List.length_nil] at hh
  omega

/-- A short table cannot have either strict sign. This covers every report count
and every intermediate garbling allowed by the specification. -/
theorem short_neutral (s : Bool) (hk : 2 ≤ k) (A B : Finset alphabet.Index)
    (g : RationalGarbling alphabet)
    (lo : IsBlackwellBelowOn (src s k) (wholeSignalDisclosure (A ∩ B)) g.disclosure)
    (hi : IsBlackwellBelowOn (src s k) g.disclosure (wholeSignalDisclosure A))
    (hlen : (CertificationOutput.disclosureViolation A B g).code.length ≤ k) :
    disclosureWithWholeValue (src s k) B g.disclosure - disclosureValue (src s k) g.disclosure =
      weakSignalValue (src s k) (A ∪ B) - weakSignalValue (src s k) A := by
  obtain ⟨K, rows⟩ := (rows_iff (src s k) A _).mp hi
  apply sub_eq_zero.mp
  refine (sum_offset _ B rows).symm.trans ?_
  refine Finset.sum_eq_zero fun z _ => column_flat hk (fits_of_rows _ rows lo False.elim z) ?_
  intro a
  have he : (K (mask A a)).val z = ((g.kernel a).val z : ℝ) := (rows a (mass_pos _ _ _) z).symm
  rw [he]
  exact weight_size _ ((g.kernel a).property.1 z) ((cell_length A B g a z).trans hlen)

theorem long_negative (s : Bool) (hk : 2 ≤ k) (c : CertificationOutput alphabet)
    (hc : c ≠ .accept) (hv : c.Valid (input s k) (label s)) : k < c.code.length := by
  cases c with
  | accept => contradiction
  | weakViolation S T U => cases s <;> simp [CertificationOutput.Valid, label] at hv
  | disclosureViolation A B g =>
    obtain ⟨_, _, hlo, hhi, hbad⟩ := hv
    by_contra! h
    have he := short_neutral s hk A B g hlo hhi h
    change ViolatesMarginal (label s)
      (disclosureWithWholeValue (src s k) B g.disclosure - disclosureValue (src s k) g.disclosure)
      (weakSignalValue (src s k) (A ∪ B) - weakSignalValue (src s k) A) at hbad
    rw [he] at hbad
    cases s <;> simp [label, ViolatesMarginal] at hbad

/-- Any valid checked answer costs more than k data words when the checker is sound. -/
theorem long_answer {v : PositiveInformationVerifier} (s : Bool) (hk : 2 ≤ k)
    (h : v.Sound (label s)) (y : Code)
    (hy : CheckedCertificationSolution v (label s) ((input s k).code (label s)) y) : k < y.length := by
  obtain ⟨c, rfl, hc⟩ := hy (input s k) rfl
  cases c with
  | positive cert => exact (fails s hk (h (input s k) cert hc)).elim
  | negative c =>
    obtain ⟨hne, hv⟩ := hc
    exact (long_negative s hk c hne hv).trans (Nat.lt_succ_self _)

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Needle

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Needle
open WordRAM WordRAM.FiniteData

/-! ### A lower bound in actual interpreter steps and bits -/

private theorem step_length {w : ℕ} {p : Program} {s : MachineState} {out : List ℕ}
    (h : (WordRAM.step w p s).status = .halted out) : out.length ≤ (WordRAM.step w p s).cost := by
  unfold WordRAM.step at h ⊢
  cases he : p.code[s.pc]? with
  | none => rw [he] at h; contradiction
  | some i =>
    rw [he] at h
    cases i <;> try contradiction
    case halt a b =>
      by_cases hh : s.registers a + s.registers b ≤ wordModulus w
      · simp only [hh, ite_true, StepStatus.halted.injEq] at h ⊢
        subst out
        change ((List.range (s.registers b)).map _).length ≤ s.registers b + 1
        simp
      simp only [hh, ite_false] at h; contradiction
    case div dst left right | mod dst left right =>
      conv at h => lhs; arg 1; whnf
      by_cases hh : s.registers right = 0 <;> simp only [hh, ite_true, ite_false] at h <;> contradiction

theorem output_length {w n : ℕ} {p : Program} {s : MachineState} {out : List ℕ}
    (h : (execute w p n s).termination = .halted out) : out.length ≤ (execute w p n s).cost := by
  induction n generalizing s with
  | zero => simp [execute] at h
  | succ n ih =>
    cases he : (WordRAM.step w p s).status with
    | running =>
      simp only [execute, he] at h ⊢
      exact (ih h).trans (Nat.le_add_left _ _)
    | halted z =>
      simp only [execute, he, Termination.halted.injEq] at h ⊢
      subst z
      exact step_length he
    | faulted => simp [execute, he] at h

theorem ticket_length {t : Audit.Ticket} {x y : Code} (h : t.output x = some y) :
    y.length ≤ t.time x := by
  obtain ⟨he, hc⟩ := Audit.readAt_iff.mp h
  simpa only [words, List.length_map] using (output_length he).trans hc

def instanceCode (s : Bool) (k : ℕ) := (input s k).code (label s)

private theorem framing (xs ys : List Atom) (q : ℚ) :
    (tableCode (xs ++ [.rational q] ++ ys)).length =
      (tableCode (xs ++ [.rational 0] ++ ys)).length + (ratCode q).length - (ratCode 0).length := by
  simp only [tableCode, List.length_append, List.length_cons, List.length_nil,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Atom.code]
  omega

private theorem split_expr (s : Bool) : ∃ xs ys : List Atom, ∀ k : ℕ,
    (expr s k).atoms = xs ++ [.rational k] ++ ys := by
  let f := ScoreExpression.multiply (.constant 4) (.coordinate (1 : Fin 3))
  let a := (ScoreExpression.coordinate (0 : Fin 3)).atoms
  let z := (ScoreExpression.xlogx (0 : Fin 3)).atoms
  let p : List Atom := [.integer 4, .integer 2] ++ z ++ [.integer 3, .integer 0]
  cases s with
  | false =>
    refine ⟨p, a ++ (f.add (.constant (-2))).atoms, fun k => ?_⟩
    simp [expr, ScoreExpression.atoms, p, a, z, f]
  | true =>
    let g := ScoreExpression.maximum (.add f (.constant (-1)))
      (.add (.constant 1) (.multiply (.constant (-1)) f))
    refine ⟨.integer 4 :: .integer 2 :: p.tail, a ++ g.atoms ++ [.integer 0, .rational 0], fun k => ?_⟩
    simp [expr, ScoreExpression.atoms, p, a, z, g, f]

private theorem split_code (s : Bool) : ∃ xs ys : List Atom, ∀ k : ℕ,
    (input s k).atoms (label s) = xs ++ [.rational k] ++ ys := by
  let I := input s 0
  let a := I.alphabet
  let prefixAtoms : List Atom := [.integer (Int.ofNat (propertyTag (label s))), .integer (Int.ofNat a.states),
    .integer (Int.ofNat a.signals)] ++
    List.ofFn (fun i : a.Index => .integer (Int.ofNat (a.signalCard i))) ++
    (List.ofFn (fun e : a.State => a.profiles.flatMap (fun v =>
      [.integer (Int.ofNat e.val)] ++ a.profileAtoms v ++ [.rational (I.prior.val (e, v))]))).flatten
  obtain ⟨xs, ys, h⟩ := split_expr s
  refine ⟨prefixAtoms ++ xs, ys, fun k => ?_⟩
  change prefixAtoms ++ (expr s k).atoms = _
  simp only [h, List.append_assoc]

/-- Doubling K adds at most a constant number of input bits. -/
theorem input_length (s : Bool) (n : ℕ) : (instanceCode s (2^n)).length ≤
    (instanceCode s 0).length + 2*n + 16 := by
  have h : (2^n+1 : ℕ).log2 < n+2 := by
    rw [Nat.log2_lt (show (2:ℕ)^n + 1 ≠ 0 from Nat.succ_ne_zero _), pow_add]
    have hp : 0 < (2:ℕ)^n := by positivity
    omega
  have hr : (ratCode (↑(2^n : ℕ) : ℚ)).length ≤ 2*n+16 := by
    simp only [ratCode, intCode, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, natCode,
      List.length_append, List.length_cons, List.length_nil, List.length_replicate, List.length_ofFn]
    have h2 : Nat.log2 (1+1) = 1 := by decide
    omega
  obtain ⟨xs, ys, he⟩ := split_code s
  unfold instanceCode RationalInformationInput.code
  rw [he, he, framing]
  simp only [Nat.cast_zero]
  omega

private theorem bits_bound (m : Model) (x : Code) :
    bitSize m x ≤ m.widthFactor * (x.length+2)^2 := by
  simp only [bitSize, Encoding.bitSize, Encoding.size, Encoding.width, encoding, words,
    List.length_map, wordWidth]
  have h := Nat.log2_le_self (x.length+1)
  calc
    _ ≤ (x.length+2) * (m.widthFactor*(x.length+2)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

theorem input_bits (s : Bool) (m : Model) : ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n →
    1 + bitSize m (instanceCode s (2^n)) ≤ c * n^2 := by
  let a := (instanceCode s 0).length+20
  refine ⟨1+m.widthFactor*a^2, fun n hn => ?_⟩
  have hl : (instanceCode s (2^n)).length + 2 ≤ a * n := by
    have he := input_length s n
    have h := Nat.mul_le_mul_left ((instanceCode s 0).length+18) hn
    unfold a
    simp only [Nat.add_mul, Nat.mul_one] at h ⊢
    omega
  refine (Nat.add_le_add_left (bits_bound _ _) 1).trans ?_
  rw [add_mul, one_mul, mul_assoc, ← mul_pow]
  exact Nat.add_le_add (Nat.one_le_pow _ _ hn) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))

theorem too_small (s : Bool) (t : Audit.Ticket) :
    ∃ k : ℕ, 2 ≤ k ∧ t.time (instanceCode s k) < k := by
  obtain ⟨c, hc⟩ := input_bits s t.model
  let a := t.multiplier * c ^ t.degree
  have hl := (tendsto_pow_const_div_const_pow_of_one_lt (2*t.degree)
    (show (1:ℝ) < 2 by norm_num)).const_mul (a:ℝ)
  rw [mul_zero] at hl
  obtain ⟨n, h, hn⟩ := ((hl.eventually_lt_const zero_lt_one).and (Filter.eventually_ge_atTop 1)).exists
  have hp : a * n^(2*t.degree) < 2^n := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at h
    exact_mod_cast h
  refine ⟨2^n, (show (2:ℕ) ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hn), ?_⟩
  unfold Audit.Ticket.time
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hc n hn) _)) ?_
  rw [mul_pow, ← pow_mul, ← mul_assoc]
  exact hp

/-- No choice of executable positive verifier can make the prescribed search
polynomial for strong substitutes or for strong complements. -/
theorem strong_impossible (v : PositiveInformationVerifier) (s : Bool) :
    ¬CheckedRationalExpressionCertificationQuestion v (label s) := by
  rw [CheckedRationalExpressionCertificationQuestion, ← Audit.ticket_iff]
  rintro ⟨hs, _, t, ht⟩
  obtain ⟨k, hk, small⟩ := too_small s t
  obtain ⟨y, hy, hc⟩ := ht (instanceCode s k) ⟨input s k, rfl⟩
  exact (long_answer s hk hs y hc).not_ge ((ticket_length hy).trans small.le)

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Needle

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link
open WordRAM WordRAM.FiniteData

/-! ### Composition on the bounded Word-RAM

We have to combine two independently chosen machines. They can have different
word widths; a direct concatenation could change the semantics of both. We use
one wider machine with two disjoint memory intervals and reduce register writes
modulo the corresponding guest modulus. We first expose a convenient view of one
instruction, and prove it computes exactly `WordRAM.step` on a successful fetch. -/

abbrev Bank := ℕ → ℕ

inductive Effect where
  | put (d v : ℕ)
  | get (d a : ℕ)
  | save (a v : ℕ)
  | go (k : ℕ)
  | emit (a b : ℕ)
  | fault

open Effect

def effect (w : ℕ) (r : Bank) : Instruction → Effect
  | .halt a b => emit a b
  | .constant d v => put d v
  | .move d a => put d (r a)
  | .load d a => get d a
  | .store a b => save a b
  | .add d a b => put d (r a + r b)
  | .sub d a b => put d (r a + wordModulus w - r b)
  | .mul d a b => put d (r a * r b)
  | .div d a b => if r b = 0 then fault else put d (r a / r b)
  | .mod d a b => if r b = 0 then fault else put d (r a % r b)
  | .equal d a b => put d (if r a = r b then 1 else 0)
  | .notEqual d a b => put d (if r a ≠ r b then 1 else 0)
  | .lessThan d a b => put d (if r a < r b then 1 else 0)
  | .lessEqual d a b => put d (if r a ≤ r b then 1 else 0)
  | .greaterThan d a b => put d (if r b < r a then 1 else 0)
  | .greaterEqual d a b => put d (if r b ≤ r a then 1 else 0)
  | .bitNot d a => put d (wordModulus w - 1 - r a)
  | .bitAnd d a b => put d (Nat.land (r a) (r b))
  | .bitOr d a b => put d (Nat.lor (r a) (r b))
  | .bitXor d a b => put d (Nat.xor (r a) (r b))
  | .shiftLeft d a b => put d (if w ≤ r b then 0 else Nat.shiftLeft (r a) (r b))
  | .shiftRight d a b => put d (if w ≤ r b then 0 else Nat.shiftRight (r a) (r b))
  | .jump k => go k
  | .branch a y n => go (if r a = 0 then n else y)

def setR (s : MachineState) (d v : ℕ) : MachineState :=
  ⟨s.pc+1, Function.update s.registers d v, s.memory⟩

def setM (s : MachineState) (a v : ℕ) : MachineState :=
  ⟨s.pc+1, s.registers, Function.update s.memory a v⟩

def jumpTo (s : MachineState) (k : ℕ) : MachineState := {s with pc := k}

def block (m : Bank) (a b : ℕ) : List ℕ := (List.range b).map fun i => m (a+i)

def applyEffect (w : ℕ) (s : MachineState) : Effect → StepOutcome
  | .put d v => ⟨setR s d (normalizeWord w v), .running, 1⟩
  | .get d a => ⟨setR s d (normalizeWord w (s.memory (s.registers a))), .running, 1⟩
  | .save a b => ⟨setM s (s.registers a) (s.registers b), .running, 1⟩
  | .go k => ⟨jumpTo s k, .running, 1⟩
  | .emit a b => if s.registers a + s.registers b ≤ wordModulus w then
      ⟨s, .halted (block s.memory (s.registers a) (s.registers b)), s.registers b + 1⟩
    else ⟨s, .faulted, 1⟩
  | .fault => ⟨s, .faulted, 1⟩

variable {w : ℕ} {p : Program} {s t u : MachineState} {i : Instruction} {n m : ℕ} {y : List ℕ}

theorem fetched (hf : p.code[s.pc]? = some i) :
    step w p s = applyEffect w s (effect w s.registers i) := by
  unfold step
  rw [hf]
  cases i <;> try rfl
  case div d a b | mod d a b =>
    conv => lhs; whnf
    by_cases h : s.registers b = 0 <;> simp only [effect, h, ite_true, ite_false] <;> rfl

/-- A finite running prefix in the actual interpreter. -/
inductive Path (w : ℕ) (p : Program) : MachineState → MachineState → ℕ → Prop
  | nil (s : MachineState) : Path w p s s 0
  | cons {s t u : MachineState} {n : ℕ} (h : step w p s = ⟨t, .running, 1⟩) (rest : Path w p t u n) :
      Path w p s u (n+1)

theorem Path.trans (h : Path w p s t n) (g : Path w p t u m) : Path w p s u (m+n) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h (ih g)

def Finishes (w : ℕ) (p : Program) (s : MachineState) (y : List ℕ) (budget : ℕ) : Prop :=
  ∃ fuel, (execute w p fuel s).termination = .halted y ∧ (execute w p fuel s).cost ≤ budget

theorem Finishes.mono (h : Finishes w p s y n) (hn : n ≤ m) : Finishes w p s y m := by
  obtain ⟨f, ht, hc⟩ := h
  exact ⟨f, ht, hc.trans hn⟩

theorem Path.finish (h : Path w p s t n) (g : Finishes w p t y m) : Finishes w p s y (m+n) := by
  induction h with
  | nil => exact g
  | cons h _ ih =>
    obtain ⟨k, ht, hc⟩ := ih g
    exact ⟨k+1, by simpa only [execute, h] using ht, by simp only [execute, h]; omega⟩

/-- A fetch window places a list at a given program address. -/
def Window (p : Program) (k : ℕ) (xs : List Instruction) : Prop :=
  ∀ j i, xs[j]? = some i → p.code[k+j]? = some i

theorem Window.head {k : ℕ} {xs : List Instruction} (h : Window p k (i::xs)) :
    p.code[k]? = some i := h 0 i rfl

theorem Window.tail {k : ℕ} {xs : List Instruction} (h : Window p k (i::xs)) :
    Window p (k+1) xs := by
  intro j a ha
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact h (j+1) a ha

theorem Window.left {k : ℕ} {xs ys : List Instruction} (h : Window p k (xs ++ ys)) :
    Window p k xs := by
  intro j i he
  exact h _ _ ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).choose).trans he)

theorem Window.right {k : ℕ} {xs ys : List Instruction} (h : Window p k (xs ++ ys)) :
    Window p (k+xs.length) ys := by
  intro j i he
  rw [Nat.add_assoc]
  exact h _ _ (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact he)

theorem Window.all (xs : List Instruction) : Window ⟨xs.toArray⟩ 0 xs := by
  intro j i he
  simpa using he

theorem norm (h : n < wordModulus w) : normalizeWord w n = n := Nat.mod_eq_of_lt h

theorem fitsNorm (w n : ℕ) : normalizeWord w n < wordModulus w := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem stepPut {d v : ℕ} (hf : p.code[s.pc]? = some i) (h : effect w s.registers i = .put d v) :
    step w p s = ⟨setR s d (normalizeWord w v), .running, 1⟩ := by rw [fetched hf, h]; rfl

theorem stepSet {d v : ℕ} (hf : p.code[s.pc]? = some i) (h : effect w s.registers i = .put d v)
    (hb : v < wordModulus w) : step w p s = ⟨setR s d v, .running, 1⟩ := by
  rw [stepPut hf h, norm hb]

theorem stepGet {d a v : ℕ} (hf : p.code[s.pc]? = some (.load d a))
    (h : s.memory (s.registers a) = v) (hb : v < wordModulus w) :
    step w p s = ⟨setR s d v, .running, 1⟩ := by
  rw [fetched hf, effect, applyEffect, h, norm hb]

theorem stepSave {a b addr v : ℕ} (hf : p.code[s.pc]? = some (.store a b))
    (h : s.registers a = addr) (hv : s.registers b = v) :
    step w p s = ⟨setM s addr v, .running, 1⟩ := by
  rw [fetched hf, effect, applyEffect, h, hv]

theorem stepGo {k : ℕ} (hf : p.code[s.pc]? = some i) (h : effect w s.registers i = .go k) :
    step w p s = ⟨jumpTo s k, .running, 1⟩ := by rw [fetched hf, h]; rfl

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link
open WordRAM WordRAM.FiniteData

/-! ### Two independent register banks and memory intervals -/

def reg (second : Bool) (i : ℕ) := if second then 2*i+11 else 2*i+10
def baseReg (second : Bool) := if second then 3 else 7
def modReg (second : Bool) := if second then 4 else 3

theorem reg_hi (second : Bool) (i : ℕ) : 10 ≤ reg second i := by unfold reg; split <;> omega
theorem mod_lo (second : Bool) : modReg second < 8 := by cases second <;> decide
theorem base_lo (second : Bool) : baseReg second < 8 := by cases second <;> decide

theorem reg_inj (second : Bool) (i j : ℕ) : reg second i = reg second j ↔ i = j := by
  unfold reg; split <;> omega

structure Space where
  second : Bool
  w : ℕ
  W : ℕ
  base : ℕ
  wide : w < W
  room : base + wordModulus w ≤ wordModulus W

theorem Space.lt (c : Space) : wordModulus c.w < wordModulus c.W :=
  Nat.pow_lt_pow_right (by decide) c.wide

theorem Space.fit (c : Space) {v : ℕ} (h : v < wordModulus c.w) : c.base + v < wordModulus c.W :=
  lt_of_lt_of_le (Nat.add_lt_add_left h _) c.room

/-- State invariant untouched by running this guest. -/
structure Frame (c : Space) (K : MachineState → Prop) : Prop where
  pc : ∀ {r k}, K r → K (jumpTo r k)
  scratch : ∀ {r i v}, 8 ≤ i → i < 10 → K r → K (setR r i v)
  bank : ∀ {r i v}, K r → K (setR r (reg c.second i) v)
  write : ∀ {r j v}, j < wordModulus c.w → K r → K (setM r (c.base+j) v)

/-- Memory and register agreement, independent of the translated PC. -/
structure Sim (c : Space) (K : MachineState → Prop) (s r : MachineState) : Prop where
  base : r.registers (baseReg c.second) = c.base
  modulus : r.registers (modReg c.second) = wordModulus c.w
  registers : ∀ i, r.registers (reg c.second i) = s.registers i
  memory : ∀ j, j < wordModulus c.w → r.memory (c.base+j) = s.memory j
  bounded : ∀ i, s.registers i < wordModulus c.w
  cells : ∀ j, s.memory j < wordModulus c.w
  keep : K r

variable {c : Space} {K : MachineState → Prop} {s r : MachineState} {i j v : ℕ}

theorem Sim.scratch (h : Sim c K s r) (fr : Frame c K) (hi : 8 ≤ i) (hj : i < 10) (v : ℕ) :
    Sim c K s (setR r i v) where
  base := (Function.update_of_ne (show baseReg c.second ≠ i by have := base_lo c.second; omega) _ _).trans h.base
  modulus := (Function.update_of_ne (show modReg c.second ≠ i by have := mod_lo c.second; omega) _ _).trans h.modulus
  registers k := (Function.update_of_ne (show reg c.second k ≠ i by have := reg_hi c.second k; omega) _ _).trans (h.registers k)
  memory := h.memory
  bounded := h.bounded
  cells := h.cells
  keep := fr.scratch hi hj h.keep

theorem Sim.pc (h : Sim c K s r) (fr : Frame c K) (k l : ℕ) : Sim c K (jumpTo s k) (jumpTo r l) :=
  ⟨h.base, h.modulus, h.registers, h.memory, h.bounded, h.cells, fr.pc h.keep⟩

theorem Sim.bank (h : Sim c K s r) (fr : Frame c K) (i : ℕ) (hv : v < wordModulus c.w) :
    Sim c K (setR s i v) (setR r (reg c.second i) v) where
  base := (Function.update_of_ne (show baseReg c.second ≠ reg c.second i by
    have := reg_hi c.second i; have := base_lo c.second; omega) _ _).trans h.base
  modulus := (Function.update_of_ne (show modReg c.second ≠ reg c.second i by
    have := reg_hi c.second i; have := mod_lo c.second; omega) _ _).trans h.modulus
  registers k := by simp only [setR, Function.update_apply, reg_inj, h.registers]
  memory := h.memory
  bounded k := by simp only [setR, Function.update_apply]; split; exact hv; exact h.bounded _
  cells := h.cells
  keep := fr.bank h.keep

theorem Sim.store (h : Sim c K s r) (fr : Frame c K) (hj : j < wordModulus c.w)
    (hv : v < wordModulus c.w) : Sim c K (setM s j v) (setM r (c.base+j) v) where
  base := h.base
  modulus := h.modulus
  registers := h.registers
  memory k hk := by simp only [setM, Function.update_apply, Nat.add_right_inj, h.memory _ hk]
  bounded := h.bounded
  cells k := by simp only [setM, Function.update_apply]; split; exact hv; exact h.cells _
  keep := fr.write hj h.keep

theorem trivialFrame (c : Space) : Frame c (fun _ => True) :=
  ⟨fun h => h, fun _ _ h => h, fun h => h, fun _ h => h⟩

/-- The first machine cannot change the initial state of the second. -/
theorem otherFrame (a b : Space) (ha : a.second = false) (hb : b.second = true)
    (hm : a.base + wordModulus a.w ≤ b.base) (t : MachineState) :
    Frame a (Sim b (fun _ => True) t) where
  pc h := ⟨h.base, h.modulus, h.registers, h.memory, h.bounded, h.cells, trivial⟩
  scratch hi hj h := h.scratch (trivialFrame _) hi hj _
  bank := by
    intro r i v h
    refine ⟨?_, ?_, ?_, h.memory, h.bounded, h.cells, trivial⟩
    · have ne : baseReg b.second ≠ reg a.second i := by have := reg_hi a.second i; have := base_lo b.second; omega
      exact (Function.update_of_ne ne _ _).trans h.base
    · have ne : modReg b.second ≠ reg a.second i := by have := reg_hi a.second i; have := mod_lo b.second; omega
      exact (Function.update_of_ne ne _ _).trans h.modulus
    intro j
    have ne : reg b.second j ≠ reg a.second i := by simp only [reg, ha, hb, ↓reduceIte, Bool.false_eq_true]; omega
    exact (Function.update_of_ne ne _ _).trans (h.registers j)
  write := by
    intro r j v hj h
    refine ⟨h.base, h.modulus, h.registers, ?_, h.bounded, h.cells, trivial⟩
    intro l hl
    exact (Function.update_of_ne (show b.base+l ≠ a.base+j by omega) _ _).trans (h.memory l hl)

/-! ### Arithmetic in the wider word -/

theorem renorm (c : Space) (n : ℕ) : normalizeWord c.w (normalizeWord c.W n) = normalizeWord c.w n :=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ c.wide.le)

theorem mod_congr (c : Space) : wordModulus c.W ≡ wordModulus c.w [MOD wordModulus c.w] :=
  (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 c.wide.le)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm

theorem sub_congr (c : Space) (x : ℕ) {y : ℕ} (hy : y < wordModulus c.w) :
    normalizeWord c.w (x + wordModulus c.W - y) = normalizeWord c.w (x + wordModulus c.w - y) :=
  Nat.ModEq.sub_right (by have := c.lt; omega) (by omega) ((mod_congr c).add_left x)

theorem not_congr (c : Space) {x : ℕ} (hx : x < wordModulus c.w) :
    normalizeWord c.w (wordModulus c.W - 1 - x) = normalizeWord c.w (wordModulus c.w - 1 - x) := by
  rw [Nat.sub_sub, Nat.sub_sub]
  exact Nat.ModEq.sub_right (by have := c.lt; omega) (by omega) (mod_congr c)

theorem shl_congr (c : Space) (x y : ℕ) :
    normalizeWord c.w (if c.W ≤ y then 0 else Nat.shiftLeft x y) =
    normalizeWord c.w (if c.w ≤ y then 0 else Nat.shiftLeft x y) := by
  by_cases hh : c.W ≤ y
  · rw [if_pos hh, if_pos (c.wide.le.trans hh)]
  rw [if_neg hh]
  split
  · rename_i h
    change (x <<< y) % 2^c.w = 0 % 2^c.w
    rw [Nat.shiftLeft_eq, Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 h) x)
  rfl

theorem shr_congr (c : Space) {x : ℕ} (hx : x < wordModulus c.w) (y : ℕ) :
    (if c.W ≤ y then 0 else Nat.shiftRight x y) = (if c.w ≤ y then 0 else Nat.shiftRight x y) := by
  by_cases hh : c.W ≤ y
  · rw [if_pos hh, if_pos (c.wide.le.trans hh)]
  rw [if_neg hh]
  split
  · rename_i h
    rw [Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) h))
  rfl

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link
open WordRAM WordRAM.FiniteData

/-! ### Four instruction slots per guest instruction -/

structure Layout where
  second : Bool
  start : ℕ
  fallback : ℕ

def Layout.addr (l : Layout) (i : ℕ) := l.start + 4*i

theorem addr_next (l : Layout) (i : ℕ) : l.addr (i+1) = l.addr i + 4 := by unfold Layout.addr; omega

/-- Arithmetic instructions write first to register 8. The next instruction
masks the result to the guest width. Branch targets are relocated statically. -/
inductive Form where
  | alu (d : ℕ) (op : Instruction)
  | load (d a : ℕ)
  | store (a b : ℕ)
  | branch (op : Instruction)
  | halt (a b : ℕ)

def form (l : Layout) (i : Instruction) : Form :=
  let r := reg l.second
  match i with
  | .halt a b => .halt a b
  | .constant d v => .alu d (.constant 8 v)
  | .move d a => .alu d (.move 8 (r a))
  | .load d a => .load d a
  | .store a b => .store a b
  | .add d a b => .alu d (.add 8 (r a) (r b))
  | .sub d a b => .alu d (.sub 8 (r a) (r b))
  | .mul d a b => .alu d (.mul 8 (r a) (r b))
  | .div d a b => .alu d (.div 8 (r a) (r b))
  | .mod d a b => .alu d (.mod 8 (r a) (r b))
  | .equal d a b => .alu d (.equal 8 (r a) (r b))
  | .notEqual d a b => .alu d (.notEqual 8 (r a) (r b))
  | .lessThan d a b => .alu d (.lessThan 8 (r a) (r b))
  | .lessEqual d a b => .alu d (.lessEqual 8 (r a) (r b))
  | .greaterThan d a b => .alu d (.greaterThan 8 (r a) (r b))
  | .greaterEqual d a b => .alu d (.greaterEqual 8 (r a) (r b))
  | .bitNot d a => .alu d (.bitNot 8 (r a))
  | .bitAnd d a b => .alu d (.bitAnd 8 (r a) (r b))
  | .bitOr d a b => .alu d (.bitOr 8 (r a) (r b))
  | .bitXor d a b => .alu d (.bitXor 8 (r a) (r b))
  | .shiftLeft d a b => .alu d (.shiftLeft 8 (r a) (r b))
  | .shiftRight d a b => .alu d (.shiftRight 8 (r a) (r b))
  | .jump k => .branch (.jump (l.addr k))
  | .branch a y n => .branch (.branch (r a) (l.addr y) (l.addr n))

def chunk (l : Layout) (pc : ℕ) (f : Form) : List Instruction :=
  let r := reg l.second
  let addr := fun a => Instruction.add 8 (baseReg l.second) (r a)
  let next := Instruction.jump (pc+4)
  match f with
  | .alu d op => [op, .mod (r d) 8 (modReg l.second), next, .jump 0]
  | .load d a => [addr a, .load (r d) 8, next, .jump 0]
  | .store a b => [addr a, .store 8 (r b), next, .jump 0]
  | .branch op => [op, .jump 0, .jump 0, .jump 0]
  | .halt a b => [addr a, .load 9 8, .branch 9 (pc+3) (if l.second then pc+3 else l.fallback),
      .halt 8 (r b)]

theorem chunk_length (l : Layout) (pc : ℕ) (f : Form) : (chunk l pc f).length = 4 := by
  cases f <;> rfl

def assemble (l : Layout) : ℕ → List Instruction → List Instruction
  | _, [] => []
  | pc, i::xs => chunk l pc (form l i) ++ assemble l (pc+4) xs

theorem assemble_length (l : Layout) (pc : ℕ) (xs : List Instruction) :
    (assemble l pc xs).length = 4*xs.length := by
  induction xs generalizing pc with
  | nil => rfl
  | cons i xs ih => simp only [assemble, List.length_append, chunk_length, ih, List.length_cons]; omega

variable {l : Layout} {p : Program} {c : Space} {K : MachineState → Prop} {s r : MachineState}

theorem atIndex {xs : List Instruction} {j i pc}
    (h : Window p pc (assemble l pc xs)) (hi : xs[j]? = some i) :
    Window p (pc+4*j) (chunk l (pc+4*j) (form l i)) := by
  induction xs generalizing pc j with
  | nil => simp at hi
  | cons a xs ih =>
    rw [assemble] at h
    cases j with
    | zero => simp at hi; subst a; exact h.left
    | succ j =>
      have hr := h.right
      rw [chunk_length] at hr
      rw [show pc+4*(j+1)=pc+4+4*j by omega]
      exact ih hr hi

/-- An installed guest. -/
def Installed (l : Layout) (p q : Program) : Prop :=
  Window p l.start (assemble l l.start q.code.toList)

theorem Installed.fetch {q : Program} {j : ℕ} {i : Instruction}
    (h : Installed l p q) (hi : q.code[j]? = some i) :
    Window p (l.addr j) (chunk l (l.addr j) (form l i)) :=
  atIndex h (by simpa using hi)

/-- Correspondence at the level of a single decoded instruction. -/
inductive Rel (c : Space) (l : Layout) (r : MachineState) : Effect → Form → Prop
  | put {d v v' : ℕ} {op : Instruction} (h : effect c.W r.registers op = .put 8 v')
      (he : normalizeWord c.w v' = normalizeWord c.w v) : Rel c l r (.put d v) (.alu d op)
  | get (d a : ℕ) : Rel c l r (.get d a) (.load d a)
  | save (a b : ℕ) : Rel c l r (.save a b) (.store a b)
  | go {k : ℕ} {op : Instruction} (h : effect c.W r.registers op = .go (l.addr k)) :
      Rel c l r (.go k) (.branch op)
  | emit (a b : ℕ) : Rel c l r (.emit a b) (.halt a b)
  | fault (f : Form) : Rel c l r .fault f

theorem relate (h : Sim c K s r) (hl : l.second = c.second) (i : Instruction) :
    Rel c l r (effect c.w s.registers i) (form l i) := by
  cases i <;> simp only [form, effect, hl]
  case halt a b => exact .emit a b
  case load d a => exact .get d a
  case store a b => exact .save a b
  case jump => exact .go rfl
  case branch a y n => exact .go (by simp only [effect, h.registers]; split <;> rfl)
  case div d a b | mod d a b =>
    by_cases hz : s.registers b = 0
    · rw [if_pos hz]; exact .fault _
    rw [if_neg hz]
    exact .put (v' := _) (by simp only [effect, h.registers, hz, ↓reduceIte]) rfl
  all_goals
    refine .put rfl ?_
    simp only [h.registers]
  all_goals
    first | exact sub_congr c _ (h.bounded _) | exact not_congr c (h.bounded _)
          | exact shl_congr c _ _ | rw [shr_congr c (h.bounded _)]

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link
open WordRAM WordRAM.FiniteData

/-! ### Traces until a guest halts -/

variable {l : Layout} {p q : Program} {c : Space} {K : MachineState → Prop} {s r : MachineState}
    {f : Form} {e : Effect}

theorem addrStep {a : ℕ} (h : Sim c K s r)
    (hf : p.code[r.pc]? = some (.add 8 (baseReg c.second) (reg c.second a))) :
    step c.W p r = ⟨setR r 8 (c.base+s.registers a), .running, 1⟩ :=
  stepSet hf (by simp only [effect, h.base, h.registers]) (c.fit (h.bounded a))

theorem follows (h : Sim c K s r) (fr : Frame c K) (hl : l.second = c.second)
    (hpc : r.pc = l.addr s.pc) (hr : Rel c l r e f)
    (hw : Window p r.pc (chunk l r.pc f)) (hs : (applyEffect c.w s e).status = .running) :
    ∃ t n, Path c.W p r t n ∧ n ≤ 3 ∧ Sim c K (applyEffect c.w s e).state t ∧
      t.pc = l.addr (applyEffect c.w s e).state.pc := by
  cases hr with
  | fault => contradiction
  | emit a b => simp only [applyEffect] at hs; split at hs <;> contradiction
  | go hgo =>
    refine ⟨_, 1, .cons (stepGo hw.head hgo) (.nil _), by decide, h.pc fr _ _, rfl⟩
  | @put d v v' op hop he =>
    simp only [chunk, hl] at hw
    let r₁ := setR r 8 (normalizeWord c.W v')
    let r₂ := setR r₁ (reg c.second d) (normalizeWord c.w v)
    have h₁ : Sim c K s r₁ := h.scratch fr (by decide) (by decide) _
    have hmod : 0 < wordModulus c.w := Nat.two_pow_pos _
    have heff : effect c.W r₁.registers (.mod (reg c.second d) 8 (modReg c.second)) =
        .put (reg c.second d) (normalizeWord c.w v) := by
      rw [effect, h₁.modulus, if_neg hmod.ne']
      have hx : r₁.registers 8 = normalizeWord c.W v' := rfl
      rw [hx, ← he, ← renorm c v']; rfl
    have h₂ : Sim c K (setR s d (normalizeWord c.w v)) r₂ := h₁.bank fr d (fitsNorm _ _)
    refine ⟨jumpTo r₂ (r.pc+4), 3, .cons (stepPut hw.head hop)
      (.cons (stepSet hw.tail.head heff ((fitsNorm _ _).trans c.lt))
        (.cons (stepGo hw.tail.tail.head rfl) (.nil _))), le_rfl, ?_, ?_⟩
    · exact h₂.pc fr _ _
    change r.pc+4=l.addr (s.pc+1); rw [addr_next, hpc]
  | get d a =>
    simp only [chunk, hl] at hw
    let r₁ := setR r 8 (c.base+s.registers a)
    let r₂ := setR r₁ (reg c.second d) (s.memory (s.registers a))
    have h₁ : Sim c K s r₁ := h.scratch fr (by decide) (by decide) _
    have hm : r₁.memory (r₁.registers 8) = s.memory (s.registers a) := by
      rw [show r₁.registers 8 = c.base + s.registers a from rfl]
      exact h.memory _ (h.bounded _)
    have h₂ : Sim c K (setR s d (s.memory (s.registers a))) r₂ := h₁.bank fr d (h.cells _)
    refine ⟨jumpTo r₂ (r.pc+4), 3, .cons (addrStep h hw.head)
      (.cons (stepGet hw.tail.head hm ((h.cells _).trans c.lt))
        (.cons (stepGo hw.tail.tail.head rfl) (.nil _))), le_rfl, ?_, ?_⟩
    · rw [applyEffect, norm (h.cells _)]
      exact h₂.pc fr _ _
    change r.pc+4=l.addr (s.pc+1); rw [addr_next, hpc]
  | save a b =>
    simp only [chunk, hl] at hw
    let r₁ := setR r 8 (c.base+s.registers a)
    let r₂ := setM r₁ (c.base+s.registers a) (s.registers b)
    have h₁ : Sim c K s r₁ := h.scratch fr (by decide) (by decide) _
    have ha : r₁.registers 8 = c.base+s.registers a := rfl
    have h₂ : Sim c K (setM s (s.registers a) (s.registers b)) r₂ := h₁.store fr (h.bounded _) (h.bounded _)
    refine ⟨jumpTo r₂ (r.pc+4), 3, .cons (addrStep h hw.head)
      (.cons (stepSave hw.tail.head ha (h₁.registers b))
        (.cons (stepGo hw.tail.tail.head rfl) (.nil _))), le_rfl, ?_, ?_⟩
    · exact h₂.pc fr _ _
    change r.pc+4=l.addr (s.pc+1); rw [addr_next, hpc]

structure Stop (c : Space) (l : Layout) (p : Program) (K : MachineState → Prop)
    (r : MachineState) (y : List ℕ) where
  s : MachineState
  t : MachineState
  a : ℕ
  b : ℕ
  n : ℕ
  path : Path c.W p r t n
  sim : Sim c K s t
  code : Window p t.pc (chunk l t.pc (.halt a b))
  within : s.registers a + s.registers b ≤ wordModulus c.w
  out : block s.memory (s.registers a) (s.registers b) = y

theorem stopped {y : List ℕ} (h : Sim c K s r) (hr : Rel c l r e f)
    (hw : Window p r.pc (chunk l r.pc f)) (hs : (applyEffect c.w s e).status = .halted y) :
    ∃ z : Stop c l p K r y, z.n = 0 := by
  cases hr <;> try contradiction
  case emit a b =>
    rw [applyEffect] at hs
    split at hs
    · rename_i ha
      exact ⟨⟨s, r, a, b, 0, .nil _, h, hw, ha, StepStatus.halted.inj hs⟩, rfl⟩
    contradiction

theorem run_to_stop {y : List ℕ} {n : ℕ} (fr : Frame c K) (hl : l.second = c.second)
    (inst : Installed l p q) (h : Sim c K s r) (hpc : r.pc = l.addr s.pc)
    (hh : (execute c.w q n s).termination = .halted y) :
    ∃ z : Stop c l p K r y, z.n ≤ 3*n := by
  induction n generalizing s r with
  | zero => simp [execute] at hh
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, q.code[s.pc]? = some i := by
      cases he : q.code[s.pc]? with
      | none =>
        have hf : (step c.w q s).status = .faulted := by unfold step; rw [he]; rfl
        simp [execute, hf] at hh
      | some i => exact ⟨i, rfl⟩
    have hr := relate h hl i
    have hw := inst.fetch hi
    rw [← hpc] at hw
    rw [execute, fetched hi] at hh
    cases hs : (applyEffect c.w s (effect c.w s.registers i)).status with
    | faulted => simp only [hs] at hh; contradiction
    | halted out =>
      simp only [hs, Termination.halted.injEq] at hh
      subst out
      obtain ⟨z, hz⟩ := stopped h hr hw hs
      exact ⟨z, by rw [hz]; omega⟩
    | running =>
      simp only [hs] at hh
      obtain ⟨t, k, hp, hk, ht, htpc⟩ := follows h fr hl hpc hr hw hs
      obtain ⟨z, hz⟩ := ih ht htpc hh
      exact ⟨⟨z.s, z.t, z.a, z.b, z.n+k, hp.trans z.path, z.sim, z.code, z.within, z.out⟩,
        show z.n+k ≤ 3*(n+1) by omega⟩

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link
open WordRAM WordRAM.FiniteData

/-! ### Output dispatch without inspecting any semantic predicate -/

variable {l : Layout} {p : Program} {c : Space} {K : MachineState → Prop} {r : MachineState}
    {b : ℕ} {xs : List ℕ}

theorem Stop.length (z : Stop c l p K r xs) : z.s.registers z.b = xs.length := by
  simpa only [block, List.length_map, List.length_range] using congrArg List.length z.out

theorem Stop.first (z : Stop c l p K r (b::xs)) : z.s.memory (z.s.registers z.a) = b := by
  have h := z.out
  rw [block, z.length, List.length_cons, List.range_succ_eq_map, List.map_cons, Nat.add_zero] at h
  exact (List.cons.inj h).1

theorem Stop.dispatch (z : Stop c l p K r (b::xs)) (fr : Frame c K) (hl : l.second = c.second) :
    let pc := if b = 0 then (if l.second then z.t.pc+3 else l.fallback) else z.t.pc+3
    ∃ t, Path c.W p r t (3+z.n) ∧ t.pc = pc ∧ Sim c K z.s t ∧
      t.registers 8 = c.base + z.s.registers z.a := by
  have hw := z.code
  simp only [chunk, hl] at hw
  let r₁ := setR z.t 8 (c.base+z.s.registers z.a)
  let r₂ := setR r₁ 9 b
  let pc := if b = 0 then (if l.second then z.t.pc+3 else l.fallback) else z.t.pc+3
  have h₁ : Sim c K z.s r₁ := z.sim.scratch fr (by decide) (by decide) _
  have h₂ : Sim c K z.s r₂ := h₁.scratch fr (by decide) (by decide) _
  have hb : r₁.memory (r₁.registers 8) = b := (z.sim.memory _ (z.sim.bounded z.a)).trans z.first
  have hbf : b < wordModulus c.W := z.first ▸ (z.sim.cells (z.s.registers z.a)).trans c.lt
  have hgo : effect c.W r₂.registers (.branch 9 (z.t.pc+3) (if c.second then z.t.pc+3 else l.fallback)) =
      .go pc := by unfold pc; rw [hl]; rfl
  refine ⟨jumpTo r₂ pc, z.path.trans (.cons (addrStep z.sim hw.head)
    (.cons (stepGet hw.tail.head hb hbf) (.cons (stepGo hw.tail.tail.head hgo) (.nil _)))),
    rfl, ?_, rfl⟩
  exact ⟨h₂.base, h₂.modulus, h₂.registers, h₂.memory, h₂.bounded, h₂.cells, fr.pc h₂.keep⟩

theorem Stop.emit (z : Stop c l p K r (b::xs)) (fr : Frame c K) (hl : l.second = c.second)
    (send : b ≠ 0 ∨ l.second = true) :
    Finishes c.W p r (b::xs) ((b::xs).length+4+z.n) := by
  obtain ⟨t, hp, ht, hs, ha⟩ := z.dispatch fr hl
  have htpc : t.pc = z.t.pc + 3 := by
    rw [ht]
    split
    · rw [if_pos (send.resolve_left (by simp_all))]
    rfl
  have hw := z.code
  simp only [chunk, hl] at hw
  have hf : p.code[t.pc]? = some (.halt 8 (reg c.second z.b)) := htpc.symm ▸ hw.tail.tail.tail.head
  have hh : t.registers 8 + t.registers (reg c.second z.b) ≤ wordModulus c.W := by
    rw [ha, hs.registers, Nat.add_assoc]
    exact (Nat.add_le_add_left z.within _).trans c.room
  have hmem : block t.memory (t.registers 8) (t.registers (reg c.second z.b)) = b::xs := by
    rw [ha, hs.registers]
    apply Eq.trans _ z.out
    apply List.map_congr_left
    intro i hi
    rw [Nat.add_assoc]
    exact hs.memory _ (by have := z.within; have := List.mem_range.mp hi; omega)
  have he : Finishes c.W p t (b::xs) ((b::xs).length+1) := by
    rw [hs.registers, z.length] at hh hmem
    refine ⟨1, ?_, ?_⟩ <;>
      simp only [execute, fetched hf, effect, applyEffect, if_pos hh, hmem, hs.registers, z.length, le_refl]
  exact (hp.finish he).mono (by omega)

theorem Stop.forward (z : Stop c l p K r (0::xs)) (fr : Frame c K) (hl : l.second = c.second)
    (first : l.second = false) : ∃ t, Path c.W p r t (3+z.n) ∧ t.pc = l.fallback ∧ K t := by
  obtain ⟨t, hp, ht, hs, _⟩ := z.dispatch fr hl
  exact ⟨t, hp, by simpa only [first, Bool.false_eq_true, ↓reduceIte] using ht, hs.keep⟩

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link
open WordRAM WordRAM.FiniteData

/-! ### Computing the two moduli and installing the input twice -/

def boot (a b : ℕ) : List Instruction :=
  [.constant 1 1, .add 2 0 1, .constant 3 1, .constant 4 1, .constant 5 (2^a), .constant 6 (2^b),
   .mul 3 3 5, .mul 4 4 6, .shiftRight 2 2 1, .branch 2 6 10,
   .move 10 0, .move 11 0, .move 2 0, .branch 2 14 19,
   .sub 2 2 1, .load 8 2, .add 9 3 2, .store 9 8, .branch 2 14 19]

def span (a j : ℕ) := 2^(a*j)
def digits (n : ℕ) := (n+1).log2+1

structure Setup where
  a : ℕ
  b : ℕ
  n : ℕ
  W : ℕ
  cap : span a (digits n) + span b (digits n) ≤ wordModulus W
  fitsA : n+1 < span a (digits n)
  fitsB : n+1 < span b (digits n)

variable {p : Program} {d : Setup} {r : MachineState}

theorem Setup.lo (d : Setup) : span d.a (digits d.n) < wordModulus d.W := by
  have := d.fitsB; have := d.cap; omega

theorem Setup.hi (d : Setup) : span d.b (digits d.n) < wordModulus d.W := by
  have := d.fitsA; have := d.cap; omega

theorem Setup.fits (d : Setup) : d.n+1 < wordModulus d.W := d.fitsA.trans d.lo

theorem Setup.one (d : Setup) : 1 < wordModulus d.W := by have := d.fits; omega

theorem Setup.notTiny (d : Setup) : 1 < d.W := by
  have h := d.cap; have := d.fitsA; have := d.fitsB
  by_contra! hn
  have hh : wordModulus d.W ≤ 2^1 := Nat.pow_le_pow_right (by decide) hn
  omega

theorem span_mono {a j k : ℕ} (h : j ≤ k) : span a j ≤ span a k :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)

theorem span_step (a j : ℕ) : span a j * 2^a = span a (j+1) := by
  rw [span, span, ← pow_add, Nat.mul_add, Nat.mul_one]

theorem Setup.constA (d : Setup) : 2^d.a < wordModulus d.W := by
  simpa [span] using (span_mono (a := d.a) (j := 1) (k := digits d.n) (by unfold digits; omega)).trans_lt d.lo

theorem Setup.constB (d : Setup) : 2^d.b < wordModulus d.W := by
  simpa [span] using (span_mono (a := d.b) (j := 1) (k := digits d.n) (by unfold digits; omega)).trans_lt d.hi

def initBank (n : ℕ) : Bank := Function.update (fun _ => 0) 0 n

def loopBank (d : Setup) (x j : ℕ) : Bank :=
  fun k => match k with
  | 0 => d.n
  | 1 => 1
  | 2 => x
  | 3 => span d.a j
  | 4 => span d.b j
  | 5 => 2^d.a
  | 6 => 2^d.b
  | _ => 0

abbrev start (d : Setup) (m : Bank) : MachineState := ⟨0, initBank d.n, m⟩
abbrev midway (d : Setup) (m : Bank) (pc x j : ℕ) : MachineState := ⟨pc, loopBank d x j, m⟩

variable (hw : Window p 0 (boot d.a d.b)) (m : Bank)

include hw in
theorem setup_start : Path d.W p (start d m) (midway d m 6 (d.n+1) 0) 6 := by
  refine .cons (stepSet hw.head rfl d.one) (.cons (stepSet hw.tail.head rfl d.fits)
    (.cons (stepSet hw.tail.tail.head rfl d.one) (.cons (stepSet hw.tail.tail.tail.head rfl d.one)
      (.cons (stepSet hw.tail.tail.tail.tail.head rfl d.constA)
        (.cons (stepSet hw.tail.tail.tail.tail.tail.head rfl d.constB) ?_)))))
  suffices Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (initBank d.n) 1 1) 2 (d.n+1)) 3 1) 4 1) 5 (2^d.a)) 6 (2^d.b) =
      loopBank d (d.n+1) 0 by
    unfold midway; rw [← this]; exact .nil _
  funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | k+7 => simp [initBank, loopBank]

include hw in
theorem loop_step {x j : ℕ} (hx : x ≤ d.n+1) (hj : j+1 ≤ digits d.n) :
    Path d.W p (midway d m 6 x j) (midway d m (if x/2=0 then 10 else 6) (x/2) (j+1)) 4 := by
  have f := hw.tail.tail.tail.tail.tail.tail
  have ha : span d.a j * 2^d.a < wordModulus d.W := (span_step _ _).symm ▸ (span_mono hj).trans_lt d.lo
  have hb : span d.b j * 2^d.b < wordModulus d.W := (span_step _ _).symm ▸ (span_mono hj).trans_lt d.hi
  have hx' : x / 2 < wordModulus d.W := (Nat.div_le_self _ _).trans_lt (hx.trans_lt d.fits)
  have he : (if d.W ≤ 1 then 0 else Nat.shiftRight x 1) = x/2 := by
    rw [if_neg d.notTiny.not_ge, Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow, pow_one]
  refine .cons (stepSet f.head rfl ha) (.cons (stepSet f.tail.head rfl hb)
    (.cons (stepSet f.tail.tail.head (congrArg (Effect.put 2) he) hx')
      (.cons (stepGo f.tail.tail.tail.head rfl) ?_)))
  suffices Function.update (Function.update (Function.update (loopBank d x j) 3 (span d.a j * 2^d.a))
      4 (span d.b j * 2^d.b)) 2 (x/2) = loopBank d (x/2) (j+1) by
    change Path _ _ ⟨if x/2 = 0 then 10 else 6, _, m⟩ _ 0
    unfold midway; rw [← this]; exact .nil _
  funext k
  rw [span_step, span_step]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | k+7 => simp [loopBank]

include hw in
theorem loop_all {x j : ℕ} (hp : 0 < x) (hx : x ≤ d.n+1) (hj : j+(x.log2+1) = digits d.n) :
    Path d.W p (midway d m 6 x j) (midway d m 10 0 (digits d.n)) (4*(x.log2+1)) := by
  have h := loop_step hw m hx (j := j) (by omega)
  by_cases hz : x/2 = 0
  · rw [if_pos hz, hz] at h
    have he : x.log2 = 0 := by rw [Nat.log2_def]; split <;> omega
    rw [he, show 4*(0+1)=4 from rfl, ← hj, he]; exact h
  rw [if_neg hz] at h
  have he : x.log2 = (x/2).log2+1 := by rw [Nat.log2_def x, if_pos (by omega)]
  have hh := loop_all (x := x/2) (j := j+1) (by omega) (by omega) (by omega)
  rw [show 4*(x.log2+1)=4*((x/2).log2+1)+4 by omega]
  exact h.trans hh
termination_by x

def loadedBank (d : Setup) (x u v : ℕ) : Bank := fun k => match k with
  | 2 => x
  | 8 => u
  | 9 => v
  | 10 | 11 => d.n
  | k => loopBank d 0 (digits d.n) k

abbrev loadState (d : Setup) (m : Bank) (pc x u v : ℕ) : MachineState :=
  ⟨pc, loadedBank d x u v, m⟩

include hw in
theorem prepare : Path d.W p (start d m) (loadState d m (if d.n=0 then 19 else 14) d.n 0 0)
    (4+(4*digits d.n+6)) := by
  have f := hw.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail
  refine ((setup_start hw m).trans (loop_all hw m (x := d.n+1) (j := 0) (by omega) le_rfl
    (by simp [digits]))).trans ?_
  have hn : d.n < wordModulus d.W := (Nat.lt_succ_self _).trans d.fits
  refine .cons (stepSet f.head rfl hn) (.cons (stepSet f.tail.head rfl hn)
    (.cons (stepSet f.tail.tail.head rfl hn) (.cons (stepGo f.tail.tail.tail.head rfl) ?_)))
  suffices Function.update (Function.update (Function.update (loopBank d 0 (digits d.n)) 10 d.n) 11 d.n)
      2 d.n = loadedBank d d.n 0 0 by
    change Path _ _ ⟨if d.n = 0 then 19 else 14, _, m⟩ _ 0
    unfold loadState; rw [← this]; exact .nil _
  funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
  | k+12 => simp [loopBank, loadedBank]

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link
open WordRAM WordRAM.FiniteData

/-! ### Bounded cost of the copy loop and the initial simulation invariant -/

abbrev Setup.M (d : Setup) := span d.a (digits d.n)
abbrev Setup.N (d : Setup) := span d.b (digits d.n)

def duplicate (d : Setup) (m : Bank) (x : ℕ) : Bank :=
  fun i => if d.M+x ≤ i ∧ i < d.M+d.n then m (i-d.M) else m i

variable {p : Program} {d : Setup} {m : Bank} {x : ℕ}

theorem dup_below (hx : x < d.n) (j : ℕ) : duplicate d m j x = m x := by
  have h : d.n+1 < d.M := d.fitsA
  unfold duplicate; rw [if_neg (by omega)]

theorem dup_step (hx : x < d.n) : Function.update (duplicate d m (x+1)) (d.M+x) (m x) =
    duplicate d m x := by
  funext i
  simp only [Function.update_apply, duplicate]
  split
  · subst i; simp [hx]
  split_ifs <;> first | rfl | omega

theorem dup_init (d : Setup) (m : Bank) : duplicate d m d.n = m := by
  funext i; simp [duplicate]

theorem dup_base (d : Setup) (m : Bank) {i : ℕ} (hi : i < d.M) : duplicate d m 0 i = m i := by
  simp only [duplicate, if_neg (by omega : ¬(d.M+0 ≤ i ∧ i < d.M+d.n))]

theorem dup_second (d : Setup) (m : Bank) (hm : ∀ j, d.n ≤ j → m j = 0) (i : ℕ) :
    duplicate d m 0 (d.M+i) = m i := by
  simp only [duplicate, Nat.add_zero, Nat.le_add_right, true_and, Nat.add_lt_add_iff_left,
    Nat.add_sub_cancel_left]
  split
  · rfl
  have h := d.fitsA
  change d.n+1 < d.M at h
  rw [hm _ (by omega), hm i (by omega)]

variable (hw : Window p 0 (boot d.a d.b)) (hm : ∀ i, m i < wordModulus d.W)

include hw hm in
theorem copy_step (hx : x < d.n) (u v : ℕ) :
    Path d.W p (loadState d (duplicate d m (x+1)) 14 (x+1) u v)
    (loadState d (duplicate d m x) (if x = 0 then 19 else 14) x (m x) (d.M+x)) 5 := by
  have f := hw.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail
  have hsub : normalizeWord d.W (x+1+wordModulus d.W-1) = x := by
    have h := d.fits
    rw [show x+1+wordModulus d.W-1=x+wordModulus d.W by omega, normalizeWord, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have haddr : d.M+x < wordModulus d.W := by
    have h : d.M + d.N ≤ wordModulus d.W := d.cap
    have h' : d.n+1 < d.N := d.fitsB
    omega
  have hstep : step d.W p (loadState d (duplicate d m (x+1)) 14 (x+1) u v) =
      ⟨setR (loadState d (duplicate d m (x+1)) 14 (x+1) u v) 2 x, .running, 1⟩ := by
    rw [stepPut f.head (show effect d.W (loadedBank d (x+1) u v) (.sub 2 2 1) = .put 2
      (x+1+wordModulus d.W-1) from rfl), hsub]
  refine .cons hstep (.cons (stepGet f.tail.head (dup_below hx (x+1)) (hm x))
    (.cons (stepSet f.tail.tail.head rfl haddr)
      (.cons (stepSave f.tail.tail.tail.head (addr := d.M+x) (v := m x) rfl rfl)
        (.cons (stepGo f.tail.tail.tail.tail.head rfl) ?_))))
  have hb : Function.update (Function.update (Function.update (loadedBank d (x+1) u v) 2 x) 8 (m x))
      9 (d.M+x) = loadedBank d x (m x) (d.M+x) := by
    funext k
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
    | k+12 => simp [loadedBank, loopBank]
  change Path _ _ _ ⟨_, loadedBank d x (m x) (d.M+x), duplicate d m x⟩ 0
  rw [← hb, ← dup_step hx]; exact .nil _

include hw hm in
theorem copy_all (hx : x ≤ d.n) (u v : ℕ) : ∃ a b,
    Path d.W p (loadState d (duplicate d m x) (if x = 0 then 19 else 14) x u v)
    (loadState d (duplicate d m 0) 19 0 a b) (5*x) := by
  induction x generalizing u v with
  | zero => exact ⟨u, v, .nil _⟩
  | succ x ih =>
    obtain ⟨a, b, hh⟩ := ih (by omega) (m x) (d.M+x)
    rw [Nat.mul_succ]
    exact ⟨a, b, (copy_step hw hm hx u v).trans hh⟩

include hw hm in
theorem boot_path : ∃ u v, Path d.W p (start d m) (loadState d (duplicate d m 0) 19 0 u v)
    (5*d.n+(4+(4*digits d.n+6))) := by
  obtain ⟨u, v, h⟩ := copy_all hw hm (x := d.n) le_rfl 0 0
  rw [dup_init] at h
  exact ⟨u, v, (prepare hw m).trans h⟩

def Setup.first (d : Setup) : Space :=
  ⟨false, d.a * digits d.n, d.W, 0, by
    by_contra! h
    exact d.lo.not_ge (Nat.pow_le_pow_right (by decide) h), by rw [Nat.zero_add]; exact d.lo.le⟩

def Setup.second (d : Setup) : Space :=
  ⟨true, d.b * digits d.n, d.W, d.M, by
    by_contra! h
    exact d.hi.not_ge (Nat.pow_le_pow_right (by decide) h), d.cap⟩

def bits (x : Code) : Bank := fun i => ((words x)[i]?).getD 0

theorem bits_zero (x : Code) (i : ℕ) (hi : x.length ≤ i) : bits x i = 0 := by
  simp [bits, words, List.getElem?_eq_none hi]

theorem bits_fit (x : Code) {k : ℕ} (hk : 1 < k) (i : ℕ) : bits x i < k := by
  simp only [bits, words, List.getElem?_map]
  cases x[i]? with
  | none => exact (Nat.zero_lt_one.trans hk)
  | some b => cases b <;> simp <;> omega

theorem initial_eq (x : Code) {w n : ℕ} (hx : x.length = n) (h : n+1 < wordModulus w) :
    MachineState.initial w (words x) = ⟨0, initBank n, bits x⟩ := by
  have hmap : (words x).map (normalizeWord w) = words x := by
    simp only [words, List.map_map]
    apply List.map_congr_left
    intro b _
    exact norm (by dsimp only; split <;> omega)
  have hl : (words x).length = n := by simpa [words]
  rw [MachineState.initial, hmap, hl, norm (by omega : n < wordModulus w)]
  rfl

theorem init_fit {n k : ℕ} (h : n+1 < k) (i : ℕ) : initBank n i < k := by
  simp only [initBank, Function.update_apply]; split <;> omega

theorem bank_init (d : Setup) (u v : ℕ) (b : Bool) (i : ℕ) :
    loadedBank d 0 u v (reg b i) = initBank d.n i := by
  cases i with
  | zero => cases b <;> rfl
  | succ i =>
    have h : 12 ≤ reg b (i+1) := by unfold reg; split <;> omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk, Nat.add_comm 12]; simp [loadedBank, loopBank, initBank]

theorem start_both (d : Setup) (x : Code) (hx : x.length = d.n) (u v : ℕ) :
    Sim d.first (Sim d.second (fun _ => True) (MachineState.initial d.second.w (words x)))
      (MachineState.initial d.first.w (words x)) (loadState d (duplicate d (bits x) 0) 19 0 u v) := by
  rw [initial_eq x hx (show d.n+1 < wordModulus d.second.w from d.fitsB),
    initial_eq x hx (show d.n+1 < wordModulus d.first.w from d.fitsA)]
  refine ⟨rfl, rfl, bank_init d u v false, ?_, init_fit d.fitsA,
    bits_fit x (Nat.lt_of_le_of_lt (by omega) d.fitsA), rfl, rfl, bank_init d u v true,
    ?_, init_fit d.fitsB, bits_fit x (Nat.lt_of_le_of_lt (by omega) d.fitsB), trivial⟩
  · intro j hj
    change duplicate d (bits x) 0 (0+j) = bits x j
    rw [Nat.zero_add, dup_base d _ hj]
  intro j _
  exact dup_second d (bits x) (by rw [← hx]; exact bits_zero x) j

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link
open WordRAM WordRAM.FiniteData Audit

/-! ### Fixed program for first-bit choice, with a polynomial clock -/

def larger (m n : Model) : Model := ⟨m.widthFactor+n.widthFactor+1, Nat.succ_pos _⟩

theorem width_eq (m : Model) (x : Code) :
    encoding.width m x = m.widthFactor * digits x.length := by
  simp [Encoding.width, Encoding.size, encoding, words, wordWidth, digits]

theorem enough (m : Model) (x : Code) : x.length+1 < span m.widthFactor (digits x.length) := by
  have := Nat.le_mul_of_pos_left (digits x.length) m.widthFactor_pos
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) this)

theorem room (m n : Model) (x : Code) :
    span m.widthFactor (digits x.length) + span n.widthFactor (digits x.length) ≤
      wordModulus (encoding.width (larger m n) x) := by
  rw [width_eq]
  let k := digits x.length
  have hk : 1 ≤ k := Nat.succ_pos _
  have h₁ : span m.widthFactor k ≤ span (m.widthFactor+n.widthFactor) k :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  have h₂ : span n.widthFactor k ≤ span (m.widthFactor+n.widthFactor) k :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← Nat.mul_two, span, ← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  change (m.widthFactor+n.widthFactor)*k+1 ≤ (m.widthFactor+n.widthFactor+1)*k
  rw [Nat.add_mul _ 1, Nat.one_mul]; omega

def setup (m n : Model) (x : Code) : Setup :=
  ⟨m.widthFactor, n.widthFactor, x.length, encoding.width (larger m n) x,
    room m n x, enough m x, enough n x⟩

def left (p : Program) : Layout := ⟨false, 19, 19+4*p.code.size⟩
def right (p : Program) : Layout := ⟨true, 19+4*p.code.size, 0⟩

def combine (m n : Model) (p q : Program) : Program :=
  ⟨(boot m.widthFactor n.widthFactor ++ (assemble (left p) 19 p.code.toList ++
    assemble (right p) (right p).start q.code.toList)).toArray⟩

theorem install (m n : Model) (p q : Program) :
    Window (combine m n p q) 0 (boot m.widthFactor n.widthFactor) ∧
    Installed (left p) (combine m n p q) p ∧ Installed (right p) (combine m n p q) q := by
  unfold combine
  have h := Window.all (boot m.widthFactor n.widthFactor ++ (assemble (left p) 19 p.code.toList ++
    assemble (right p) (right p).start q.code.toList))
  refine ⟨h.left, h.right.left, ?_⟩
  have hh := h.right.right
  rw [assemble_length, Array.length_toList] at hh
  exact hh

/-- The second machine need not halt, or even be defined, on a positive input. -/
def Routes (u v : Ticket) (x y : Code) : Prop :=
  (∃ ys, u.output x = some (true::ys) ∧ y = true::ys) ∨
  (∃ zs ys, u.output x = some (false::zs) ∧ v.output x = some (false::ys) ∧ y = false::ys)

def cost (u v : Ticket) (x : Code) := 4*(u.time x + v.time x) + 9*x.length + 25

theorem simulated (u v : Ticket) (x y : Code) (h : Routes u v x y) :
    Finishes (encoding.width (larger u.model v.model) x)
      (combine u.model v.model u.program v.program)
      (MachineState.initial (encoding.width (larger u.model v.model) x) (words x))
      (words y) (cost u v x) := by
  let d := setup u.model v.model x
  have h1 : d.first.w = encoding.width u.model x := (width_eq u.model x).symm
  have h2 : d.second.w = encoding.width v.model x := (width_eq v.model x).symm
  have hlen : x.length = d.n := rfl
  obtain ⟨hw, hi, hj⟩ := install u.model v.model u.program v.program
  obtain ⟨a,b,hpath⟩ := boot_path (d:=d) hw (bits_fit x d.one)
  change Finishes d.W _ (MachineState.initial d.W (words x)) _ _
  rw [initial_eq x hlen d.fits]
  have hsim := start_both d x hlen a b
  have fr := otherFrame d.first d.second rfl rfl (by change 0+d.M ≤ d.M; omega)
    (MachineState.initial d.second.w (words x))
  have hd : digits d.n ≤ x.length+2 := by
    rw [← hlen, digits]; have := Nat.log2_le_self (x.length+1); omega
  unfold cost
  rcases h with ⟨ys, hu, rfl⟩ | ⟨zs, ys, hu, hv, rfl⟩
  · have halt := (readAt_iff.mp hu).1
    unfold Search.execution run at halt
    rw [← h1] at halt
    obtain ⟨z,hz⟩ := run_to_stop fr rfl hi hsim rfl halt
    have hg := z.emit fr rfl (Or.inl (by decide))
    have hl := Needle.ticket_length hu
    exact (hpath.finish hg).mono (by simp only [List.length_cons, List.length_map] at hl ⊢; omega)
  have halt := (readAt_iff.mp hu).1
  have halt' := (readAt_iff.mp hv).1
  unfold Search.execution run at halt halt'
  rw [← h1] at halt
  rw [← h2] at halt'
  obtain ⟨z,hz⟩ := run_to_stop fr rfl hi hsim rfl halt
  obtain ⟨t,hp,ht,hk⟩ := z.forward fr rfl rfl
  obtain ⟨w, hw⟩ := run_to_stop (trivialFrame _) rfl hj hk ht halt'
  have hg := w.emit (trivialFrame _) rfl (Or.inr rfl)
  have hl := Needle.ticket_length hv
  exact (hpath.finish (hp.finish hg)).mono (by simp only [List.length_cons, List.length_map] at hl ⊢; omega)

theorem capacity {m n : Model} (hm : m.widthFactor ≤ n.widthFactor) (x : Code) :
    bitSize m x ≤ bitSize n x := by
  unfold bitSize Encoding.bitSize
  rw [width_eq, width_eq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)

theorem clock (u v : Ticket) (x : Code) :
    cost u v x ≤ (4*(u.multiplier+v.multiplier)+34) *
      (1+bitSize (larger u.model v.model) x)^(u.degree+v.degree+1) := by
  let m := larger u.model v.model
  let k := u.degree+v.degree+1
  let p := (1+bitSize m x)^k
  have h (t : Ticket) (ht : t.model.widthFactor ≤ m.widthFactor) (hd : t.degree ≤ k) :
      t.time x ≤ t.multiplier*p :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.add_le_add_left (capacity ht x) _) _).trans
      (Nat.pow_le_pow_right (by omega) hd))
  have hu := h u (by unfold m larger; dsimp; omega) (by unfold k; omega)
  have hv := h v (by unfold m larger; dsimp; omega) (by unfold k; omega)
  have hn : x.length ≤ bitSize m x := by
    have hl : encoding.size x = x.length := by simp [Encoding.size, encoding, words]
    have hw : 0 < encoding.width m x := Nat.mul_pos m.widthFactor_pos (Nat.succ_pos _)
    rw [← hl]; exact Nat.le_mul_of_pos_right _ hw
  have h₁ : 1+bitSize m x ≤ p := Nat.le_self_pow (by unfold k; omega) _
  change cost u v x ≤ (4*(u.multiplier+v.multiplier)+34)*p
  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul]; unfold cost; omega

/-- Closure under first-bit choice for the exact upstream interpreter. -/
theorem link (u v : Ticket) : ∃ t : Ticket, ∀ x y, Routes u v x y → t.output x = some y := by
  obtain ⟨t,hm,hp,hk,hd⟩ := represent (larger u.model v.model)
    (combine u.model v.model u.program v.program) (4*(u.multiplier+v.multiplier)+34) (u.degree+v.degree+1)
  refine ⟨t, fun x y h => ?_⟩
  obtain ⟨n,hn,hc⟩ := simulated u v x y h
  unfold Ticket.output Ticket.time
  rw [hm,hp,hk,hd]
  exact readAt_of_halts hn (hc.trans (clock u v x))

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Link

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Audit
open WordRAM.FiniteData

/-! ### Three independent tests: range, selection, and refutation

The geometric condition refers to the table, the selection condition to the
checker as a relation on bits, and the refutation condition to the negative
witness format. The latter can be shared by all verifiers of a label. -/

def geometry (I : RationalInformationInput) (p : InformationalProperty) : Prop :=
  LocalTest.cloudTest p (LocalTest.rays I.source) (LocalTest.onSimplex I.source)

/-- The projection of the checker's accepting pairs onto inputs. -/
def Language (v : PositiveInformationVerifier) (x : Code) : Prop := ∃ y, check v x y = true

def ExactRange (v : PositiveInformationVerifier) (p : InformationalProperty) : Prop :=
  ∀ I : RationalInformationInput, Language v (I.code p) ↔ geometry I p

/-- Uniformize the executable relation or signal its empty fibre. No score
comparisons, geometric predicates or negative data appear in this task. -/
def Selector (v : PositiveInformationVerifier) (p : InformationalProperty) : Prop :=
  ∃ t : Ticket, ∀ x, ValidCertificationInput p x →
    (∃ y, t.output x = some (true::y) ∧ check v x y = true) ∨
    (∃ z, t.output x = some (false::z) ∧ ¬ Language v x)

/-- A promise search problem: provide a counterexample on failed geometric
tests. No behaviour is prescribed on geometrically positive examples. -/
def Refuter (p : InformationalProperty) : Prop :=
  ∃ t : Ticket, ∀ I : RationalInformationInput, ¬ geometry I p →
    ∃ y, t.output (I.code p) = some (false::y) ∧ Red I p y

variable {v : PositiveInformationVerifier} {p : InformationalProperty}

theorem geometry_iff (I : RationalInformationInput) (p : InformationalProperty) :
    geometry I p ↔ HasInformationalProperty I.source p := LocalTest.cloud_iff _ _

theorem range_iff : ExactRange v p ↔ v.Sound p ∧ v.Complete p := by
  simp only [ExactRange, Language, geometry_iff, check_iff,
    PositiveInformationVerifier.Sound, PositiveInformationVerifier.Complete]
  constructor
  · intro h
    exact ⟨fun I y hy => (h I).mp ⟨y, hy⟩, fun I => (h I).mpr⟩
  rintro ⟨hs, hc⟩ I
  exact ⟨fun ⟨y, hy⟩ => hs I y hy, hc I⟩

theorem decompose (h : CheckedRationalExpressionCertificationQuestion v p) :
    ExactRange v p ∧ Selector v p ∧ Refuter p := by
  rw [CheckedRationalExpressionCertificationQuestion, ← ticket_iff] at h
  obtain ⟨hs, hc, t, ht⟩ := h
  refine ⟨range_iff.mpr ⟨hs,hc⟩, ⟨t, ?_⟩, t, ?_⟩
  · rintro x ⟨I, rfl⟩
    obtain ⟨_, ho, hv⟩ := ht _ ⟨I, rfl⟩
    obtain ⟨c, rfl, hc⟩ := hv I rfl
    cases c with
    | positive y => exact Or.inl ⟨y, ho, check_iff.mpr hc⟩
    | negative c =>
      exact Or.inr ⟨c.code, ho, fun ⟨z, hz⟩ => hc.2.rejects hc.1 (hs I z (check_iff.mp hz))⟩
  intro I hneg
  obtain ⟨_, ho, hv⟩ := ht _ ⟨I, rfl⟩
  obtain ⟨c, rfl, hc⟩ := hv I rfl
  cases c with
  | positive y => exact (hneg ((geometry_iff I p).mpr (hs I y hc))).elim
  | negative c => exact ⟨c.code, ho, red_iff.mpr ⟨c, rfl, hc⟩⟩

/-- Combine machines of unrelated widths and clocks, even when an input
has several interpretations. Determinism forces the *same* refutation code. -/
theorem recompose (hr : ExactRange v p) (hu : Selector v p) (hw : Refuter p) :
    CheckedRationalExpressionCertificationQuestion v p := by
  rw [CheckedRationalExpressionCertificationQuestion, ← ticket_iff]
  obtain ⟨u, hu⟩ := hu
  obtain ⟨w, hw⟩ := hw
  obtain ⟨t, ht⟩ := Link.link u w
  refine ⟨(range_iff.mp hr).1, (range_iff.mp hr).2, t, ?_⟩
  intro x hx
  rcases hu x hx with ⟨y, ho, hy⟩ | ⟨z, ho, hn⟩
  · refine ⟨true::y, ht _ _ (Or.inl ⟨y, ho, rfl⟩), fun I he => ⟨.positive y, rfl, ?_⟩⟩
    rw [← he] at hy
    exact check_iff.mp hy
  have get (I : RationalInformationInput) (he : I.code p = x) :
      ∃ y, w.output x = some (false::y) ∧ Red I p y := by
    rw [← he] at hn ⊢
    exact hw I (mt (hr I).mpr hn)
  obtain ⟨I, hi⟩ := hx
  obtain ⟨y, hy, _⟩ := get I hi
  refine ⟨false::y, ht _ _ (Or.inr ⟨z, y, ho, hy, rfl⟩), fun J hj => ?_⟩
  obtain ⟨a, ha, hr⟩ := get J hj
  obtain ⟨c, rfl, hn, hv⟩ := red_iff.mp hr
  exact ⟨.negative c, Option.some.inj (ha.symm.trans hy), hn, hv⟩

theorem split_iff (v : PositiveInformationVerifier) (p : InformationalProperty) :
    ExactRange v p ∧ Selector v p ∧ Refuter p ↔ CheckedRationalExpressionCertificationQuestion v p :=
  ⟨fun ⟨a,b,c⟩ => recompose a b c, decompose⟩

/-- Once one verifier works, switching verifiers needs just language agreement
and polynomial selection of positives or recognition of empty fibres. -/
theorem change_verifier {u : PositiveInformationVerifier}
    (h : CheckedRationalExpressionCertificationQuestion u p) :
    CheckedRationalExpressionCertificationQuestion v p ↔
      (∀ x, ValidCertificationInput p x → (Language v x ↔ Language u x)) ∧ Selector v p := by
  obtain ⟨hr, _, hw⟩ := decompose h
  rw [← split_iff]
  constructor
  · rintro ⟨hv, ht, _⟩
    refine ⟨?_, ht⟩
    rintro x ⟨I, rfl⟩
    exact (hv I).trans (hr I).symm
  rintro ⟨he, ht⟩
  exact ⟨fun I => (he _ ⟨I, rfl⟩).trans (hr I), ht, hw⟩

/-- The exponential obstruction already strikes the refutation *promise*
problem, before the positive verifier or its language is chosen. -/
theorem no_strong_refuter (s : Bool) : ¬ Refuter (Needle.label s) := by
  rintro ⟨t, ht⟩
  obtain ⟨k, hk, small⟩ := Needle.too_small s t
  obtain ⟨y, hy, hr⟩ := ht (Needle.input s k) (mt (geometry_iff _ _).mp (Needle.fails s hk))
  obtain ⟨c, rfl, hn, hv⟩ := red_iff.mp hr
  have hlen := Needle.long_negative s hk c hn hv
  exact hlen.not_ge ((Nat.le_succ _).trans ((Needle.ticket_length hy).trans small.le))

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Audit

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Size
open WordRAM.FiniteData LocalTest

/-! ### Exactly four labels have polynomially short negative witnesses -/

def payload (xs : List Atom) : ℕ := (xs.flatMap Atom.code).length

theorem append (xs ys : List Atom) : payload (xs ++ ys) = payload xs + payload ys := by
  simp only [payload, List.flatMap_append, List.length_append]

theorem single (x : Atom) : payload [x] = x.code.length := by simp [payload]

theorem cells (xs : List Atom) : xs.length ≤ payload xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    have h : 0 < a.code.length := by cases a <;> exact Nat.zero_lt_succ _
    change xs.length+1 ≤ payload ([a] ++ xs)
    rw [append, single]; omega

theorem prefix_bits (n : ℕ) : (natCode n).length ≤ 2*n+5 := by
  simp only [natCode, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, List.length_ofFn]
  have := Nat.log2_le_self (n+1)
  omega

theorem table (xs : List Atom) : (tableCode xs).length ≤ 3*payload xs + 5 := by
  rw [tableCode, List.length_append, ← payload]
  have := prefix_bits xs.length; have := cells xs; omega

theorem one_row (xs : List (List Atom)) (x : List Atom) (h : x ∈ xs) :
    payload x ≤ payload xs.flatten := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.flatten_cons, append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    exact (ih h).trans (Nat.le_add_left _ _)

theorem sum_cap {α : Type} (xs : List α) (f : α → List Atom) (k : ℕ)
    (h : ∀ x ∈ xs, payload (f x) ≤ k) : payload (xs.flatMap f) ≤ xs.length*k := by
  induction xs with
  | nil => simp [payload]
  | cons x xs ih =>
    rw [List.flatMap_cons, append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun a ha => h _ (List.mem_cons_of_mem _ ha))) (h _ (by simp))

theorem fixed_cap {n : ℕ} (f : Fin n → Atom) (k : ℕ) (h : ∀ i, (f i).code.length ≤ k) :
    payload (List.ofFn f) ≤ n*k := by
  have his (x : Atom) (hx : x ∈ List.ofFn f) : payload [x] ≤ k := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rw [single]; exact h i
  simpa using sum_cap (List.ofFn f) (fun x => [x]) k his

theorem count (n : ℕ) (card : Fin n → ℕ) :
    (finiteProfiles n card).length = ∏ i, card i := by
  induction n with
  | zero => simp [finiteProfiles]
  | succ n ih =>
    rw [finiteProfiles, Fin.prod_univ_succ, List.length_flatMap]
    simp only [List.length_map, ih, List.map_const', List.sum_replicate,
      List.length_ofFn, smul_eq_mul]

theorem profiles (a : InformationAlphabet) : a.profiles.length = Fintype.card a.Profile := by
  simp [InformationAlphabet.profiles, InformationAlphabet.Profile, InformationAlphabet.Signal,
    InformationAlphabet.Index, count, Fintype.card_pi]

variable (I : RationalInformationInput) (p : InformationalProperty)

def row (e : I.alphabet.State) (x : I.alphabet.Profile) : List Atom :=
  [.integer (Int.ofNat e.val)] ++ I.alphabet.profileAtoms x ++ [.rational (I.prior.val (e, x))]

/-- Each dimension and the profile headers are already paid for in the input.
One state suffices, including when the set of signals is empty. -/
theorem paid :
    I.alphabet.signals ≤ (I.code p).length ∧
    I.alphabet.profiles.length ≤ (I.code p).length ∧
    payload (I.alphabet.profiles.flatMap I.alphabet.profileAtoms) ≤ (I.code p).length := by
  let a := I.alphabet
  let rows := List.ofFn (fun e : I.alphabet.State => a.profiles.flatMap (row I e))
  let dims := List.ofFn (fun i : a.Index => Atom.integer (Int.ofNat (a.signalCard i)))
  have hu : payload dims + payload rows.flatten ≤ (I.code p).length := by
    rw [RationalInformationInput.code, tableCode, List.length_append, ← payload]
    let hdr : List Atom := [.integer (Int.ofNat (propertyTag p)), .integer (Int.ofNat a.states),
      .integer (Int.ofNat a.signals)]
    change _ ≤ _ + payload (hdr ++ dims ++ rows.flatten ++ I.score.atoms)
    rw [append, append, append]; omega
  let e : I.alphabet.State := ⟨0, a.states_pos⟩
  have hr := one_row rows (a.profiles.flatMap (row I e)) (List.mem_ofFn.mpr ⟨e, rfl⟩)
  have step (l : List a.Profile) : l.length + payload (l.flatMap a.profileAtoms) ≤
      payload (l.flatMap (row I e)) := by
    induction l with
    | nil => exact le_rfl
    | cons x xs ih =>
      have hp := cells [Atom.rational (I.prior.val (e, x))]
      rw [List.length_singleton] at hp
      rw [List.length_cons, List.flatMap_cons, List.flatMap_cons, append, append, row, append, append]
      dsimp only [a] at ih ⊢
      omega
  have hd := cells dims
  rw [show dims.length = I.alphabet.signals from List.length_ofFn] at hd
  have hz := (step a.profiles).trans hr
  change _ ∧ a.profiles.length ≤ _ ∧ payload (a.profiles.flatMap a.profileAtoms) ≤ _
  omega

def mask {a : InformationAlphabet} (S : Finset a.Index) : List Atom :=
  List.ofFn fun i : a.Index => .bit (decide (i ∈ S))

theorem mask_bits {a : InformationAlphabet} (S : Finset a.Index) : payload (mask (a := a) S) ≤ a.signals*3 :=
  fixed_cap _ _ (fun _ => le_rfl)

theorem weak (S T U : Finset I.alphabet.Index) :
    (false :: (CertificationOutput.weakViolation (a := I.alphabet) S T U).code).length ≤
      30 * ((I.code p).length + 1) := by
  let a := I.alphabet
  let l := [Atom.integer 1] ++ mask (a:=a) S ++ mask (a:=a) T ++ mask (a:=a) U
  have h := table l
  have h₁ : payload [.integer 1] = 8 := by decide
  change (tableCode l).length+1 ≤ _
  have hs := mask_bits (a:=a) S
  have ht := mask_bits (a:=a) T
  have hu := mask_bits (a:=a) U
  have hd : a.signals ≤ _ := (paid I p).1
  have hb : payload l ≤ 8 + a.signals*9 := by
    unfold l; rw [append,append,append,h₁]; omega
  omega

theorem bounded_rows {a : InformationAlphabet} (g : RationalGarbling a)
    (hb : ∀ x z, (g.kernel x).val z = 0 ∨ (g.kernel x).val z = 1) (l : List a.Profile) :
    payload (l.flatMap fun x => a.profileAtoms x ++
      List.ofFn fun z : Fin g.reports => .rational ((g.kernel x).val z)) ≤
    payload (l.flatMap a.profileAtoms) + l.length * (g.reports * 13) := by
  induction l with
  | nil => simp [payload]
  | cons x xs ih =>
    have h := fixed_cap (fun z : Fin g.reports => Atom.rational ((g.kernel x).val z)) 13 (by
      intro z
      rcases hb x z with e|e <;> rw [e] <;> decide)
    rw [List.flatMap_cons, List.flatMap_cons, append, append, append, List.length_cons, Nat.succ_mul]
    omega

theorem moderate (A B : Finset I.alphabet.Index) (g : RationalGarbling I.alphabet)
    (hc : g.reports = Fintype.card (Option I.alphabet.Profile))
    (hb : ∀ x z, (g.kernel x).val z = 0 ∨ (g.kernel x).val z = 1) :
    (false :: (CertificationOutput.disclosureViolation A B g).code).length ≤
      60 * ((I.code p).length + 1)^2 := by
  let a := I.alphabet
  let n := (I.code p).length
  let rows := a.profiles.flatMap fun x => a.profileAtoms x ++
    List.ofFn fun z : Fin g.reports => Atom.rational ((g.kernel x).val z)
  let l := [Atom.integer 2] ++ mask (a:=a) A ++ mask (a:=a) B ++
    [Atom.integer (Int.ofNat g.reports)] ++ rows
  have h := table l
  change (tableCode l).length+1 ≤ 60*(n+1)^2
  obtain ⟨hd,hp,hw⟩ : a.signals ≤ n ∧ a.profiles.length ≤ n ∧
      payload (a.profiles.flatMap a.profileAtoms) ≤ n := paid I p
  have ht : payload [.integer 2] = 8 := by decide
  have ha := mask_bits (a:=a) A
  have hb' := mask_bits (a:=a) B
  have hg : g.reports ≤ n+1 := by
    rw [hc, Fintype.card_option, ← profiles]
    exact Nat.succ_le_succ hp
  have hr : payload [.integer (Int.ofNat g.reports)] ≤ 2*g.reports + 8 := by
    simp only [single, Atom.code, intCode, (show (Int.ofNat g.reports).natAbs = g.reports from rfl),
      List.length_append, List.length_cons, List.length_nil]
    have := prefix_bits g.reports; omega
  have hrows : payload rows ≤ n+n*((n+1)*13) :=
    (bounded_rows g hb a.profiles).trans (Nat.add_le_add hw
      (Nat.mul_le_mul hp (Nat.mul_le_mul_right _ hg)))
  have hl : payload l ≤ 8 + n*6 + (2*(n+1)+8) + (n+n*((n+1)*13)) := by
    unfold l; rw [append,append,append,append,ht]; omega
  exact (Nat.succ_le_succ h).trans ((Nat.succ_le_succ (Nat.add_le_add_right
    (Nat.mul_le_mul_left 3 hl) 5)).trans (by nlinarith))

/-- `N` counts input bits. These are bounds on a full checked negative output,
including the outer Boolean tag and all the zero entries in the kernel. -/
theorem short (hs : p ≠ .strongSubstitutes) (hc : p ≠ .strongComplements)
    (hn : ¬ Audit.geometry I p) :
    ∃ y, Audit.Red I p y ∧ (false::y).length ≤ 60*((I.code p).length+1)^2 ∧
      (¬IsModerate p → (false::y).length ≤ 30*((I.code p).length+1)) := by
  obtain ⟨c, hne, hv, hf⟩ := normal_negative I p (mt (Audit.geometry_iff _ _).mpr hn)
  refine ⟨c.code, Audit.red_iff.mpr ⟨c,rfl,hne,hv⟩, ?_⟩
  cases c with
  | accept => exact (hne rfl).elim
  | weakViolation S T U =>
    have h := weak I p S T U
    exact ⟨h.trans (by nlinarith), fun _ => h⟩
  | disclosureViolation A B g =>
    have hm : IsModerate p := by
      obtain ⟨kind, _⟩ := hv
      exact kind.imp_right fun h => h.resolve_right (fun h => h.elim hs hc)
    exact ⟨moderate I p A B g (hf hm).1 (hf hm).2, fun h => (h hm).elim⟩

def PolynomialNegatives (p : InformationalProperty) : Prop :=
  ∃ k d : ℕ, ∀ J : RationalInformationInput, ¬ Audit.geometry J p →
    ∃ y, Audit.Red J p y ∧ (false::y).length ≤ k*((J.code p).length+1)^d

theorem strong_long (s : Bool) : ¬ PolynomialNegatives (Needle.label s) := by
  rintro ⟨k,d,h⟩
  let t : Audit.Ticket := ⟨0, [], k, d⟩
  obtain ⟨m, hm, small⟩ := Needle.too_small s t
  obtain ⟨y, hy, he⟩ := h (Needle.input s m) (mt (Audit.geometry_iff _ _).mp (Needle.fails s hm))
  obtain ⟨c, rfl, hn, hv⟩ := Audit.red_iff.mp hy
  have hlen := Needle.long_negative s hm c hn hv
  let x := Needle.instanceCode s m
  have hsize : x.length ≤ bitSize t.model x := by
    have hs : encoding.size x = x.length := by simp [WordRAM.Encoding.size, encoding, words]
    have hw : 0 < encoding.width t.model x := Nat.mul_pos t.model.widthFactor_pos (Nat.succ_pos _)
    rw [← hs]; exact Nat.le_mul_of_pos_right _ hw
  have ht : k*(x.length+1)^d ≤ t.time x :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show x.length+1 ≤ 1+bitSize t.model x by omega) _)
  exact hlen.not_ge ((Nat.le_succ _).trans (he.trans (ht.trans small.le)))

/-- A size dichotomy on the exact counterexample format, independent of
checker choice, algorithms, and the complexity of comparing real scores. -/
theorem dichotomy : PolynomialNegatives p ↔ p ≠ .strongSubstitutes ∧ p ≠ .strongComplements := by
  constructor
  · intro h; constructor
    · rintro rfl; exact strong_long true h
    rintro rfl; exact strong_long false h
  rintro ⟨hs,hc⟩
  refine ⟨60,2,fun J hn => ?_⟩
  obtain ⟨y,hy,he,_⟩ := short J p hs hc hn
  exact ⟨y,hy,he⟩

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements.Size

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements

/-- Binary answers for the strong labels and three tests on the fixed
verifier for the other four labels. -/
def certificationTest (verifier : PositiveInformationVerifier) (p : InformationalProperty) : Prop :=
  match p with
  | .strongSubstitutes | .strongComplements => False
  | _ => Audit.ExactRange verifier p ∧ Audit.Selector verifier p ∧ Audit.Refuter p

/-- Even picking a different positive verifier for each property cannot solve all
six certification problems. -/
theorem noFamily : ¬∃ vs : InformationalProperty → PositiveInformationVerifier,
    ∀ p, CheckedRationalExpressionCertificationQuestion (vs p) p := by
  rintro ⟨vs, h⟩
  exact Needle.strong_impossible (vs .strongSubstitutes) true (h .strongSubstitutes)

end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements

/-!
## Questions and answers
-/

namespace EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements

/-- Pure-identity notation preserving the upstream EconCSLib `answer(...)` header syntax
without vendoring the placeholder-elaborator utility. -/
local macro "answer(" t:term ")" : term => pure t

/-- A structural characterization of the selected informational property. -/
theorem structuralCharacterization (property : InformationalProperty) :
    StructuralCharacterizationQuestion allSources property (answer(LocalTest.structural property)) := by
  intro E I X _ _ _ _ _ _ _ s _
  exact LocalTest.cloud_iff s property

/-- A posterior-geometric characterization of the selected informational property. -/
theorem posteriorCharacterization (property : InformationalProperty) :
    PosteriorGeometricCharacterizationQuestion allSources property (answer(LocalTest.geometric property)) := by
  intro E I X _ _ _ _ _ _ _ s _
  change LocalTest.cloudTest property
    (fun a e => observationProbability s Finset.univ a * posterior s Finset.univ a e)
    (LocalTest.onSimplex s) ↔ _
  simp only [LocalTest.full_ray]
  exact LocalTest.cloud_iff s property

/-- Explicit rational-expression specialization with encoded positive and negative
certificates. -/
theorem algorithmicCertification (verifier : PositiveInformationVerifier)
    (property : InformationalProperty) :
    answer(certificationTest verifier property) ↔ CheckedRationalExpressionCertificationQuestion verifier property := by
  cases property with
  | strongSubstitutes => exact iff_of_false id (Needle.strong_impossible verifier true)
  | strongComplements => exact iff_of_false id (Needle.strong_impossible verifier false)
  | _ => exact Audit.split_iff _ _

/-- A characterization on the specified class of information sources. -/
theorem specialCaseCharacterization (scope : SourceScope) (property : InformationalProperty) :
    SpecialCaseClassificationQuestion scope property (answer(LocalTest.structural property)) := by
  intro E I X _ _ _ _ _ _ _ s _
  exact LocalTest.cloud_iff s property

#print axioms structuralCharacterization
#print axioms posteriorCharacterization
#print axioms algorithmicCertification
#print axioms LocalTest.rational_negative_iff
#print axioms Size.short
#print axioms Size.dichotomy
#print axioms Link.link
#print axioms Audit.change_verifier
#print axioms Audit.no_strong_refuter
#print axioms Audit.bounded_iff
#print axioms Audit.unbounded_iff
#print axioms Needle.strong_impossible
#print axioms noFamily
#print axioms specialCaseCharacterization
end EconCSLib.OpenProblem.New.EconCSBench.InformationalSubstitutesComplements
