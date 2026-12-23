import Approx.Scale

/-! # Rectangular increments under equal-size row substitutions -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace ConvexReports.Approx.Arrange
open Ball

variable {X : Type*} [Fintype X] {U : Mat X} {D c : ℝ} {s t u : Finset X} {k l : ℕ}

omit [Fintype X] in
def rect (U : Mat X) (s t : Finset X) : ℝ := ∑ i ∈ s, ∑ j ∈ t, U i j

omit [Fintype X] in
theorem turn (h : twin U) (s t : Finset X) : rect U s t = rect U t s := by
  rw [rect,sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h ..

variable [DecidableEq X]

omit [Fintype X] in
def off (U : Mat X) (c : ℝ) : Mat X := fun i j => if i = j then 0 else U i j - c

omit [Fintype X] in
theorem off_twin (h : twin U) (c : ℝ) : twin (off U c) := by
  intro i j; simp only [off,eq_comm (a := i),h i j]

omit [Fintype X] in
theorem rect_off (U : Mat X) (c : ℝ) (h : Disjoint s t) :
    rect (off U c) s t = rect U s t - #s * (#t * c) := by
  have he (i) (hi : i ∈ s) : (∑ j ∈ t, off U c i j) = ∑ j ∈ t, (U i j - c) :=
    sum_congr rfl fun j hj => if_neg (fun e : i = j => disjoint_left.mp h hi (e.symm ▸ hj))
  rw [rect,rect,sum_congr rfl he]; simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]

omit [Fintype X] [DecidableEq X] in
def enum (s : Finset X) (hs : #s = k) : Fin k ↪ X :=
  (equivFinOfCardEq hs).symm.toEmbedding.trans (Function.Embedding.subtype _)

omit [Fintype X] [DecidableEq X] in
theorem enum_mem (hs : #s = k) (i : Fin k) : enum s hs i ∈ s :=
  ((equivFinOfCardEq hs).symm i).property

omit [Fintype X] [DecidableEq X] in
theorem enum_eq (hs : #s = k) (f : X → ℝ) : (∑ i, f (enum s hs i)) = ∑ i ∈ s, f i :=
  ((equivFinOfCardEq hs).symm.sum_comp (fun i => f i.val)).trans (sum_coe_sort s f)

omit [Fintype X] [DecidableEq X] in
theorem enum_ne (hs : #s = k) (ht : #t = l) (h : Disjoint s t) (i j) :
    enum s hs i ≠ enum t ht j :=
  fun e => disjoint_left.mp h (enum_mem hs i) (e.symm ▸ enum_mem ht j)

omit [Fintype X] [DecidableEq X] in
theorem read_rect (U : Mat X) (hs : #s = k) (ht : #t = k) (hu : #u = l) :
    contrast U (enum s hs) (enum t ht) (enum u hu) = rect U s u - rect U t u := by
  simp only [contrast,rect,sum_sub_distrib,enum_eq]
  rw [enum_eq hs (fun i => ∑ j ∈ u, U i j),enum_eq ht (fun i => ∑ j ∈ u, U i j)]

structure Swaps (U : Mat X) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  flip : twin U
  move : ∀ s t u : Finset X, Disjoint s t → Disjoint s u → Disjoint t u → #s = #t → #s ≤ #u →
    |rect U s u - rect U t u| ≤ D * q #s * q #u ^ 3

theorem swap_off (ht : twin U) (h : spread U D) (hd : ∀ i j, |U i i - U j j| ≤ 2*D)
    (c : ℝ) : Swaps (off U c) (factor (Fintype.card X) D) := by
  have hD := (abs_nonneg _).trans (h (Fintype.equivFin X) (Fintype.equivFin X))
  refine ⟨factor_nonneg hD _,off_twin ht c,?_⟩
  intro s t u hst hsu htu he hl
  rw [rect_off U c hsu,rect_off U c htu,← he,sub_sub_sub_cancel_right]
  rcases (card s).eq_zero_or_pos with hz|hp
  · have hs := card_eq_zero.mp hz
    have ht' := card_eq_zero.mp (he.symm.trans hz)
    simp [hs,ht',rect]
  apply scale hD hp hl (card_le_univ _)
  rw [← read_rect U rfl he.symm rfl]
  exact bridge _ _ _ (enum_ne _ _ hst) (enum_ne _ _ hsu) (enum_ne _ _ htu) ht h hd

omit [Fintype X] in
theorem Swaps.same (h : Swaps U D) (hs : Disjoint s u) (ht : Disjoint t u)
    (he : #s = #t) (hl : #s ≤ #u) : |rect U s u - rect U t u| ≤ D * q #s * q #u ^ 3 := by
  have hb : #(s \ t) ≤ #s := card_le_card sdiff_subset
  have hd : Disjoint (s \ t) (t \ s) := disjoint_sdiff.mono_left sdiff_subset
  have hh := h.move _ _ _ hd (hs.mono_left sdiff_subset) (ht.mono_left sdiff_subset)
    (card_sdiff_comm he) (hb.trans hl)
  have he' (a b : Finset X) : rect U (a \ b) u + rect U (a ∩ b) u = rect U a u := by
    rw [rect,rect,rect,← sum_union (disjoint_sdiff_inter a b),sdiff_union_inter]
  rw [show rect U s u - rect U t u = rect U (s \ t) u - rect U (t \ s) u by
    have hx := he' t s; rw [inter_comm] at hx; linarith only [hx,he' s t]]
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q_mono hb) h.nonneg)
    (pow_nonneg (q_nonneg _) _))

end ConvexReports.Approx.Arrange
