import Approx.Center

/-! # From disjoint rectangles to all cuts

Thin each side down to a third of the alphabet, then use a random cut of
the item set to remove the disjointness condition for zero diagonal arrays.
-/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace ConvexReports.Approx.Arrange
open Ball Walsh

variable {X : Type*} [Fintype X] [DecidableEq X] {U : Mat X} {D : ℝ}
  {s t : Finset X} {k l n : ℕ}

def bill (k l : ℕ) := q k * q l ^ 3 + q l * q k ^ 3

theorem bill_nonneg (k l) : 0 ≤ bill k l := by
  have := q_nonneg k; have := q_nonneg l; unfold bill; positivity

theorem bill_flip (k l) : bill k l = bill l k := add_comm ..

theorem bill_le {r m} (hk : k ≤ r) (hl : l ≤ m) : bill k l ≤ bill r m := by
  have hk' := q_nonneg k; have hl' := q_nonneg l
  have hr := q_nonneg r; have hm := q_nonneg m
  unfold bill; gcongr <;> apply q_mono <;> assumption

theorem sample_size (hk : k ≤ n) (hn : 3 ≤ n) :
    ∃ i, i ≤ k ∧ 3*i ≤ n ∧ k ≤ 5*i := ⟨min k (n/3),by omega,by omega,by omega⟩

omit [Fintype X] in
theorem restore (f : X → ℝ) (hn : 3 ≤ n) (hs : #s ≤ n) (hD : 0 ≤ D)
    (h : ∀ u ⊆ s, 3*#u ≤ n → |∑ i ∈ u, f i| ≤ D) : |∑ i ∈ s, f i| ≤ 5 * D := by
  rcases (card s).eq_zero_or_pos with hh|hh
  · simp only [card_eq_zero.mp hh,sum_empty,abs_zero]; positivity
  obtain ⟨i,hi,ht,hi'⟩ := sample_size hs hn
  have hp : 0 < i := by omega
  have ha := thin f hi (x := 0) (C := D) (fun u hu he => by
    rw [zero_sub,abs_neg]; exact h _ hu (he.symm ▸ ht))
  simp only [zero_sub,abs_neg,abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    ← mul_div_assoc] at ha
  have he : (#s:ℝ) ≤ 5 * i := by exact_mod_cast hi'
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < i by positivity)
  linarith only [(div_le_iff₀ (by positivity)).mp ha,mul_le_mul_of_nonneg_left he hD]

theorem Swaps.both (h : Swaps U D) (hz : centered U) (hs : Disjoint s t)
    (ha : 3*#s ≤ Fintype.card X) (hb : 3*#t ≤ Fintype.card X) :
    |rect U s t| ≤ 4 * D * bill #s #t := by
  have h₁ := q_nonneg #s
  have h₂ := q_nonneg #t
  have hD := h.nonneg
  rcases le_total #s #t with he|he
  · apply (h.short hz hs he hb).trans
    rw [bill,mul_add,← mul_assoc]; exact le_add_of_nonneg_right (by positivity)
  rw [turn h.flip,bill_flip]
  apply (h.short hz hs.symm he ha).trans
  rw [bill,mul_add,← mul_assoc]; exact le_add_of_nonneg_right (by positivity)

theorem Swaps.long (h : Swaps U D) (hz : centered U) (hn : 3 ≤ Fintype.card X)
    (hs : Disjoint s t) : |rect U s t| ≤ 100 * D * bill #s #t := by
  have hD : 0 ≤ 4 * D := mul_nonneg (by norm_num) h.nonneg
  have hb := mul_nonneg hD (bill_nonneg #s #t)
  rw [show 100 * D * bill #s #t = 5 * (5 * (4 * D * bill #s #t)) by ring]
  refine restore (fun i => ∑ j ∈ t, U i j) hn (card_le_univ _) (by positivity) ?_
  intro a ha h₁
  rw [← rect,turn h.flip]
  apply restore _ hn (card_le_univ _) hb
  intro b hsb h₂
  rw [← rect,turn h.flip]
  exact (h.both hz (hs.mono ha hsb) h₁ h₂).trans
    (mul_le_mul_of_nonneg_left (bill_le (card_le_card ha) (card_le_card hsb)) hD)

omit [Fintype X] in
theorem crossing (U : Mat X) (s t b : Finset X) :
    2 * (rect U (s ∩ b) (t \ b) + rect U (s \ b) (t ∩ b)) =
    ∑ i ∈ s, ∑ j ∈ t, U i j * (1 - bit b i * bit b j) := by
  simp only [rect,← filter_mem_eq_inter,← filter_notMem_eq_sdiff,sum_filter,
    ← sum_add_distrib,mul_sum]
  apply sum_congr rfl; intro i _
  by_cases hi : i ∈ b <;> simp only [hi,not_true_eq_false,not_false_eq_true,if_true,if_false,zero_add,add_zero,mul_sum]
  all_goals exact sum_congr rfl fun j _ => by unfold bit; split_ifs <;> first | contradiction | ring

theorem recover (hu : ∀ i, U i i = 0) (s t : Finset X) :
    (𝔼 b : Finset X, 2 * (rect U (s ∩ b) (t \ b) + rect U (s \ b) (t ∩ b))) = rect U s t := by
  simp only [crossing,expect_sum_comm,← mul_expect,expect_sub_distrib,Fintype.expect_const]
  rw [rect]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  rw [expect_eq_sum_div_card,bit_avg]
  split <;> simp_all

theorem Swaps.all (h : Swaps U D) (hz : centered U) (hn : 3 ≤ Fintype.card X)
    (hu : ∀ i, U i i = 0) (s t : Finset X) : |rect U s t| ≤ 400 * D * bill #s #t := by
  have he (a b) (ha : a ⊆ s) (hb : b ⊆ t) (hd : Disjoint a b) :
      |rect U a b| ≤ 100 * D * bill #s #t :=
    (h.long hz hn hd).trans (mul_le_mul_of_nonneg_left (bill_le (card_le_card ha)
      (card_le_card hb)) (mul_nonneg (by norm_num) h.nonneg))
  rw [← recover hu]
  apply avg_abs; intro b
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ := he (s ∩ b) (t \ b) inter_subset_left sdiff_subset (disjoint_sdiff.mono_left inter_subset_right)
  have h₂ := he (s \ b) (t ∩ b) sdiff_subset inter_subset_left (disjoint_sdiff.mono_left inter_subset_right).symm
  linarith only [(abs_add_le ..).trans (add_le_add h₁ h₂)]

end ConvexReports.Approx.Arrange
