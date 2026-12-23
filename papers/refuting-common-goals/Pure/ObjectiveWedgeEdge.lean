import Pure.ObjectiveSlice

/-! Three flags at most in a terminal cell: remove the two extreme
slopes of the hole, then every slope sees the same small diameter. -/
namespace ObjectiveTransport.Triple.CPZProof.Slice
open Finset
noncomputable section

private theorem clique {S : Finset F} {δ h : ℝ} (hw : Wedge S δ h)
    (T : Finset F) (sub : T ⊆ S) (close : ∀ p ∈ T, ∀ q ∈ T, |offset p q| < δ) : T.card ≤ 3 := by
  obtain ⟨g,H,W⟩ := hw
  by_cases ne : T.Nonempty
  · obtain ⟨a,ha,lo⟩ := exists_min_image T g ne
    obtain ⟨b,hb,hi⟩ := exists_max_image T g ne
    have small : (T \ {a,b}).card ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      obtain ⟨pt,pe⟩ := mem_sdiff.mp hp; obtain ⟨qt,qe⟩ := mem_sdiff.mp hq
      simp only [mem_insert,mem_singleton,not_or] at pe qe
      by_contra diff
      let V (i : F) := q.x 0-p.x 0+g i*(q.x 1-p.x 1)
      have bnd (i) (it : i ∈ T) (ip : p ≠ i) (iq : q ≠ i) : |H p*V i| ≤ 1/2 := by
        obtain ⟨_,l,_,w⟩ := W i (sub it)
        have x := abs_lt.mp (w p (sub pt) ip.symm (close i it p pt))
        have y := abs_lt.mp (w q (sub qt) iq.symm (close i it q qt))
        have r : |H i * V i| ≤ 1/4 := by unfold V; exact abs_le.mpr ⟨by linarith,by linarith⟩
        rw [abs_mul] at r ⊢
        linarith [mul_le_mul_of_nonneg_right (show |H p| ≤ 2*|H i| by linarith [(W p (sub pt)).2.2.1]) (abs_nonneg (V i))]
      have ca := abs_le.mp (bnd a ha pe.1 qe.1); have cb := abs_le.mp (bnd b hb pe.2 qe.2)
      have cmp : |H p * V p| ≤ 1/2 := by
        unfold V at *
        rcases le_total 0 (H p*(q.x 1-p.x 1)) with l|l
        · have t := mul_le_mul_of_nonneg_right (lo p pt) l
          have s := mul_le_mul_of_nonneg_right (hi p pt) l
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        · have t := mul_le_mul_of_nonpos_right (lo p pt) l
          have s := mul_le_mul_of_nonpos_right (hi p pt) l
          exact abs_le.mpr ⟨by linarith,by linarith⟩
      have bad : |1+H p * V p| < 1/8 := (W p (sub pt)).2.2.2 q (sub qt) diff (close p pt q qt)
      linarith [(abs_le.mp cmp).1,(abs_lt.mp bad).2]
    have aux := card_le_card (show T ⊆ (T \ {a,b}) ∪ {a,b} by intro p hp; by_cases e : p ∈ ({a,b} : Finset F); exact mem_union_right _ e; exact mem_union_left _ (mem_sdiff.mpr ⟨hp,e⟩))
    have := aux.trans (card_union_le ..)
    have r := card_insert_le a ({b} : Finset F); rw [card_singleton] at r; omega
  · simp [not_nonempty_iff_eq_empty.mp ne]

theorem Wedge.edge : ∃ C : ℝ, 1 ≤ C ∧ ∀ S δ h, Wedge S δ h → ∀ u w : ℝ,
    0 < u → 0 < w → u*w=δ → ∀ o : F, (count S u (u*w) w o : ℝ) ≤ C := by
  refine ⟨3*(30^5 * 2^2 * 2 * 1^2),by norm_num,?_⟩
  rintro S _ h W u w hu hw rfl o
  have r : Radius (u/2) (u*w/2) w := ⟨by positivity,by positivity,hw,by linarith⟩
  have R : Radius u (u*w) w := ⟨hu,by positivity,hw,le_rfl⟩
  have cap (p : F) (_ : p ∈ S) : (degree S (label (u/2) (u*w/2) w) p:ℝ) ≤ 3 := by
    suffices degree S (label (u/2) (u*w/2) w) p ≤ 3 by exact_mod_cast this
    apply clique W _ (filter_subset _ _)
    intro i hi j hj
    have x := one_cell r ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    exact x.2.1.trans_lt (by linarith [mul_pos hu hw])
  have t := mass_fiber r R (by linarith) (by linarith [mul_pos hu hw]) le_rfl (by norm_num) cap
  rw [div_div_eq_mul_div,div_div_eq_mul_div (u*w),mul_div_cancel_left₀ _ hu.ne',mul_div_cancel_left₀ _ (mul_pos hu hw).ne',div_self hw.ne'] at t
  exact (count_le S _ _ _ o).trans t

#print axioms Wedge.edge
end
end ObjectiveTransport.Triple.CPZProof.Slice
