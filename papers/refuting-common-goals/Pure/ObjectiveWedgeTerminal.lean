import Pure.ObjectiveWedgeZoom
import Pure.ObjectiveInitial

namespace ObjectiveTransport.Triple.CPZProof.Slice
open Finset Real
noncomputable section

theorem estimate (term : TerminalBound) : ∃ C : ℝ, ∃ k : ℕ, 0 < C ∧
    ∀ {S : Finset F} {h u w d l P L : ℝ}, Wedge S (d*(u*w)) h → 0 < u → 0 < w → 0 < d →
      32*d < l → l ≤ 1 → 2 ≤ u*h*l → 0 ≤ P → P ≤ L → mass S u (u*w) w ≤ L →
      (∀ r, d ≤ r → r ≤ l → MP S u w r ≤ P*r^2) → (∀ r, d ≤ r → r ≤ 1 → ML S u w r ≤ L*r^2) →
      ∀ o : F, let B := (S.filter (box u (u*w) w o)).image (zoom o u w)
               (∑ p ∈ B, ((B.filter (fun q => |offset p q| < d)).card:ℝ))^2 ≤
                 C*(1+|log d|)^k*d^2*(mass S u (u*w) w)^2*P*L := by
  obtain ⟨C,k,hc,T⟩ := term
  refine ⟨C,k,hc,?_⟩
  intro S h u w d l P L wedge hu hw hd hl ll hh hP pl ml cp cl o B
  have card : (B.card:ℝ) ≤ mass S u (u*w) w :=
    (Nat.cast_le.mpr card_image_le).trans (count_le S _ _ _ o)
  have lift (a b c : ℝ) : mass B a b c ≤ mass S (a*u) (b*(u*w)) (c*w) := by
    obtain ⟨p,t⟩ := attained B a b c; rw [t]; exact zoom_count hu hw o (filter_subset ..) _ _ _ p
  have W := wedge.zoomed hu hw o
  rw [mul_div_cancel_right₀ _ (mul_pos hu hw).ne'] at W
  refine (T B d l P L ?_ hd hl ll hP pl (card.trans ml) ?_ ?_ (W.leak (by linarith) hh)).trans ?_
  · intro p hp; obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simp only [Flag.unit,zoom,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,← div_eq_inv_mul,abs_div,
      abs_of_pos hu,abs_of_pos hw,abs_of_pos (mul_pos hu hw),div_le_iff₀ hu,div_le_iff₀ hw,
      div_le_iff₀ (mul_pos hu hw),one_mul]
    exact (mem_filter.mp hq).2
  · intro r a b; exact (lift r r 1).trans (by rw [one_mul]; exact cp r a b)
  · intro r a b; exact (lift 1 r r).trans (by rw [one_mul]; exact cl r a b)
  · have := hP.trans pl; gcongr

#print axioms estimate
end
end ObjectiveTransport.Triple.CPZProof.Slice
