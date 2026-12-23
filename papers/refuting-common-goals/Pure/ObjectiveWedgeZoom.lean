import Pure.ObjectiveSmallWedge
import Pure.ObjectiveZoom

namespace ObjectiveTransport.Triple.CPZProof.Slice
open Finset Real
noncomputable section
variable {S T : Finset F} {δ h u w : ℝ}

private theorem scale_wedge (v : Wedge S δ h) (sub : T ⊆ S) (hu : 0 < u) (hw : 0 < w) (o : F) :
    Wedge (T.image (zoom o u w)) (δ/(u*w)) (h*u) := by
  obtain ⟨g,H,rule⟩ := v
  let i := unzoom o u w
  have inv (p : F) : i (zoom o u w p) = p := zoom_inj hu hw o (zoom_onto hu hw o _)
  refine ⟨g ∘ i,fun q => H (i q)*u,?_⟩
  intro p hp
  obtain ⟨p,ps,rfl⟩ := mem_image.mp hp
  obtain ⟨a,b,c,d⟩ := rule p (sub ps)
  simp only [Function.comp_apply,inv,abs_mul,abs_of_pos hu]
  refine ⟨a,by gcongr,by rw [← mul_assoc]; gcongr,?_⟩
  intro q hq ne e
  obtain ⟨q,qs,rfl⟩ := mem_image.mp hq
  rw [zoom_dist hu hw,abs_div,abs_of_pos (mul_pos hu hw),div_lt_div_iff_of_pos_right (mul_pos hu hw)] at e
  convert d q (sub qs) (fun eq => ne (congrArg _ eq)) e using 3
  simp only [zoom,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]; field_simp; ring

theorem Wedge.zoomed (W : Wedge S δ h) (hu : 0 < u) (hw : 0 < w) (o : F) :
    Wedge ((S.filter (box u (u*w) w o)).image (zoom o u w)) (δ/(u*w)) (u*h) := by
  rw [mul_comm u h]; exact scale_wedge W (filter_subset ..) hu hw o

theorem Wedge.force {d : ℝ} (hd : 2 < d) : ∃ η A : ℝ, 0 < η ∧ ∀ (S : Finset F) (R u w h : ℝ), A ≤ R → 0 < u → 0 < w → 0 < h → Wedge S (rad R 1*(u*w)) h → Real.exp (d*R) ≤ mass S u (u*w) w → Real.exp (η*R) < u*h := by
  obtain ⟨η,A,e,f⟩ := small_wedge hd
  refine ⟨η,A,e,?_⟩
  intro S R u w h ar hu hw hh v m
  obtain ⟨o,eq⟩ := attained S u (u*w) w
  let T := (S.filter (box u (u*w) w o)).image (zoom o u w)
  have z := v.zoomed hu hw o
  rw [mul_div_cancel_right₀ _ (mul_pos hu hw).ne'] at z
  have sz : exp (d*R) ≤ (T.card:ℝ) := by unfold T; rw [card_image_of_injective _ (zoom_inj hu hw o)]; rwa [eq] at m
  have pos := (exp_pos _).trans_le sz
  refine lt_of_not_ge (f T R (u*h) (card_pos.mp (Nat.cast_pos.mp pos)) ?_ ar (by rwa [← exp_le_exp,exp_log pos]) (by positivity) z)
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  have b := (mem_filter.mp hq).2
  simp only [Flag.unit,zoom,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,← div_eq_inv_mul,abs_div,abs_of_pos hu,abs_of_pos hw,abs_of_pos (mul_pos hu hw),div_le_iff₀ hu,div_le_iff₀ hw,div_le_iff₀ (mul_pos hu hw),one_mul]
  exact b

theorem Wedge.leak {l : ℝ} (W : Wedge S δ h) (hl : 0 ≤ l) (hh : 2 ≤ h*l) : Leak S δ l := by
  obtain ⟨g,H,v⟩ := W
  refine ⟨g,fun p hp => ⟨(v p hp).1,?_⟩⟩
  intro q hq e
  by_cases eq : p = q
  · simpa [eq] using hl
  obtain ⟨_,a,_,b⟩ := v p hp
  have t := abs_lt.mp (b q hq eq e)
  by_contra! bad
  have pos : 0 < h := pos_of_mul_pos_left (by linarith : 0 < h*l) hl
  have k := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos a bad hl (pos.trans_le a)
  rw [← abs_mul] at k
  exact (not_lt_of_ge (abs_le.mpr ⟨by linarith [t.1],by linarith [t.2]⟩)) (hh.trans_lt k)
end
end ObjectiveTransport.Triple.CPZProof.Slice
