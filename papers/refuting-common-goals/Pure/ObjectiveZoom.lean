import Pure.ObjectiveOverlap

/-! A phase rectangle rescales exactly, including all transverse offsets.
Uniformity on the original set is enough: restrict the pivots to the
inner quarter and keep all their neighbours in the full rectangle. -/
namespace ObjectiveTransport.Triple.CPZProof
open Finset
noncomputable section
variable {k : ℕ}
variable {u v w a δ H : ℝ} {p q o : Flag k} {S T : Finset (Flag k)}

def zoom (o : Flag k) (u w : ℝ) (p : Flag k) : Flag k :=
  ⟨u⁻¹ • (p.x-o.x),offset o p/(u*w),w⁻¹ • (p.c-o.c)⟩

def unzoom (o : Flag k) (u w : ℝ) (p : Flag k) : Flag k :=
  ⟨o.x+u • p.x,o.y+pairing o.c (u • p.x)+u*w*p.y,o.c+w • p.c⟩

theorem zoom_inj (hu : 0 < u) (hw : 0 < w) (o : Flag k) : Function.Injective (zoom o u w) := by
  apply Function.LeftInverse.injective (g := unzoom o u w)
  rintro ⟨x,y,c⟩; simp only [zoom,unzoom,offset,Flag.mk.injEq,smul_inv_smul₀ hu.ne',smul_inv_smul₀ hw.ne',add_sub_cancel]; split_ands <;> first | trivial | (field_simp; ring)

theorem zoom_onto (hu : 0 < u) (hw : 0 < w) (o p : Flag k) : zoom o u w (unzoom o u w p) = p := by
  cases p; simp only [zoom,unzoom,offset,Flag.mk.injEq,add_sub_cancel_left,inv_smul_smul₀ hu.ne',inv_smul_smul₀ hw.ne']; split_ands <;> first | trivial | (field_simp; ring)

theorem zoom_dist (_hu : 0 < u) (_hw : 0 < w) (o p q : Flag k) :
    offset (zoom o u w p) (zoom o u w q) = offset p q / (u*w) := by
  have sc (x y : Fin k → ℝ) : pairing (w⁻¹ • x) (u⁻¹ • y) = pairing x y/(u*w) := by
    unfold pairing; simp only [Pi.smul_apply,smul_eq_mul]
    simp_rw [show ∀ i, w⁻¹*x i*(u⁻¹*y i) = (x i*y i)/(u*w) from fun i => by ring]
    simp only [div_eq_mul_inv,← sum_mul]; ring
  unfold zoom; rw [offset]; dsimp only
  rw [← smul_sub,sub_sub_sub_cancel_right,sc]
  simp only [offset,pairing_sub_left,pairing_sub_right]; ring

theorem zoom_count (hu : 0 < u) (hw : 0 < w) (o : Flag k) (sub : T ⊆ S) (a b c : ℝ) (p : Flag k) :
    (count (T.image (zoom o u w)) a b c p:ℝ) ≤ mass S (a*u) (b*(u*w)) (c*w) := by
  let l := unzoom o u w p
  apply le_trans _ (count_le S _ _ _ l); apply Nat.cast_le.mpr
  apply le_trans _ (card_image_le (f := zoom o u w) (s := S.filter (box (a*u) (b*(u*w)) (c*w) l)))
  apply card_le_card; intro q hq; obtain ⟨qn,bq⟩ := mem_filter.mp hq
  obtain ⟨q,qt,rfl⟩ := mem_image.mp qn
  refine mem_image.mpr ⟨q,mem_filter.mpr ⟨sub qt,?_⟩,rfl⟩
  have hp : zoom o u w l = p := zoom_onto hu hw o p
  rw [← hp,box,zoom_dist hu hw] at bq
  simp only [zoom,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,← div_eq_inv_mul,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hu,abs_of_pos hw,
    abs_of_pos (mul_pos hu hw),div_le_iff₀ hu,div_le_iff₀ hw,div_le_iff₀ (mul_pos hu hw)] at bq
  exact bq

variable [NeZero k]

theorem grow_scale (S : Finset (Flag k)) (r : Radius u v w) {A B C : ℝ}
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C) (m : A*C ≤ B) :
    mass S (A*u) (B*v) (C*w) ≤ 30^(2*k+1)*A^k*B*C^k*mass S u v w := by
  have x := le_mul_of_one_le_left r.x.le ha
  have y := le_mul_of_one_le_left r.y.le hb
  have z := le_mul_of_one_le_left r.c.le hc
  have R : Radius (A*u) (B*v) (C*w) := ⟨r.x.trans_le x,r.y.trans_le y,r.c.trans_le z,by
    rw [mul_mul_mul_comm]; exact mul_le_mul m r.adm (mul_pos r.x r.c).le (by linarith)⟩
  have t := mass_grow S r R x y z
  rw [mul_div_cancel_right₀ _ r.x.ne',mul_div_cancel_right₀ _ r.y.ne',mul_div_cancel_right₀ _ r.c.ne',mul_comm (mass ..)] at t; exact t

theorem radius_p (hu : 0 < u) (hw : 0 < w) (ha : 0 < a) : Radius (a*u) (a*(u*w)) w :=
  ⟨by positivity,by positivity,hw,by rw [mul_assoc]⟩

theorem radius_l (hu : 0 < u) (hw : 0 < w) (ha : 0 < a) : Radius u (a*(u*w)) (a*w) :=
  ⟨hu,by positivity,by positivity,by rw [mul_left_comm]⟩

theorem zoom_bounds (hu : 0 < u) (hw : 0 < w) (o : Flag k) (sub : T ⊆ S) (ha : 0 < a) (p : Flag k) :
    (count (T.image (zoom o u w)) a (4*a) 4 p:ℝ) ≤ (30^(2*k+1)*4*4^k) * mass S (a*u) (a*(u*w)) w ∧
    (count (T.image (zoom o u w)) 4 (4*a) a p:ℝ) ≤ (30^(2*k+1)*4*4^k) * mass S u (a*(u*w)) (a*w) := by
  constructor
  · apply (zoom_count hu hw o sub a (4*a) 4 p).trans
    have t := grow_scale S (radius_p hu hw ha) (A := 1) (B := 4) (C := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [one_pow,one_mul,mul_one,mul_assoc] at t ⊢; exact t.trans (le_of_eq (by ring))
  · apply (zoom_count hu hw o sub 4 (4*a) a p).trans
    have t := grow_scale S (radius_l hu hw ha) (A := 4) (B := 4) (C := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [one_pow,one_mul,mul_one,mul_assoc] at t ⊢; exact t.trans (le_of_eq (by ring))

theorem inner {m : Flag k} (hu : 0 < u) (hw : 0 < w) (b : box (u/4) (u*w/4) (w/4) m o)
    (s : box (u/128) (u*w/128) (w/128) o p) : box u (u*w) w m p := by
  obtain ⟨x,y,c⟩ := b; obtain ⟨i,j,l⟩ := s
  refine ⟨fun t => by linarith [x t,i t,abs_sub_le (p.x t) (o.x t) (m.x t)],?_,
    fun t => by linarith [c t,l t,abs_sub_le (p.c t) (o.c t) (m.c t)]⟩
  rw [show offset m p = offset m o + offset o p + pairing (o.c-m.c) (p.x-o.x) by
    simp only [offset,pairing_sub_left,pairing_sub_right]; ring]
  apply (abs_add_le _ _).trans
  linarith [abs_add_le (offset m o) (offset o p),pairing_le (x := o.c-m.c) (c := p.x-o.x) c i,mul_pos hu hw]

#print axioms zoom_count
#print axioms zoom_bounds
end
end ObjectiveTransport.Triple.CPZProof
