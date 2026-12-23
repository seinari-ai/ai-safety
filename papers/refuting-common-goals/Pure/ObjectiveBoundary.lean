import Pure.ObjectiveMass
import Pure.ObjectiveShells
import Pure.ObjectiveStrip

/-! A tube crossing a fixed point needs no intercept bin.  In a slope
ball of radius R, the m-dimensional slope code has at most (30 R/w)^m
values. Each fiber lies in one line box centered above the fixed point. -/
namespace ObjectiveTransport.Triple.CPZProof.HL
open Finset Real
noncomputable section
variable {m : ℕ} [NeZero m] {S T : Finset (Flag m)} {w L R : ℝ}

private theorem slope_ball (unit : ∀ p ∈ S, p.unit) (hw : 0 < w) (hr : w ≤ R)
    (cap : ∀ p : Flag m, (count S 4 (4*w) w p : ℝ) ≤ L)
    (p : Flag m) (x : Fin m → ℝ) (y : ℝ) (hx : ‖x‖ ≤ 3)
    (near : ∀ q ∈ T, q ∈ S ∧ |y - line q x| ≤ w ∧ ‖p.c-q.c‖ ≤ R) :
    (T.card : ℝ) ≤ L * (30*(R/w))^m := by
  let g (q : Flag m) := cell w ∘ q.c - cell w ∘ p.c
  have maps (q) (hq : q ∈ T) : g q ∈ binsVec m R w := by
    refine Fintype.mem_piFinset.mpr fun i => bins_mem (x := q.c i) (y := p.c i) hw ?_
    rw [abs_sub_comm]
    have l := (norm_le_pi_norm (p.c-q.c) i).trans (near q hq).2.2
    rw [Pi.sub_apply,Real.norm_eq_abs] at l; linarith
  have fiber (a : Fin m → ℤ) : ((T.filter (fun q => g q = a)).card:ℝ) ≤ L := by
    let c (i) := (a i + (cell w (p.c i) : ℝ)) * w / 4
    apply le_trans _ (cap ⟨x,y,c⟩); apply Nat.cast_le.mpr; apply card_le_card
    intro q hq; obtain ⟨t,eq⟩ := mem_filter.mp hq
    obtain ⟨s,dy,_⟩ := near q t
    have dc (i) : |q.c i-c i| ≤ w/4 := by
      have h : cell w (q.c i)-cell w (p.c i) = a i := congrFun eq i
      have e : c i = snap w (q.c i) := by unfold c snap; rw [← h]; push_cast; ring
      rw [e]; obtain ⟨l,u⟩ := quant hw (q.c i); exact abs_le.mpr ⟨by linarith,by linarith⟩
    have dx (i) : |q.x i-x i| ≤ 4 := by
      have t := (norm_le_pi_norm x i).trans hx; rw [Real.norm_eq_abs] at t
      linarith [abs_sub (q.x i) (x i),(unit q s).1 i]
    refine mem_filter.mpr ⟨s,dx,?_,fun i => show |q.c i-c i| ≤ w by linarith [dc i]⟩
    rw [show offset ⟨x,y,c⟩ q = -(y - line q x) + pairing (q.c-c) (q.x-x) by
      simp only [offset,line,pairing_sub_left,pairing_sub_right]; ring]
    apply (abs_add_le ..).trans; rw [abs_neg]
    linarith [pairing_le (x := q.c-c) (c := q.x-x) dc dx]
  have nl := (Nat.cast_nonneg _).trans (cap p)
  have l := card_le_mul_card_image_of_maps_to maps ⌊L⌋₊ (fun a _ => Nat.le_floor (fiber a))
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr l)
  simp only [binsVec,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul (Nat.floor_le nl) (pow_le_pow_left₀ (Nat.cast_nonneg _) (bins_size hw hr) m) (by positivity) nl

/- Local power-law estimates on slope balls summed against a truncated
inverse power. The scale loss is encoded in the arbitrary shell cost B. -/
omit [NeZero m] in
private theorem slope_shells (unit : ∀ p ∈ S, p.unit) (hw : 0 < w) (hw1 : w ≤ 1)
    (p : Flag m) (hp : p ∈ S) (sub : T ⊆ S) (d : ℕ) (B : ℕ → ℝ) (C : ℝ)
    (localBound : ∀ (j : ℕ) (A : Finset (Flag m)), A ⊆ T → (∀ q ∈ A, ‖p.c-q.c‖ ≤ 2^(j+1)*w) →
      (A.card:ℝ)*(((2:ℝ)^j)⁻¹^d) ≤ B j)
    (tot : ∀ N : ℕ, (N:ℝ) ≤ (2+(log 2)⁻¹)*(1+|log w|) → ∑ j ∈ range N, B j ≤ C) :
    (∑ q ∈ T, (w / max w ‖p.c-q.c‖)^d) ≤ C := by
  have hi (q) (hq : q ∈ T) : ‖p.c-q.c‖ ≤ 2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro i; rw [Pi.sub_apply,Real.norm_eq_abs]
    linarith [abs_sub (p.c i) (q.c i),(unit p hp).2.2 i,(unit q (sub hq)).2.2 i]
  exact dyadic_shells (T := T) hw hw1 (fun q : Flag m => ‖p.c-q.c‖) hi d B C localBound tot

/-- Each dyadic shell costs at most 60^m line boxes after weighting. -/
theorem boundaryCount (m : ℕ) [NeZero m] : ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Flag m)) (w L : ℝ),
    (∀ p ∈ S, p.unit) → 0 < w → w ≤ 1 → (∀ p : Flag m, (count S 4 (4*w) w p : ℝ) ≤ L) →
    ∀ p ∈ S, ∀ (x : Fin m → ℝ) (y : ℝ), ‖x‖ ≤ 3 →
      (∑ q ∈ S, if |y - line q x| ≤ w then (w / max w ‖p.c-q.c‖)^m else 0) ≤ C*(1+|log w|)*L := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(2 + (log 2)⁻¹)*60^m,by positivity,fun S w L unit hw hw1 cap p hp x y hx => ?_⟩
  let T := S.filter fun q => |y - line q x| ≤ w
  rw [← sum_filter]
  apply slope_shells unit hw hw1 p hp (T := T) (filter_subset _ _) m (fun _ => L*60^m)
  · intro j A at' near
    let R : ℝ := 2^(j+1)*w
    have wr : w ≤ R := le_mul_of_one_le_left hw.le (one_le_pow₀ (by norm_num))
    have c := slope_ball (T := A) unit hw wr cap p x y hx (fun q hq => by
      obtain ⟨s,h⟩ := mem_filter.mp (at' hq); exact ⟨s,h,near q hq⟩)
    apply (mul_le_mul_of_nonneg_right c (by positivity)).trans; apply le_of_eq
    rw [mul_assoc,← mul_pow]; congr 2; unfold R; rw [mul_div_cancel_right₀ _ hw.ne',pow_succ]; field_simp; ring
  · intro N nb; rw [sum_const,nsmul_eq_mul,card_range]
    have nl := (Nat.cast_nonneg _).trans (cap p)
    exact (mul_le_mul_of_nonneg_right nb (by positivity)).trans (le_of_eq (by ring))

/-- If the offset window also dilates with distance, the extra intercept bins
cost one dimension. Power m+2 makes the remaining dyadic series summable. -/
theorem coneCount (m : ℕ) [NeZero m] : ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Flag m)) (w L : ℝ),
    (∀ p ∈ S, p.unit) → 0 < w → w ≤ 1 → (∀ p : Flag m, (count S 4 (4*w) w p : ℝ) ≤ L) →
    ∀ p ∈ S, (∑ q ∈ S, if |offset p q| ≤ 10*max w ‖p.c-q.c‖ then
      (w / max w ‖p.c-q.c‖)^(m+2) else 0) ≤ C*L := by
  let K : ℝ := 30^(2*m+1)*5*2^m
  have pk : 0 < K := by unfold K; positivity
  refine ⟨2*K,by positivity,fun S w L unit hw hw1 cap p hp => ?_⟩
  have ml : mass S 4 (4*w) w ≤ L := by obtain ⟨o,h⟩ := attained S 4 (4*w) w; rw [h]; exact cap o
  have nl := (mass_nonneg ..).trans ml
  let T := S.filter fun q => |offset p q| ≤ 10*max w ‖p.c-q.c‖
  rw [← sum_filter]
  apply slope_shells unit hw hw1 p hp (T := T) (filter_subset _ _) (m+2) (fun j => K*L*((2:ℝ)^j)⁻¹)
  · intro j A sub near
    let R : ℝ := 2^(j+1)*w
    have wr : w ≤ R := le_mul_of_one_le_left hw.le (one_le_pow₀ (by norm_num))
    have h : (A.card:ℝ) ≤ mass S 4 (10*R) R := by
      apply le_trans _ (count_le S _ _ _ p); apply Nat.cast_le.mpr; apply card_le_card
      intro q hq; obtain ⟨s,dy⟩ := mem_filter.mp (sub hq)
      refine mem_filter.mpr ⟨s,fun i => ?_,dy.trans (mul_le_mul_of_nonneg_left (max_le wr (near q hq)) (by norm_num)),fun i => ?_⟩
      · linarith [abs_sub (q.x i) (p.x i),(unit q s).1 i,(unit p hp).1 i]
      · have a := (norm_le_pi_norm (p.c-q.c) i).trans (near q hq)
        rw [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm] at a; exact a
    have r : Radius 4 (4*w) w := ⟨by norm_num,by positivity,hw,le_rfl⟩
    have b : Radius 4 (10*R) R := ⟨by norm_num,by linarith,by linarith,by linarith⟩
    have g := mass_grow S r b le_rfl (by linarith) wr
    have n := hw.trans_le wr
    apply (mul_le_mul_of_nonneg_right (h.trans (g.trans (mul_le_mul_of_nonneg_right ml (by positivity)))) (by positivity)).trans
    apply le_of_eq
    rw [div_self (by norm_num : (4:ℝ) ≠ 0),one_pow,mul_one,show 10*R/(4*w) = 5*2^j by unfold R; rw [pow_succ]; field_simp; ring,
      show R/w = 2^j*2 by unfold R; rw [mul_div_cancel_right₀ _ hw.ne',pow_succ],mul_pow,inv_pow,pow_add ((2:ℝ)^j) m 2]
    unfold K; field_simp
  · intro N hN; clear hN
    rw [← mul_sum]
    have h : (∑ j ∈ range N, ((2:ℝ)^j)⁻¹) + 2*((2:ℝ)^N)⁻¹ = 2 := by
      induction N with
      | zero => norm_num
      | succ n ih => rw [sum_range_succ,pow_succ,mul_inv]; linarith
    have t : (∑ j ∈ range N, ((2:ℝ)^j)⁻¹) ≤ 2 := by linarith [show 0 ≤ ((2:ℝ)^N)⁻¹ by positivity]
    exact (mul_le_mul_of_nonneg_left t (by positivity)).trans (le_of_eq (by ring))

#print axioms boundaryCount
#print axioms coneCount
end
end ObjectiveTransport.Triple.CPZProof.HL
