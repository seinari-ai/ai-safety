import Pure.ObjectiveSliceField
import Pure.ObjectiveJoint

/-! Each fixed displacement of the slope/intercept grid costs at most
twice the number of neighbouring pairs. Charge to the larger endpoint fiber.
This avoids replacing a sum of degrees by a maximum. -/
namespace ObjectiveTransport.Triple.CPZProof.Slice
open Finset Real HL
noncomputable section
open scoped Classical

def pairs (B : Finset F) (s z : F → ℝ) (w : ℝ) :=
  ∑ p ∈ B, ∑ q ∈ B, if |s p-s q| ≤ 100*w ∧ |z p-z q| ≤ 100*w then (1:ℝ) else 0

lemma pairs_nn (B : Finset F) (s z : F → ℝ) (w : ℝ) : 0 ≤ pairs B s z w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

private lemma shift {X A : Type} [AddCommGroup A] [DecidableEq A] (B : Finset X) (g : X → A) (a : A) :
    ((B ×ˢ B).filter (fun p => g p.1 - g p.2 = a)).card ≤ 2*∑ p ∈ B, degree B g p := by
  let H (p q : X) := g p - g q = a
  have bd (p : X) (u : X → Prop) [DecidablePred u]
      (same : ∀ q, u q → ∀ r, u r → g q = g r)
      (le : ∀ q, u q → degree B g q ≤ degree B g p) : (B.filter u).card ≤ degree B g p := by
    by_cases ne : (B.filter u).Nonempty
    · obtain ⟨q,hq⟩ := ne; have h := (mem_filter.mp hq).2
      apply le_trans _ (le q h); apply card_le_card
      intro r hr; exact mem_filter.mpr ⟨(mem_filter.mp hr).1,same _ (mem_filter.mp hr).2 _ h⟩
    · simp [not_nonempty_iff_eq_empty.mp ne]
  rw [← Nat.cast_id ((B ×ˢ B).filter (fun p => g p.1 - g p.2 = a)).card,← sum_boole,sum_product,two_mul]
  let cost (p q : X) := if H p q ∧ degree B g q ≤ degree B g p then 1 else 0
  let fee (p q : X) := if H p q ∧ degree B g p ≤ degree B g q then 1 else 0
  apply le_trans (b := ∑ p ∈ B, ∑ q ∈ B, (cost p q + fee p q))
  · refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
    change (if H p q then 1 else 0) ≤ _
    unfold cost fee; split_ifs <;> grind
  simp only [sum_add_distrib]; rw [sum_comm (f := fee)]
  apply add_le_add
  · refine sum_le_sum fun p _ => ?_; unfold cost; rw [sum_boole,Nat.cast_id]
    exact bd p _ (fun q h r k => sub_right_inj.mp (h.1.trans k.1.symm)) (fun _ h => h.2)
  · refine sum_le_sum fun q _ => ?_; unfold fee; rw [sum_boole,Nat.cast_id]
    exact bd q _ (fun p h r k => sub_left_inj.mp (h.1.trans k.1.symm)) (fun _ h => h.2)

variable {B : Finset F} {s z f : F → ℝ} {w R : ℝ}

theorem pair_ball {A : Finset (F × F)} (hw : 0 < w) (wr : w ≤ R) (sub : A ⊆ B ×ˢ B)
    (close : ∀ a ∈ A, |s a.1 - s a.2| ≤ 16*R ∧ |z a.1-z a.2| ≤ 16*R) :
    (A.card:ℝ) ≤ 2*pairs B s z w * (30*(R/w))^2 := by
  let g (p : F) := (cell (16*w) (s p),cell (16*w) (z p))
  let D := bins (16*R) (16*w)
  let h := fun a : F × F => g a.1 - g a.2
  have maps (a) (ha : a ∈ A) : h a ∈ D ×ˢ D := mem_product.mpr
    ⟨bins_mem (by positivity) (by linarith [(close a ha).1]),bins_mem (by positivity) (by linarith [(close a ha).2])⟩
  have b := card_le_mul_card_image_of_maps_to maps (2*∑ p ∈ B, degree B g p) (fun a _ =>
    (card_le_card (filter_subset_filter _ sub)).trans (shift B g a))
  have dp : ((∑ p ∈ B, degree B g p : ℕ):ℝ) ≤ pairs B s z w := by
    rw [Nat.cast_sum]; apply sum_le_sum; intro p _
    rw [degree,← sum_boole]; refine sum_le_sum fun q _ => ?_
    by_cases eq : g q = g p
    · have t := cell_close (by positivity : 0 < 16*w) (congrArg Prod.fst eq : cell (16*w) (s q) = cell (16*w) (s p))
      have u := cell_close (by positivity : 0 < 16*w) (congrArg Prod.snd eq : cell (16*w) (z q) = cell (16*w) (z p))
      rw [if_pos eq,if_pos (And.intro (by linarith) (by linarith))]
    · rw [if_neg eq]; split <;> norm_num
  have c := bins_size (by positivity : 0 < 16*w) (by linarith : 16*w ≤ 16*R)
  rw [mul_div_mul_left _ _ (by norm_num : (16:ℝ) ≠ 0)] at c
  rw [card_product,← sq] at b
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr b)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul (mul_le_mul_of_nonneg_left dp (by norm_num)) (pow_le_pow_left₀ (Nat.cast_nonneg _) c 2)
    (by positivity) (mul_nonneg (by norm_num) (pairs_nn ..))

def distance (s z f : F → ℝ) (w : ℝ) (a : F × F) :=
  max ‖(beam s z f w a.1).c-(beam s z f w a.2).c‖ (|z a.1-z a.2|/16)

private lemma slope_close (p q : F) (s z f : F → ℝ) (w : ℝ) :
    |s p-s q| ≤ 2*‖(beam s z f w p).c-(beam s z f w q).c‖ := by
  have t := norm_le_pi_norm ((beam s z f w p).c-(beam s z f w q).c) 0
  rw [Pi.sub_apply,Real.norm_eq_abs] at t
  change |s p/2-s q/2| ≤ _ at t
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at t; linarith

theorem pair_sum : ∃ C : ℝ, 0 < C ∧ ∀ (B : Finset F) (s z f : F → ℝ) (w : ℝ),
    (∀ p ∈ B, |s p| ≤ 1 ∧ |z p| ≤ 4 ∧ |f p| ≤ 1) → 0 < w → w ≤ 1 →
    (∑ a ∈ B ×ˢ B, (w / max w (distance s z f w a))^2) ≤ C*(1+|log w|)*pairs B s z w := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(2+(log 2)⁻¹)*7200,by positivity,fun B s z f w hu hw hw1 => ?_⟩
  have nn := pairs_nn B s z w
  apply dyadic_shells hw hw1 _ _ 2 (fun _ => 7200*pairs B s z w)
  · intro j A sub small
    let R := 2^(j+1)*w
    have wr : w ≤ R := le_mul_of_one_le_left hw.le (one_le_pow₀ (by norm_num))
    have c := pair_ball (s := s) (z := z) hw wr sub (by
      intro a ha; obtain ⟨l,r⟩ := max_le_iff.mp (small a ha)
      exact ⟨by unfold R; linarith [slope_close a.1 a.2 s z f w],by unfold R; linarith⟩)
    apply (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq
    unfold R; rw [mul_div_cancel_right₀ _ hw.ne',pow_succ]; field_simp; ring
  · intro N hn; rw [sum_const,nsmul_eq_mul,card_range]
    exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring)
  · rintro ⟨p,q⟩ h; obtain ⟨hp,hq⟩ := mem_product.mp h
    apply max_le
    · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
      intro i; rw [Pi.sub_apply,Real.norm_eq_abs]
      exact (abs_sub ..).trans (by linarith [(beam_unit hw hw1 (hu p hp)).2.2 i,(beam_unit hw hw1 (hu q hq)).2.2 i])
    · change |z p-z q|/16 ≤ 2; linarith [abs_sub (z p) (z q),(hu p hp).2.1,(hu q hq).2.1]

private lemma intercept_close (p q : F) (s z f : F → ℝ) (w : ℝ) (v : Space 2)
    (h : tube (beam s z f w p) (w/4) v ∧ |v.2-line (beam s z f w q) v.1| ≤ w/4) :
    |z p-z q|/16 ≤ max w ‖(beam s z f w p).c-(beam s z f w q).c‖ := by
  let a := beam s z f w p; let b := beam s z f w q
  have bd := pairing_le (x := a.c-b.c) (c := v.1)
    (fun i => by simpa using norm_le_pi_norm (a.c-b.c) i : ∀ i, |(a.c-b.c) i| ≤ ‖a.c-b.c‖)
    (fun i => by simpa using (norm_le_pi_norm v.1 i).trans h.1.1 : ∀ i, |v.1 i| ≤ 3)
  have eq : z p-z q = 4*((v.2-line b v.1)-(v.2-line a v.1) - pairing (a.c-b.c) v.1) := by
    simp only [line,pairing_sub_left,show a.x = 0 from rfl,show b.x = 0 from rfl,sub_zero,
      show a.y = z p/4 from rfl,show b.y = z q/4 from rfl]; ring
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have u := (abs_sub ..).trans (add_le_add h.2 h.1.2)
  have j := (abs_sub ..).trans (add_le_add u bd)
  change 4*|(v.2-line b v.1)-(v.2-line a v.1) - pairing (a.c-b.c) v.1|/16 ≤ max w ‖a.c-b.c‖
  change |(v.2-line b v.1)-(v.2-line a v.1) - pairing (a.c-b.c) v.1| ≤ _ at j
  linarith [norm_nonneg (a.c-b.c),le_max_left w ‖a.c-b.c‖,le_max_right w ‖a.c-b.c‖]

open MeasureTheory Set Metric

theorem joint_beam (s z f : F → ℝ) (p q : F) (hw : 0 < w) :
    (∫ v, joint (beam s z f w p) (beam s z f w q) (w/4) v) ≤
      (w / max w (distance s z f w (p,q)))^2 * (w/2 * volume.real (closedBall (0 : Chart 2) 3)) := by
  let a := beam s z f w p; let b := beam s z f w q
  let c := (w / max w (distance s z f w (p,q)))^2
  have hi : Integrable ({v | tube a (w/4) v}.indicator (fun _ => c)) := by
    apply (integrable_indicator_iff (tube_meas ..)).mpr
    refine integrableOn_const ?_; rw [tube_volume]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_closedBall ..).measure_ne_top
  apply (integral_mono (joint_int a b (w/4)) hi ?_).trans_eq
  · rw [integral_indicator_const _ (tube_meas ..),smul_eq_mul,Measure.real,tube_volume,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),show 2*(w/4) = w/2 by ring,mul_comm]; rfl
  intro v; unfold joint
  split
  · rename_i h
    rw [indicator_of_mem (show v ∈ {v | tube a (w/4) v} from h.1)]
    apply pow_le_pow_left₀ (by positivity)
    have j := intercept_close p q s z f w v h
    have eq : max w (distance s z f w (p,q)) = max w ‖a.c-b.c‖ := by
      unfold distance; rw [← max_assoc,max_eq_left j]
    rw [eq,div_le_div_iff₀ (by positivity) (by positivity)]
    have l : max w ‖a.c-b.c‖ ≤ 4*max (w/4) ‖a.c-b.c‖ := max_le
      (by linarith [le_max_left (w/4) ‖a.c-b.c‖])
      (by linarith [le_max_right (w/4) ‖a.c-b.c‖,norm_nonneg (a.c-b.c)])
    linarith [mul_le_mul_of_nonneg_left l hw.le]
  · exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

#print axioms joint_beam
#print axioms pair_sum
end
end ObjectiveTransport.Triple.CPZProof.Slice
