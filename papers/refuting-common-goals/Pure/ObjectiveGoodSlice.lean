import Pure.ObjectiveMask

/-! Minimize the dual collision energy over a complete grid of azimuths.
All azimuths share the same intercept grid, including empty slices. -/
namespace ObjectiveTransport.Triple.CPZProof.Slice
open Finset Real
noncomputable section

theorem good_slice : ∃ C:ℝ, 0<C ∧ ∀ S : Finset F, ∀ b L : ℝ, (∀ p∈S,p.unit) → 0<b → b≤1 →
    (S.card:ℝ)≤L → (∀ r,b≤r → r≤1 → mass S 1 r r ≤ L*r^2) →
    ∃ a:ℝ, ∃ T:Finset ℝ, |a|≤1/2 ∧ (∀ t∈T, |t|≤3) ∧ (∀ q∈S, sl a b q ∈ T) ∧
    (∑ t∈T, proj S a t b) ≤ C*(1+|log b|)*S.card*L*b := by
  obtain ⟨C,pc,h⟩ := projection
  refine ⟨C,pc,fun S b L unit hb hb1 size massBound => ?_⟩
  let grid (j : ℕ) := -1/2 + j*b
  let N := ⌊1/b⌋₊ + 1
  let A := (range N).image grid
  let T := A.biUnion (fun a => S.image (sl a b))
  have ne : A.Nonempty := ⟨grid 0,mem_image_of_mem _ (mem_range.mpr (Nat.succ_pos _))⟩
  have ra (a) (ha : a ∈ A) : |a| ≤ 1/2 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have v := (le_div_iff₀ hb).mp ((Nat.cast_le.mpr hj').trans (Nat.floor_le (by positivity)))
    unfold grid; rw [abs_le]; constructor <;> linarith [show (0:ℝ) ≤ j*b by positivity]
  have rt (t) (ht : t ∈ T) : |t| ≤ 3 := by
    obtain ⟨a,ha,himg⟩ := mem_biUnion.mp ht; obtain ⟨q,hq,rfl⟩ := mem_image.mp himg
    have z := slab hb a q; have k : |a*q.x 0| ≤ 1/2*1 := by rw [abs_mul]; gcongr; exact ra _ ha; exact (unit q hq).1 0
    have w := (unit q hq).1 1
    rw [abs_le] at z k w ⊢; constructor <;> linarith
  have sa : spaced A b := by
    intro x hx y hy hxy; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    unfold grid at hxy ⊢
    have lt := lt_of_mul_lt_mul_right (lt_of_add_lt_add_left hxy) hb.le
    have ji : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp lt)
    linarith [mul_le_mul_of_nonneg_right ji hb.le]
  have st : spaced T b := by
    intro x hx y hy hxy
    obtain ⟨a,_,hx⟩ := mem_biUnion.mp hx; obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    obtain ⟨c,_,hy⟩ := mem_biUnion.mp hy; obtain ⟨q,_,rfl⟩ := mem_image.mp hy
    unfold sl at hxy ⊢
    have t := Int.add_one_le_of_lt (Int.cast_lt.mp (lt_of_mul_lt_mul_right hxy hb.le))
    have u := (Int.cast_le (R := ℝ)).mpr t; rw [Int.cast_add,Int.cast_one] at u
    linarith [mul_le_mul_of_nonneg_right u hb.le]
  obtain ⟨a,ha,small⟩ := exists_min_image A (fun a => ∑ t ∈ T, proj S a t b) ne
  refine ⟨a,T,ra a ha,rt,fun q hq => mem_biUnion.mpr ⟨a,ha,mem_image_of_mem _ hq⟩,?_⟩
  have whole := h S A T b b L ra rt sa st unit hb le_rfl hb1 size massBound
  rw [div_self hb.ne',mul_one] at whole
  have part := (sum_le_sum small).trans whole
  rw [sum_const,nsmul_eq_mul] at part
  have count : 1 ≤ A.card*b := by
    have inj : Function.Injective grid := fun i j eq => Nat.cast_injective (R := ℝ)
      (mul_right_cancel₀ hb.ne' (add_left_cancel eq))
    rw [show A.card = N by unfold A; rw [card_image_of_injective _ inj,card_range],← div_le_iff₀ hb]
    unfold N; push_cast; exact (Nat.lt_floor_add_one _).le
  have nn : 0 ≤ ∑ t ∈ T, proj S a t b := by
    unfold proj coll; exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split <;> norm_num)))
  linarith only [mul_le_mul_of_nonneg_right part hb.le,mul_le_mul_of_nonneg_right count nn]

#print axioms good_slice
end
end ObjectiveTransport.Triple.CPZProof.Slice
