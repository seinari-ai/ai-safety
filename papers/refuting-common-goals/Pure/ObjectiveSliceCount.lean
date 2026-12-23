import Pure.ObjectiveSlice

namespace ObjectiveTransport.Triple.CPZProof.Slice
open Finset Real
noncomputable section

/-- Cut a tilted strip into slabs in its free coordinate. Within a slab,
all three physical coordinates are controlled; the slope center is zero. -/
theorem initial_count : ∃ C:ℝ, 0<C ∧ ∀ S : Finset (Flag 2), ∀ l P : ℝ, (∀ q∈S, q.unit) → 0<l → l≤1 → mass S l l 1 ≤ P*l^2 → ∀ p∈S, ∀ g:ℝ, |g|≤1 → ((S.filter (fun q => |offset p q| ≤ l ∧ |q.x 0-p.x 0+g*(q.x 1-p.x 1)|≤8*l)).card:ℝ) ≤ C*P*l := by
  classical
  let K : ℝ := 30^5 * 17^2 * 18
  refine ⟨30*K,by unfold K; positivity,?_⟩
  intro S l P unit hl h1 hm p hp g hg
  let E := S.filter (fun q => |offset p q| ≤ l ∧ |q.x 0-p.x 0+g*(q.x 1-p.x 1)|≤8*l)
  let f (q : F) := cell l (q.x 1) - cell l 0
  have maps (q) (h : q ∈ E) : f q ∈ bins 1 l := bins_mem hl (by rw [sub_zero]; linarith [(unit q (mem_filter.mp h).1).1 1])
  let B := mass S (17*l) (18*l) 1
  have cap : E.card ≤ ⌊B⌋₊ * (bins 1 l).card := by
    apply card_le_mul_card_image_of_maps_to maps
    intro a _
    by_cases ne : (E.filter (fun q => f q = a)).Nonempty
    · obtain ⟨r,hr⟩ := ne
      obtain ⟨rs,re⟩ := mem_filter.mp hr
      let o : F := ⟨r.x,p.y + pairing p.c (r.x-p.x),0⟩
      apply le_trans _ (Nat.le_floor (count_le S (17*l) (18*l) 1 o))
      apply card_le_card
      intro q hq
      obtain ⟨qs,qe⟩ := mem_filter.mp hq
      obtain ⟨hq,yo,xo⟩ := mem_filter.mp qs
      have xr := (mem_filter.mp rs).2.2
      have d := cell_close hl (sub_left_inj.mp (re.trans qe.symm))
      have dx (i) : |q.x i-r.x i| ≤ 17*l := by
        fin_cases i
        · have t : |g*(q.x 1-r.x 1)| ≤ 1*(l/4) := by rw [abs_mul]; gcongr
          norm_num; rw [abs_le]; constructor <;> linarith [(abs_le.mp xo).1,(abs_le.mp xo).2,(abs_le.mp xr).1,(abs_le.mp xr).2,(abs_le.mp t).1,(abs_le.mp t).2]
        · norm_num; linarith
      refine mem_filter.mpr ⟨hq,dx,?_,fun i => by simpa [o] using (unit q hq).2.2 i⟩
      have e : offset o q = offset p q + pairing p.c (q.x-r.x) := by
        simp [o,offset,pairing]; ring
      rw [e]; exact (abs_add_le ..).trans (by linarith [pairing_le (c:=q.x-r.x) (unit p hp).2.2 dx])
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp
  have vol : B ≤ P*l^2*K := by
    have t := mass_grow S (show Radius l l 1 from ⟨hl,hl,by norm_num,by linarith⟩)
      (show Radius (17*l) (18*l) 1 from ⟨by positivity,by positivity,by norm_num,by linarith⟩)
      (by linarith) (by linarith) le_rfl
    rw [mul_div_cancel_right₀ _ hl.ne',mul_div_cancel_right₀ _ hl.ne'] at t
    norm_num at t; unfold K; norm_num; unfold B; linarith
  have nb : 0 ≤ B := mass_nonneg ..
  calc
    (E.card:ℝ) ≤ (⌊B⌋₊:ℝ)*(bins 1 l).card := by exact_mod_cast cap
    _ ≤ P*l^2*K*(30*(1/l)) := mul_le_mul ((Nat.floor_le nb).trans vol) (bins_size hl h1) (by positivity) (nb.trans vol)
    _ = _ := by field_simp
end
end ObjectiveTransport.Triple.CPZProof.Slice
