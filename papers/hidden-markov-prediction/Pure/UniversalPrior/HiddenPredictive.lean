import Pure.UniversalPrior.HiddenAtoms

/-! A recurrent split is exactly a pair of positive outgoing edges with
different labels or different predictive laws. Equal next-bit probabilities
alone do not identify predictive laws. -/
namespace UniversalPrior.Hidden
open Finset
open scoped Classical
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

def UniformExit (s : S) := ∀ b t d u, 0 < c.step s b t → 0 < c.step s d u →
  b = d ∧ Predictive c t u

theorem push {s t : S} {b : Bool} {x : Word} (h : 0 < c.step s b t)
    (hx : 0 < future c t x) : 0 < future c s (b::x) := by
  rw [future_cons]; exact (mul_pos h hx).trans_le (single_le_sum (f := fun u => c.step s b u * future c u x)
    (fun _ _ => mul_nonneg (step_nonneg _ _ _ _) (future_nonneg _ _ _)) (mem_univ t))

theorem pop {s : S} {b : Bool} {x : Word} (hx : 0 < future c s (b::x)) :
    ∃ t, 0 < c.step s b t ∧ 0 < future c t x := by
  rw [future_cons] at hx
  obtain ⟨t,_,ht⟩ := (sum_pos_iff_of_nonneg (f := fun u => c.step s b u * future c u x)
    (fun _ _ => mul_nonneg (step_nonneg _ _ _ _) (future_nonneg _ _ _))).mp hx
  exact ⟨t,pos_of_mul_pos_left ht (future_nonneg _ _ _),pos_of_mul_pos_right ht (step_nonneg _ _ _ _)⟩

theorem uniform_exit {s : S} (h : ¬ Split c s) : UniformExit c s := by
  intro b t d u ht hu
  have unique {x y : Word} (hx : 0 < future c t x) (hy : 0 < future c u y) (len : x.length = y.length) :
      b::x = d::y := by
    by_contra ne; exact h ⟨_,_,by simp [len],ne,push c ht hx,push c hu hy⟩
  have no {e v} (hv : 0 < c.step s e v) : ¬ Split c v := by
    rintro ⟨x,y,len,ne,hx,hy⟩
    exact h ⟨_,_,by simp [len],by simp [ne],push c hv hx,push c hv hy⟩
  refine ⟨(List.cons.inj (unique (by simp : 0 < future c t []) (by simp : 0 < future c u []) rfl)).1,fun x => ?_⟩
  obtain ⟨y,ly,ey⟩ := certain c t (no ht) x.length
  obtain ⟨z,lz,ez⟩ := certain c u (no hu) x.length
  have py : 0 < future c t y := by rw [ey]; norm_num
  have pz : 0 < future c u z := by rw [ez]; norm_num
  have yz := (List.cons.inj (unique py pz (ly.trans lz.symm))).2
  by_cases hx : x = y
  · rw [hx,ey,yz,ez]
  have h₁ : ¬ 0 < future c t x := fun w => hx ((List.cons.inj (unique w pz lz.symm)).2.trans yz.symm)
  have h₂ : ¬ 0 < future c u x := fun w => hx (List.cons.inj (unique py w ly)).2.symm
  exact (le_antisymm (le_of_not_gt h₁) (future_nonneg _ _ _)).trans (le_antisymm (le_of_not_gt h₂) (future_nonneg _ _ _)).symm

theorem predictive_iff : Branch c ↔ ∃ s, Access c s ∧ Closed c s ∧ ¬ UniformExit c s := by
  refine ⟨?_,fun ⟨s,ha,hc,h⟩ => ⟨s,ha,hc,Classical.byContradiction fun ns => h (uniform_exit c ns)⟩⟩
  rintro ⟨s,ha,hc,x,y,len,ne,hx,hy⟩
  induction x generalizing y s with
  | nil => simp at len; exact (ne (List.length_eq_zero_iff.mp len.symm).symm).elim
  | cons b x ih =>
    cases y with
    | nil => simp at len
    | cons d y =>
      by_cases h : UniformExit c s
      · obtain ⟨t,ht,xt⟩ := pop c hx
        obtain ⟨u,hu,yu⟩ := pop c hy
        obtain ⟨rfl,e⟩ := h _ _ _ _ ht hu
        have st : Reach c s t := ⟨[b],by simpa using ht⟩
        obtain ⟨w,hw⟩ := ha
        have ac : Access c t := by
          refine ⟨w++[b],?_⟩; rw [flow_append]
          simp only [kernel_bit]
          exact (mul_pos hw ht).trans_le (single_le_sum (f := fun u => flow c w u * c.step u b t)
            (fun _ _ => mul_nonneg (flow_nonneg _ _ _) (step_nonneg _ _ _ _)) (mem_univ s))
        exact ih t ac (fun v htv => onward c (hc v (onward c st htv)) st) y (by simpa using len)
          (by simpa using ne) xt (by rw [e y]; exact yu)
      · exact ⟨s,ha,hc,h⟩

#print axioms predictive_iff
end UniversalPrior.Hidden
