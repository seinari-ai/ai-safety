import Approx.Signs

/-! # Put k coordinates at the maximum, continuously -/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.Signs
open Targets Targets.Sphere

variable {Y : Type*} [Fintype Y] {k : ℕ}

abbrev ListK (Y : Type*) (k : ℕ) := {s : Finset Y // #s = k}

theorem nonempty (hk : k ≤ Fintype.card Y) : Nonempty (ListK Y k) := by
  obtain ⟨t,_,ht⟩ := exists_subset_card_eq (show k ≤ #(univ : Finset Y) by simpa)
  exact ⟨t,ht⟩

omit [Fintype Y] in
theorem atLeast (a : ListK Y (k+1)) : a.val.Nonempty := card_pos.mp (by rw [a.property]; omega)

def cap [Nonempty (ListK Y (k+1))] (x : Shell (Plane Y k)) :=
  univ.sup' univ_nonempty fun a : ListK Y (k+1) => a.val.inf' (atLeast a) x.val.val

theorem component (i : Y) : Continuous (fun x : Shell (Plane Y k) => x.val.val i) :=
  (continuous_apply i).comp continuous_subtype_val.subtype_val

variable [Nonempty (ListK Y (k+1))]

theorem cap_cont : Continuous (cap (Y := Y) (k := k)) := by
  let g (a : ListK Y (k+1)) (x : Shell (Plane Y k)) := a.val.inf' (atLeast a) x.val.val
  have hc (a : ListK Y (k+1)) : Continuous (g a) := by
    have h := Continuous.finset_inf' (atLeast a) (fun i _ => component (k := k) i)
    convert h using 1
    ext x; simp [g,Finset.inf'_apply]
  have h := Continuous.finset_sup' univ_nonempty (fun a _ => hc a)
  convert h using 1
  ext x; simp [g,cap,Finset.sup'_apply]

theorem cap_pos (x : Shell (Plane Y k)) : 0 < cap x := by
  obtain ⟨s,hs,he⟩ := exists_subset_card_eq (many x)
  let a : ListK Y (k+1) := ⟨s,he⟩
  apply lt_of_lt_of_le _ (le_sup' _ (mem_univ a))
  obtain ⟨j,hj,h⟩ := exists_mem_eq_inf' (atLeast a) x.val.val
  exact ((mem_filter.mp (hs hj)).2).trans_eq h.symm

def clip (x : Shell (Plane Y k)) (i : Y) := min (max (x.val.val i) 0) (cap x)

theorem head (x : Shell (Plane Y k)) : ∃ a : ListK Y (k+1), ∀ i ∈ a.val, clip x i = cap x := by
  obtain ⟨a,_,ha⟩ := exists_mem_eq_sup' (univ_nonempty (α := ListK Y (k+1)))
    (fun a => a.val.inf' (atLeast a) x.val.val)
  exact ⟨a,fun i hi => min_eq_right ((ha.trans_le (inf'_le _ hi)).trans (le_max_left _ _))⟩

theorem clip_nonneg (x : Shell (Plane Y k)) (i : Y) : 0 ≤ clip x i :=
  le_min (le_max_right ..) (cap_pos x).le

theorem sum_pos (x : Shell (Plane Y k)) : 0 < ∑ i, clip x i := by
  obtain ⟨a,h⟩ := head x
  obtain ⟨i,hi⟩ := atLeast a
  exact Finset.sum_pos' (fun i _ => clip_nonneg _ _) ⟨i,mem_univ _,(cap_pos x).trans_eq (h i hi).symm⟩

def top (x : Shell (Plane Y k)) : Law Y :=
  ⟨fun i => clip x i / ∑ j, clip x j,fun _ => div_nonneg (clip_nonneg _ _) (sum_pos x).le,
    by rw [← sum_div,div_self (sum_pos x).ne']⟩

theorem top_cont : Continuous (obs ∘ top (Y := Y) (k := k)) := by
  have hc (i : Y) : Continuous (fun x : Shell (Plane Y k) => clip x i) :=
    ((component i).max continuous_const).min cap_cont
  exact continuous_pi fun i => (hc i).div (continuous_finsetSum _ fun j _ => hc j)
    (fun x => (sum_pos x).ne')

theorem disjoint (x : Shell (Plane Y k)) : Disjoint (supp (top x)) (supp (top (-x))) := by
  refine disjoint_filter.mpr fun i _ hi hj => ?_
  have hp (w : Shell (Plane Y k)) (hw : 0 < (top w).val i) : 0 < w.val.val i := by
    exact lt_of_not_ge fun h => by simp [top,clip,max_eq_right h,min_eq_left (cap_pos w).le] at hw
  exact (neg_pos.mp (hp (-x) hj)).not_ge (hp x hi).le

/-- The maximum atom is repeated at least k+1 times. -/
def crown (p : Law Y) (k : ℕ) := ∃ a : ListK Y k, ∃ t : ℝ, 0 < t ∧
  (∀ i, p.val i ≤ t) ∧ (∀ i ∈ a.val, p.val i = t)

theorem crowned (x : Shell (Plane Y k)) : crown (top x) (k+1) := by
  obtain ⟨a,ha⟩ := head x
  exact ⟨a,_,div_pos (cap_pos x) (sum_pos x),fun i => div_le_div_of_nonneg_right (min_le_right ..)
    (sum_pos x).le,fun i hi => congrArg (· / ∑ j, clip x j) (ha i hi)⟩

end ConvexReports.Approx.Signs
