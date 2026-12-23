import Pure.UniversalPrior.SchnorrSlot
import Pure.UniversalPrior.SchnorrBridge
import Pure.UniversalPrior.WeakMenu

/-! Decide membership in a masked region by splitting at the largest queried
coordinate. Equal-length cells are disjoint, even if descriptions repeat,
contain nested cuts or keep an arbitrary list of older reservations. -/
namespace UniversalPrior.Weak
open Primrec
open scoped Classical

abbrev TestInput := ℕ × Round × List Word × List Word × List Mask × Word

private def boundaries (i : ℕ) (h : Mask) :=
  h.1.length :: (h.2.1 + span i) :: h.2.2.map List.length

private def needs (z : TestInput) := z.2.2.2.2.2.length :: z.2.1.1.length ::
  ((z.2.2.1 ++ z.2.2.2.1).map List.length ++ z.2.2.2.2.1.flatMap (boundaries z.1))

def resolution (z : TestInput) := (needs z).foldr max 0

private theorem prim_boundaries : Primrec₂ boundaries := by
  have hm : Primrec (fun l : List Word => l.map List.length) :=
    list_map (g := fun (_ : List Word) (w : Word) => w.length) .id (list_length.comp snd)
  exact list_cons.comp (list_length.comp (fst.comp snd))
    (list_cons.comp (nat_add.comp (fst.comp (snd.comp snd)) (prim_span.comp fst))
      (hm.comp (snd.comp (snd.comp snd))))

private theorem prim_needs : Primrec needs := by
  have ht : Primrec (fun z : TestInput => z.2.2.2) := snd.comp (snd.comp snd)
  have hs : Primrec (fun z : TestInput => z.2.2.2.2) := snd.comp ht
  have hw : Primrec (fun z : TestInput => (z.2.2.1 ++ z.2.2.2.1).map List.length) :=
    list_map (g := fun (_ : TestInput) (w : Word) => w.length)
      (list_append.comp (fst.comp (snd.comp snd)) (fst.comp ht)) (list_length.comp snd)
  have hl : Primrec (fun z : TestInput => z.2.2.2.2.1.flatMap (boundaries z.1)) :=
    list_flatMap (g := fun z : TestInput => boundaries z.1) (fst.comp hs) (prim_boundaries.comp (fst.comp fst) snd)
  exact list_cons.comp (list_length.comp (snd.comp hs)) (list_cons.comp
    (list_length.comp (fst.comp (fst.comp snd))) (list_append.comp hw hl))

theorem prim_resolution : Primrec resolution :=
  list_foldr (h := fun (_ : TestInput) (p : ℕ × ℕ) => max p.1 p.2) prim_needs (const 0)
    (nat_max.comp (fst.comp snd) (snd.comp snd))

private theorem enough {z : TestInput} {n : ℕ} (hn : n ∈ needs z) : n ≤ resolution z := by
  unfold resolution
  generalize needs z = l at *
  induction l with
  | nil => simp at hn
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hn with rfl | h
    · exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

theorem resolution_chunk (z : TestInput) : z.2.2.2.2.2.length ≤ resolution z := enough (by simp [needs])

section
variable (pad : ℕ → Word → Word) (gate : Word → Prop → Prop)

private def banned (h : Mask) (p : ℕ × Word) :=
  (h.1 <+: p.2 ∧ ¬ gate (p.2.take h.2.1) (pad p.1 (p.2.take h.2.1) <+: p.2)) ∧ ¬ ∃ w ∈ h.2.2, w <+: p.2

def good (y : Word) (z : TestInput) :=
  (((¬ ∃ w ∈ z.2.2.1, w <+: y) ∧ (z.2.1.1 <+: y ∧ ∀ w ∈ z.2.2.2.1, ¬ w <+: y)) ∧
    ∀ h ∈ z.2.2.2.2.1, ¬ banned pad gate h (z.1,y)) ∧ z.2.2.2.2.2 <+: y

theorem prim_good (hp : Primrec₂ pad)
    (hg : PrimrecPred (fun p : Word × Bool => gate p.1 (p.2 = true))) : PrimrecRel (good pad gate) := by
  have hy : Primrec (fun z : Mask × ℕ × Word => z.2.2) := snd.comp snd
  have ht := list_take.comp (fst.comp (snd.comp (fst (β := ℕ × Word) (α := Mask)))) hy
  have h := prim_prefix.comp (hp.comp (fst.comp snd) ht) hy
  have he : PrimrecPred (fun z : Mask × ℕ × Word => gate (z.2.2.take z.1.2.1)
      (pad z.2.1 (z.2.2.take z.1.2.1) <+: z.2.2)) := by
    simpa only [decide_eq_true_eq] using hg.comp (ht.pair h.decide)
  have hb : PrimrecRel (banned pad gate) := ((prim_prefix.comp (fst.comp fst) hy).and he.not).and
    (prim_prefix.exists_mem_list.comp (snd.comp (snd.comp fst)) hy).not
  have ht : Primrec (fun z : Word × TestInput => z.2.2.2) := snd.comp (snd.comp snd)
  have hs := snd.comp (snd.comp ht)
  exact (((prim_prefix.exists_mem_list.comp (fst.comp ht) fst).not.and
    ((prim_prefix.comp (fst.comp (fst.comp (snd.comp snd))) fst).and
      (prim_prefix.not.forall_mem_list.comp (fst.comp (snd.comp ht)) fst))).and
    (hb.not.forall_mem_list.comp (fst.comp hs) ((fst.comp snd).pair fst))).and
    (prim_prefix.comp (snd.comp hs) fst)

def blocked (i : ℕ) (h : Mask) := (cyl h.1 \ {α | gate (pref α h.2.1) (α ∈ cyl (pad i (pref α h.2.1)))}) \ masked h

def region (z : TestInput) := ((closedList z.2.2.1 ∩ localZone z.2.1 z.2.2.2.1) ∩
  {α | ∀ h ∈ z.2.2.2.2.1, α ∉ blocked pad gate z.1 h}) ∩ cyl z.2.2.2.2.2

theorem good_iff (hl : ∀ i y, (pad i y).length = y.length + span i) (z : TestInput) {y : Word} {α : Path}
    (len : y.length = resolution z) (hy : α ∈ cyl y) : good pad gate y z ↔ α ∈ region pad gate z := by
  have pre (w : Word) (hw : w.length ∈ needs z) : w <+: y ↔ α ∈ cyl w :=
    ⟨fun h => sub_cyl h hy,fun h => common_cyl_prefix h hy ((enough hw).trans_eq len.symm)⟩
  have mask (h : Mask) (hh : h ∈ z.2.2.2.2.1) : banned pad gate h (z.1,y) ↔ α ∈ blocked pad gate z.1 h := by
    have includes {n} (hn : n ∈ boundaries z.1 h) : n ∈ needs z :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨h,hh,hn⟩)))
    have long : h.2.1 + span z.1 ≤ y.length := (enough (includes (by simp [boundaries]))).trans_eq len.symm
    have mem : α ∈ cyl (pref α h.2.1) := by simp [cyl,pref]
    have size : (pref α h.2.1).length = h.2.1 := List.length_ofFn
    have eq := List.prefix_iff_eq_take.mp (common_cyl_prefix mem hy (by omega))
    rw [size] at eq
    refine and_congr (and_congr (pre _ (includes (by simp [boundaries]))) (not_congr ?_))
      (not_congr (exists_congr fun w => and_congr_right fun hw => pre w (includes
        (by simp [boundaries]; exact Or.inr (Or.inr ⟨w,hw,rfl⟩)))))
    change gate (y.take h.2.1) (pad z.1 (y.take h.2.1) <+: y) ↔
      gate (pref α h.2.1) (α ∈ cyl (pad z.1 (pref α h.2.1)))
    rw [← eq]
    apply Iff.of_eq; apply congrArg (gate (pref α h.2.1)); apply propext
    exact ⟨fun hp => sub_cyl hp hy,fun hp => common_cyl_prefix hp hy (by rwa [hl,size])⟩
  have inc (w : Word) (hw : w ∈ z.2.2.1 ++ z.2.2.2.1) : w.length ∈ needs z :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨w,hw,rfl⟩)))
  exact and_congr (and_congr (and_congr
    (not_congr (exists_congr fun w => and_congr_right fun hw => pre w (inc w (List.mem_append_left _ hw))))
    (and_congr (pre _ (by simp [needs])) (forall_congr' fun w => forall_congr' fun hw =>
      not_congr (pre w (inc w (List.mem_append_right _ hw))))))
    (forall_congr' fun h => forall_congr' fun hh => not_congr (mask h hh))) (pre _ (by simp [needs]))

end

end UniversalPrior.Weak
