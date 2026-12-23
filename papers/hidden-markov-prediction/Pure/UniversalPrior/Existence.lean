import Pure.UniversalPrior.WeakEnum
import Mathlib.Data.List.Sublists

/-! Enumerate arbitrary strict cuts, then freeze each column before its first
finite overdraft. Every finite bill of surviving offers fits the budget at the
last surviving ticket. A real semimeasure's column never freezes. -/
namespace UniversalPrior
open Primrec Finset Demand
open scoped Classical
namespace Enumeration

private theorem prim_subs : Primrec (@List.sublists' Ticket) := by
  refine (list_foldr (h := fun (_ : List Ticket) (z : Ticket × List (List Ticket)) =>
    z.2 ++ z.2.map (List.cons z.1)) .id (const [[]])
    (list_append.comp (snd.comp snd) (list_map (snd.comp snd)
      (list_cons.comp (fst.comp (snd.comp fst)) snd)))).of_eq ?_
  intro l
  simp only [List.sublists'_eq_sublists'Aux,List.sublists'Aux_eq_map,id_eq]

private def seen (n : ℕ) := (List.range (n+1)).map fun k => (@Encodable.decode Ticket _ k).getD default

private def Good (A : Quotes ℕ) (i n : ℕ) := ∀ l ∈ (seen n).sublists',
  Free (l.map Prod.fst) → val (bill A i l) ≤ 1

private theorem prim_good {A : Quotes ℕ} (h : Primrec A) : PrimrecRel (Good A) := by
  have hs : Primrec seen := list_map (list_range.comp succ) (option_getD_default.comp (Primrec.decode.comp snd))
  have hq : PrimrecRel (fun l i => Free (l.map Prod.fst) → val (bill A i l) ≤ 1) := by
    have hp : PrimrecPred (fun l : List Ticket => Free (l.map Prod.fst)) :=
      prim_free.comp (list_map .id (fst.comp snd))
    exact ((hp.comp fst).not.or (prim_val_le.comp ((prim_bill h).comp snd fst) (const (1,0)))).of_eq
      fun z => by simp [val,or_iff_not_imp_left]
  exact hq.forall_mem_list.comp (prim_subs.comp (hs.comp snd)) fst

private noncomputable def clip (A : Quotes ℕ) : Quotes ℕ := fun z =>
  if Good A z.1.1 (Encodable.encode (z.1.2,z.2)) then A z else (0,0)

private theorem clip_safe (A : Quotes ℕ) (i : ℕ) (l : List Ticket) (hf : Free (l.map Prod.fst)) :
    val (bill (clip A) i l) ≤ 1 := by
  let p := fun t : Ticket => Good A i (Encodable.encode t)
  let k := l.filter fun t => decide (p t)
  have eq : val (bill (clip A) i l) = val (bill A i k) := by
    rw [val_bill,val_bill]
    simp only [clip,apply_ite val,show val (0,0) = 0 by simp [val],Prod.mk.eta]
    rw [List.sum_map_ite]; simp [k,p]
  rw [eq]
  by_cases h : k.toFinset.Nonempty
  · obtain ⟨t,ht,hmax⟩ := k.toFinset.exists_max_image Encodable.encode h
    have hg : Good A i (Encodable.encode t) := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp ht)).2
    have hk : Free (k.map Prod.fst) := hf.sublist (List.filter_sublist.map _)
    have sub : k ⊆ seen (Encodable.encode t) := by
      intro a ha
      exact List.mem_map.mpr ⟨Encodable.encode a,List.mem_range.mpr
        (Nat.lt_succ_of_le (hmax a (List.mem_toFinset.mpr ha))),by simp⟩
    obtain ⟨r,hp,hs⟩ := (List.Nodup.of_map _ hk.nodup).subperm sub
    rw [val_bill,← (hp.map _).sum_eq,← val_bill]
    exact hg r (List.mem_sublists'.mpr hs) ((hp.symm.map _).pairwise hk fun h => h.symm)
  · have : k = [] := List.eq_nil_iff_forall_not_mem.mpr fun t ht => h ⟨t,List.mem_toFinset.mpr ht⟩
    simp [this,bill,val]

private theorem fund_safe {A : Quotes ℕ} (ha : Primrec A)
    (safe : ∀ i l, Free (l.map Prod.fst) → val (bill A i l) ≤ 1) :
    ∃ V : ℕ → Word → ℝ, Lower (fun z : ℕ × Word => V z.1 z.2) ∧ (∀ i, Semimeasure (V i)) ∧
      ∀ i x n, val (A ((i,x),n)) ≤ V i x := by
  let S (z : ℕ × Word) := Set.range fun n => val (A (z,n))
  let d (i : ℕ) (x : Word) := sSup (S (i,x))
  have lub (z : ℕ × Word) : IsLUB (S z) (d z.1 z.2) := by
    refine isLUB_csSup (Set.range_nonempty _) ⟨1,?_⟩
    rintro _ ⟨n,rfl⟩
    simpa only [val_bill,List.map_singleton,List.sum_singleton] using
      safe z.1 [(z.2,n)] (by simp [Free])
  have gt (z : ℕ × Word) (q) (hq : q < d z.1 z.2) : ∃ n, q < val (A (z,n)) := by
    obtain ⟨_,⟨n,rfl⟩,h⟩ := (lt_isLUB_iff (lub z)).mp hq
    exact ⟨n,h⟩
  have le (z : ℕ × Word) (n) := (lub z).1 (Set.mem_range_self n)
  have bd (i) : Budget (d i) 1 := by
    intro F hf
    have free : Free F.toList := (List.nodup_iff_pairwise_ne.mp F.nodup_toList).imp_of_mem
      fun ha hb ne => ⟨hf (mem_toList.mp ha) (mem_toList.mp hb) ne,hf (mem_toList.mp hb) (mem_toList.mp ha) ne.symm⟩
    have eq : ∑ x ∈ F, d i x = (F.toList.map (d i)).sum := by
      simpa only [toList_toFinset] using List.sum_toFinset (d i) F.nodup_toList
    rw [eq]
    refine le_of_forall_lt_imp_le_of_dense fun q hq => ?_
    obtain ⟨l,hl,h⟩ := bill_gt (D := d) (A := A) gt i _ q hq
    exact h.le.trans (safe i l (by rwa [hl]))
  exact ⟨fun i => fund (d i), Demand.lower ⟨A,ha,le,gt⟩ bd,
    fun i => ⟨(bd i).nn,(bd i).le [],(bd i).step⟩,fun i x n => (le (i,x) n).trans ((bd i).meet x)⟩

/-- Every genuine lower semicomputable semimeasure is met pointwise in
some column. The rest are also lower semicomputable semimeasures. -/
theorem table : ∃ V : ℕ → Word → ℝ, Lower (fun z : ℕ × Word => V z.1 z.2) ∧
    (∀ i, Semimeasure (V i)) ∧ ∀ M, Semimeasure M → Lower M → ∃ i, ∀ x, M x ≤ V i x := by
  obtain ⟨U,hu,all⟩ := Weak.enumerate (Word × (ℕ × ℕ) × (ℕ × ℕ))
  obtain ⟨b,hb,he⟩ := re_iff_prim_witness.mp hu
  let a := fun n => Denumerable.ofNat ((ℕ × ℕ) × ℕ) n
  have ha : Primrec a := Primrec.ofNat _
  let A : Quotes ℕ := fun z => if b ((z.1.1,z.1.2,(a z.2).1,(0,0)),(a z.2).2) then (a z.2).1 else (0,0)
  have hA : Primrec A := Primrec.ite (Primrec.eq.comp (hb.comp (((fst.comp fst).pair
    ((snd.comp fst).pair ((fst.comp (ha.comp snd)).pair (const (0,0))))).pair
    (snd.comp (ha.comp snd)))) (const true)) (fst.comp (ha.comp snd)) (const (0,0))
  have hc : Primrec (clip A) := Primrec.ite ((prim_good hA).comp (fst.comp fst)
    (Primrec.encode.comp ((snd.comp fst).pair snd))) hA (const (0,0))
  obtain ⟨V,hl,hs,hv⟩ := fund_safe hc (clip_safe A)
  refine ⟨V,hl,hs,fun M hm h => ?_⟩
  obtain ⟨i,_,hi⟩ := all _ h.cut 0
  have H (x : Word) (u : ℕ × ℕ) : val u < M x ↔ ∃ t, b ((i,x,u,(0,0)),t) = true := by
    simpa [hi,val] using he (i,x,u,(0,0))
  have bound (x n) : val (A ((i,x),n)) ≤ M x := by
    dsimp only [A]; split
    · exact ((H _ _).mpr ⟨_,by assumption⟩).le
    · simpa [val] using hm.nonneg x
  have good (n) : Good A i n := by
    intro l _ hf
    rw [val_bill]
    refine le_trans (b := ((l.map Prod.fst).map M).sum) ?_ ?_
    · rw [List.map_map]; exact List.sum_le_sum fun t _ => bound _ _
    · rw [← List.sum_toFinset _ hf.nodup]; exact hm.kraft hf.anti
  refine ⟨i,fun x => le_of_forall_lt_imp_le_of_dense fun q hq => ?_⟩

  by_cases neg : q < 0
  · exact neg.le.trans ((hs i).nonneg x)
  obtain ⟨s,hqs,hsr⟩ := exists_rat_btwn hq
  obtain ⟨u,hu⟩ := rat_offer s (by exact_mod_cast (le_of_not_gt neg).trans hqs.le)
  obtain ⟨t,ht⟩ := (H x u).mp (hu.trans_lt hsr)
  refine le_trans ?_ (hv i x (Encodable.encode (u,t)))
  simpa only [clip,good,if_true,A,a,Denumerable.ofNat_encode,ht,hu] using hqs.le

end Enumeration

/-- Strict dominance also holds on the zero cylinders of a competitor. -/
theorem universal_exists : ∃ U, Universal U := by
  obtain ⟨V,hl,hs,hall⟩ := Enumeration.table
  obtain ⟨U,hu,he,hv⟩ := geometric_mix V hl hs
  refine ⟨U,universal_iff.mpr ⟨hu,he,fun M hm h => ?_⟩⟩
  obtain ⟨i,hi⟩ := hall M hm h
  exact ⟨1 / (2:ℝ)^(i+1),by positivity,fun x => (mul_le_mul_of_nonneg_left (hi x) (by positivity)).trans (hv i x)⟩

#print axioms universal_exists
end UniversalPrior
