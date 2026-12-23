import Pure.UniversalPrior.Source

/-! Effective funding. For arbitrary nonnegative lower semicomputable demands,
the least semimeasure meeting them is the supremum of finite prefix-free bills.
The construction is uniform in a parameter; the budget need not be computable. -/
namespace UniversalPrior
open Primrec Finset
open scoped Classical

namespace Demand
abbrev Ticket := Word × ℕ

def Free (l : List Word) : Prop := l.Pairwise (fun x y => ¬ x <+: y ∧ ¬ y <+: x)

theorem Free.nodup {l : List Word} (h : Free l) : l.Nodup :=
  List.nodup_iff_pairwise_ne.mpr (h.imp (S := fun x y => x ≠ y) fun hp e => hp.1 (e ▸ List.prefix_refl _))

theorem Free.anti {l : List Word} (h : Free l) : IsAntichain List.IsPrefix (l.toFinset : Set Word) := by
  let R := fun x y : Word => x = y ∨ ¬ x <+: y
  have h₁ : l.Pairwise R := h.imp fun hp => Or.inr hp.1
  have h₂ : l.Pairwise (flip R) := h.imp fun hp => Or.inr hp.2
  intro x hx y hy hne
  exact (List.Pairwise.forall_of_forall_of_flip (R := R) (fun _ _ => Or.inl rfl) h₁ h₂ (List.mem_toFinset.mp hx)
    (List.mem_toFinset.mp hy)).resolve_left hne

theorem prim_free : PrimrecPred Free := by
  have hr : PrimrecRel (fun x y : Word => ¬ x <+: y ∧ ¬ y <+: x) :=
    (prim_prefix.comp fst snd).not.and (prim_prefix.comp snd fst).not
  have hg : Primrec (fun l : List Word => decide (Free l)) := by
    refine (list_rec (h := fun (_ : List Word) (z : Word × List Word × Bool) =>
      decide (∀ y ∈ z.2.1, ¬ z.1 <+: y ∧ ¬ y <+: z.1) && z.2.2) .id (const true)
      (Primrec.and.comp (hr.swap.forall_mem_list.decide.comp (fst.comp (snd.comp snd))
        (fst.comp snd)) (snd.comp (snd.comp snd)))).of_eq ?_
    intro l
    induction l with
    | nil => simp [Free]
    | cons x l ih => simp only [id_eq, Free, List.pairwise_cons] at *; rw [ih]; simp; congr 2
  exact hg.primrecPred

variable {X : Type} [Primcodable X]
abbrev Quotes (X : Type) := (X × Word) × ℕ → ℕ × ℕ

def bill (A : Quotes X) (i : X) (l : List Ticket) : ℕ × ℕ :=
  l.foldr (fun z b => qadd (A ((i,z.1),z.2)) b) (0,0)

theorem prim_bill {A : Quotes X} (ha : Primrec A) : Primrec₂ (bill A) :=
  list_foldr (h := fun (p : X × List Ticket) (z : Ticket × ℕ × ℕ) =>
    qadd (A ((p.1,z.1.1),z.1.2)) z.2) snd (const (0,0))
    (prim_qadd.comp (ha.comp (((fst.comp fst).pair (fst.comp (fst.comp snd))).pair
      (snd.comp (fst.comp snd)))) (snd.comp snd))

variable {D : X → Word → ℝ} {A : Quotes X}

omit [Primcodable X] in
theorem val_bill (A : Quotes X) (i : X) (l : List Ticket) :
    val (bill A i l) = (l.map fun t => val (A ((i,t.1),t.2))).sum := by
  induction l with
  | nil => simp [bill,val]
  | cons y l ih => simp only [bill, List.foldr_cons, val_qadd, List.map_cons, List.sum_cons] at *; rw [ih]

omit [Primcodable X] in
theorem bill_gt (ha : ∀ z q, q < D z.1 z.2 → ∃ n, q < val (A (z,n))) (i : X)
    (L : List Word) (q : ℝ) (hq : q < (L.map (D i)).sum) :
    ∃ l : List Ticket, l.map Prod.fst = L ∧ q < val (bill A i l) := by
  induction L generalizing q with
  | nil => exact ⟨[], rfl, by simpa [bill,val] using hq⟩
  | cons x L ih =>
    rw [List.map_cons,List.sum_cons] at hq
    obtain ⟨n,hn⟩ := ha (i,x) _ (sub_lt_iff_lt_add.mpr hq)
    obtain ⟨l,hl,h⟩ := ih _ (sub_lt_iff_lt_add'.mpr (sub_lt_iff_lt_add.mp hn))
    refine ⟨(x,n)::l, by simp [hl], ?_⟩
    change q < val (qadd (A ((i,x),n)) (bill A i l))
    rw [val_qadd]; exact sub_lt_iff_lt_add'.mp h

/-- Allowed bills in the subtree `x`. -/
def bills (D : Word → ℝ) (x : Word) : Set ℝ :=
  {r | ∃ l : List Word, Free l ∧ (∀ y ∈ l, x <+: y) ∧ (l.map D).sum = r}

noncomputable def fund (D : Word → ℝ) (x : Word) : ℝ := sSup (bills D x)

def Budget (D : Word → ℝ) (b : ℝ) : Prop :=
  ∀ F : Finset Word, IsAntichain List.IsPrefix (F : Set Word) → ∑ x ∈ F, D x ≤ b

variable {d : Word → ℝ} {b : ℝ}

theorem Budget.lub (hb : Budget d b) (x) : IsLUB (bills d x) (fund d x) := by
  refine isLUB_csSup ⟨0,[],by simp [Free],by simp,by simp⟩ ⟨b,?_⟩
  rintro _ ⟨l,hl,_,rfl⟩
  rw [← List.sum_toFinset _ hl.nodup]
  exact hb _ hl.anti

theorem Budget.le (hb : Budget d b) (x) : fund d x ≤ b := by
  apply (hb.lub x).2
  rintro _ ⟨l,hl,_,rfl⟩
  rw [← List.sum_toFinset _ hl.nodup]
  exact hb _ hl.anti

theorem Budget.nn (hb : Budget d b) (x) : 0 ≤ fund d x :=
  (hb.lub x).1 ⟨[],by simp [Free],by simp,by simp⟩

theorem Budget.meet (hb : Budget d b) (x) : d x ≤ fund d x :=
  (hb.lub x).1 ⟨[x],by simp [Free],by simp,by simp⟩

theorem Budget.step (hb : Budget d b) (x) :
    fund d (x ++ [false]) + fund d (x ++ [true]) ≤ fund d x := by
  apply le_sub_iff_add_le.mp
  apply (hb.lub _).2
  rintro _ ⟨l,hl,hL,rfl⟩
  apply le_sub_iff_add_le.mpr
  apply le_sub_iff_add_le'.mp
  apply (hb.lub _).2
  rintro _ ⟨r,hr,hR,rfl⟩
  apply le_sub_iff_add_le'.mpr
  refine (hb.lub x).1 ⟨l++r, List.pairwise_append.mpr ⟨hl,hr,?_⟩,?_,by simp⟩
  · intro a ha c hc
    have bad {y} (hf : x++[false] <+: y) (ht : x++[true] <+: y) : False := by
      have := List.prefix_of_prefix_length_le hf ht (by simp)
      simp [List.prefix_append_right_inj] at this
    exact ⟨fun h => bad ((hL a ha).trans h) (hR c hc), fun h => bad (hL a ha) ((hR c hc).trans h)⟩
  · intro y hy
    exact (List.mem_append.mp hy).elim (fun h => (List.prefix_append _ _).trans (hL _ h))
      (fun h => (List.prefix_append _ _).trans (hR _ h))

theorem lower (hd : Lower (fun z : X × Word => D z.1 z.2)) {B : X → ℝ}
    (hb : ∀ i, Budget (D i) (B i)) : Lower (fun z : X × Word => fund (D z.1) z.2) := by
  obtain ⟨A,hA,hle,hgt⟩ := hd
  let L := fun z : (X × Word) × ℕ => (@Encodable.decode (List Ticket) _ z.2).getD []
  have hL : Primrec L := option_getD.comp (Primrec.decode.comp snd) (const [])
  let P := fun z : (X × Word) × ℕ => Free ((L z).map Prod.fst) ∧ ∀ y ∈ (L z).map Prod.fst, z.1.2 <+: y
  have hw : Primrec (fun z => (L z).map Prod.fst) := list_map hL (fst.comp snd)
  have hP : PrimrecPred P := (prim_free.comp hw).and
    (prim_prefix.swap.forall_mem_list.comp hw (snd.comp fst))
  refine ⟨fun z => if P z then bill A z.1.1 (L z) else (0,0),
    Primrec.ite hP ((prim_bill hA).comp (fst.comp fst) hL) (const (0,0)),?_,?_⟩
  · rintro ⟨i,x⟩ n
    dsimp only
    split
    · rename_i h
      refine le_trans (b := ((L ((i,x),n)).map Prod.fst |>.map (D i)).sum) ?_ (((hb i).lub x).1 ⟨_,h.1,h.2,rfl⟩)
      rw [val_bill,List.map_map]
      exact List.sum_le_sum fun z _ => hle (i,z.1) z.2
    · simpa [val] using (hb i).nn x
  · rintro ⟨i,x⟩ q hq
    obtain ⟨_,⟨l,hl,hw,rfl⟩,hs⟩ := (lt_isLUB_iff ((hb i).lub x)).mp hq
    obtain ⟨t,ht,ht'⟩ := bill_gt hgt i l q hs
    refine ⟨Encodable.encode t, ?_⟩
    simp only [P,L,Encodable.encodek,Option.getD_some,ht]
    rw [if_pos ⟨hl,hw⟩]
    exact ht'

end Demand
end UniversalPrior
