import Pure.UniversalPrior.WeakGuardDefs

/-! A finite menu of candidates, reconsidered against all finite sublists
of accumulated cuts. Each failing item has a permanent finite rejection
certificate once its finitely many cuts have appeared. -/
namespace UniversalPrior.Weak
open Primrec Filter

abbrev Check := Guard × ℕ → Bool
private abbrev InputMenu := ℕ × Round × ℕ × List Hole × List Word × ℕ

private def decodeCuts (n : ℕ) := (@Encodable.decode (List Word) _ n).getD []
private def valid (b : Check) (x : Word) (z : InputMenu) :=
  ∀ n ∈ List.range (z.2.2.2.2.2 + 1), (∀ y ∈ decodeCuts n, y ∈ z.2.2.2.2.1) →
    ∀ k ∈ List.range (z.2.2.2.2.2 + 1), b ((z.1,z.2.1,z.2.2.1,decodeCuts n,z.2.2.2.1,x),k) = false

private instance (b : Check) : DecidableRel (valid b) := fun x z => by unfold valid; infer_instance

def ticket (b : Check) (i : ℕ) (v : Round) (j : ℕ) (l : List Hole) (c : List Word) (t : ℕ) : List Word :=
  ((layerWords (depth i v j)).filter fun x => decide (valid b x (i,v,j,l,c,t))).take 1

theorem prim_depth : Primrec (fun z : ℕ × Round × ℕ => depth z.1 z.2.1 z.2.2) :=
  nat_add.comp (list_length.comp (fst.comp (fst.comp snd)))
    (nat_mul.comp (nat_add.comp (prim_span.comp fst) (const 5)) (succ.comp (snd.comp snd)))

private theorem prim_valid {b : Check} (hb : Primrec b) : PrimrecRel (valid b) := by
  let X := ℕ × Word × InputMenu
  have hd : Primrec decodeCuts := option_getD.comp Primrec.decode (const [])
  have hi : Primrec (fun z : X => z.2.2.1) := fst.comp (snd.comp snd)
  have hv : Primrec (fun z : X => z.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hj : Primrec (fun z : X => z.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have hl : Primrec (fun z : X => z.2.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have hct : Primrec (fun z : InputMenu => z.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have ht := list_range.comp (succ.comp (snd.comp hct))
  have hg : Primrec (fun z : X => (z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,decodeCuts z.1,z.2.2.2.2.2.1,z.2.1)) :=
    hi.pair (hv.pair (hj.pair ((hd.comp fst).pair (hl.pair (fst.comp snd)))))
  have hk : PrimrecRel (fun k (z : Guard) => b (z,k) = false) :=
    Primrec.eq.comp (hb.comp (snd.pair fst)) (const false)
  have hm : PrimrecRel (fun y : Word => fun c : List Word => y ∈ c) :=
    Primrec.eq.exists_mem_list.swap.of_eq (by simp [Function.swap])
  have hn : PrimrecRel (fun n (z : Word × InputMenu) =>
      (∀ y ∈ decodeCuts n, y ∈ z.2.2.2.2.2.1) → ∀ k ∈ List.range (z.2.2.2.2.2.2 + 1),
      b ((z.2.1,z.2.2.1,z.2.2.2.1,decodeCuts n,z.2.2.2.2.1,z.1),k) = false) := by
    have hc := hm.forall_mem_list.comp (hd.comp (fst (β := Word × InputMenu)))
      (fst.comp (hct.comp (snd.comp snd)))
    exact (hc.not.or (hk.forall_mem_list.comp (ht.comp (snd.comp snd)) hg)).of_eq
      fun _ => or_iff_not_imp_left.trans (by simp)
  exact hn.forall_mem_list.comp (ht.comp snd) .id

theorem first_pass {X : Type} [Primcodable X] {p : Word → X → Prop} [DecidableRel p] {d : X → ℕ}
    (hp : PrimrecRel p) (hd : Primrec d) : Primrec (fun z =>
      ((layerWords (d z)).filter fun x => decide (p x z)).take 1) :=
  list_take.comp (const 1) (hp.listFilter.comp (prim_layerWords.comp hd) Primrec.id)

theorem prim_ticket {b : Check} (hb : Primrec b) :
    Primrec (fun z : ℕ × Round × ℕ × List Hole × List Word × ℕ =>
      ticket b z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
  have hd : Primrec (fun z : InputMenu => depth z.1 z.2.1 z.2.2.1) :=
    prim_depth.comp (fst.pair ((fst.comp snd).pair (fst.comp (snd.comp snd))))
  exact first_pass (prim_valid hb) hd

theorem ticket_length (b : Check) (i v j l c t) : (ticket b i v j l c t).length ≤ 1 := by
  simp [ticket]

theorem ticket_shape {b : Check} {i v j l c t x} (h : x ∈ ticket b i v j l c t) :
    x.length = depth i v j := in_layerWords.mp (List.mem_filter.mp (List.mem_of_mem_take h)).1

theorem settle (b : Check) (i : ℕ) (v : Round) (j : ℕ) (l : List Hole) (c : ℕ → List Word)
    (hc : ∀ n m, n ≤ m → ∀ y ∈ c n, y ∈ c m) :
    ∃ X : List Word, (∃ N, ∀ t ≥ N, ticket b i v j l (c t) t = X) ∧ X.length ≤ 1 ∧
      (∀ x ∈ X, x.length = depth i v j ∧ ∀ d : List Word, (∀ y ∈ d, ∃ t, y ∈ c t) →
        ∀ k, b ((i,v,j,d,l,x),k) = false) ∧
      (∀ x : Word, x.length = depth i v j → (∀ d : List Word, (∀ y ∈ d, ∃ t, y ∈ c t) →
        ∀ k, b ((i,v,j,d,l,x),k) = false) → ∃ z, z ∈ X) := by
  classical
  let stable := fun x => ∀ d : List Word, (∀ y ∈ d, ∃ t, y ∈ c t) →
    ∀ k, b ((i,v,j,d,l,x),k) = false
  have point (x : Word) : ∀ᶠ t in atTop, valid b x (i,v,j,l,c t,t) ↔ stable x := by
    by_cases h : stable x
    · exact Eventually.of_forall fun t => ⟨fun _ => h,fun _ n _ hn k _ =>
        h (decodeCuts n) (fun y hy => ⟨t,hn y hy⟩) k⟩
    · have hn := h
      unfold stable at hn
      push Not at hn
      obtain ⟨d,hd,k,hk⟩ := hn
      have all : ∀ᶠ t in atTop, ∀ y ∈ d, y ∈ c t := by
        apply (eventually_all_finite d.finite_toSet).mpr
        intro y hy
        obtain ⟨n,h⟩ := hd y hy
        exact eventually_atTop.mpr ⟨n,fun m hnm => hc n m hnm y h⟩
      filter_upwards [all,eventually_ge_atTop (Encodable.encode d),eventually_ge_atTop k] with t ht he ht'
      refine ⟨fun hh => ?_,fun h' => (h h').elim⟩
      have heq : decodeCuts (Encodable.encode d) = d := by simp [decodeCuts]
      have H := hh (Encodable.encode d) (List.mem_range.mpr (Nat.lt_succ_of_le he))
      rw [heq] at H
      exact (hk (H ht k (List.mem_range.mpr (Nat.lt_succ_of_le ht')))).elim
  let L := layerWords (depth i v j)
  let X := (L.filter fun x => decide (stable x)).take 1
  refine ⟨X,eventually_atTop.mp ?_,by simp [X],?_,?_⟩
  · have all : ∀ᶠ t in atTop, ∀ x ∈ L, valid b x (i,v,j,l,c t,t) ↔ stable x :=
      (eventually_all_finite L.finite_toSet).mpr fun x _ => point x
    filter_upwards [all] with t ht
    exact congrArg (List.take 1) (List.filter_congr fun x hx => decide_eq_decide.mpr (ht x hx))
  · intro x hx
    obtain ⟨he,hs⟩ := List.mem_filter.mp (List.mem_of_mem_take hx)
    exact ⟨in_layerWords.mp he,of_decide_eq_true hs⟩
  · intro x hx hs
    by_contra bad
    have he : X = [] := by cases e : X with
                           | nil => rfl
                           | cons a l => exact (bad ⟨a,by rw [e]; simp⟩).elim
    obtain h|h := List.take_eq_nil_iff.mp he
    · exact Nat.one_ne_zero h
    exact List.filter_eq_nil_iff.mp h x (in_layerWords.mpr hx) (decide_eq_true hs)

#print axioms settle
end UniversalPrior.Weak
