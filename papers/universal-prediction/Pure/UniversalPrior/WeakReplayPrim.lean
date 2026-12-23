import Pure.UniversalPrior.WeakReplay
import Pure.UniversalPrior.WeakMenu

/-! The finite ledger at any stage is primitive recursive in the price,
round and stage. A single finite witness enumerates each trial or cut. -/
namespace UniversalPrior.Weak
open Primrec Atomless

theorem prim_indexed {Y : Type} [Primcodable Y] : Primrec₂ fun (l : List (ℕ × Y)) (j : ℕ) =>
    (l.filter (fun r => r.1 == j)).map Prod.snd := by
  have h : PrimrecRel (fun r : ℕ × Y => fun j => r.1 = j) := Primrec.eq.comp (fst.comp fst) snd
  refine (list_map (g := fun (_ : List (ℕ × Y) × ℕ) (r : ℕ × Y) => r.2) (h.listFilter.comp fst snd) (snd.comp snd)).to₂.of_eq ?_
  intro l j
  have he : (fun r : ℕ × Y => decide (r.1 = j)) = (fun r => r.1 == j) := by
    funext r; rw [Bool.eq_iff_iff]; simp
  rw [he]

theorem prim_slots : Primrec₂ slots := prim_indexed


private theorem prim_above : Primrec₂ above := by
  have h : PrimrecRel (fun r : ℕ × Hole => fun j => r.1 < j) := nat_lt.comp (fst.comp fst) snd
  exact h.listFilter

private theorem prim_past : Primrec₂ (fun a j => past (slots a) j) :=
  list_flatMap (g := fun (z : Agenda × ℕ) n => slots z.1 n) (list_reverse.comp (list_range.comp snd))
    (prim_slots.comp (fst.comp fst) snd)

variable {a : Check} {b : PayCheck} {f : Poll}

section
variable {X : Type} [Primcodable X] {i j k t : X → ℕ} {v : X → Round} {s : X → Ledger}

theorem prim_stamp : Primrec₂ stamp := nat_mul.comp (succ.comp (prim_span.comp fst)) snd

private theorem prim_show (ha : Primrec a) (hi : Primrec i) (hv : Primrec v)
    (hs : Primrec s) (hj : Primrec j) (ht : Primrec t) :
    Primrec (fun z => showAt (ticket a) (i z) (v z) (s z) (j z) (t z)) := by
  have hp := prim_past.comp (snd.comp hs) hj
  have hg : PrimrecPred (fun z => depth (i z) (v z) (j z) ≤ stamp (i z) (t z)) :=
    nat_le.comp (prim_depth.comp (hi.pair (hv.pair hj))) (prim_stamp.comp hi ht)
  let u := fun z => (i z,v z,j z,past (slots (s z).2) (j z),(s z).1,t z)
  have hu : Primrec u := hi.pair (hv.pair (hj.pair (hp.pair ((fst.comp hs).pair ht))))
  have hmenu := (prim_ticket ha).comp hu
  refine (Primrec.ite hg hmenu (const [])).of_eq ?_
  intro z; simp only [showAt,u]

private theorem prim_payments (hb : Primrec b) (hi : Primrec i) (hv : Primrec v)
    (hs : Primrec s) (hj : Primrec j) (hk : Primrec k) :
    Primrec (fun z => payments b (i z) (v z) (s z) (j z) (k z)) := by
  have hp := prim_past.comp (snd.comp hs) hj
  unfold payments
  exact list_flatMap (g := fun (z : X) (h : Hole) => payList b (i z) (v z) (s z).1
    (past (slots (s z).2) (j z)) h (k z)) (prim_slots.comp (snd.comp hs) hj)
    ((prim_payList hb).comp ((hi.comp fst).pair ((hv.comp fst).pair
      ((fst.comp (hs.comp fst)).pair ((hp.comp fst).pair (snd.pair (hk.comp fst)))))))

private theorem prim_refresh {l : X → Agenda} {xs : X → List Word} (hl : Primrec l)
    (hj : Primrec j) (ht : Primrec t) (hx : Primrec xs) :
    Primrec (fun z => refresh (l z) (j z) (t z) (xs z)) := by
  unfold refresh
  exact list_append.comp (list_map (g := fun (z : X) (x : Word) => (j z,x,t z)) hx
    ((hj.comp fst).pair (snd.pair (ht.comp fst)))) (prim_above.comp hl hj)

private theorem prim_advance (ha : Primrec a) (hb : Primrec b) (hi : Primrec i) (hv : Primrec v)
    (hj : Primrec j) (hk : Primrec k) (ht : Primrec t) (hs : Primrec s) :
    Primrec (fun z => advance (ticket a) b (i z) (v z) (j z) (k z) (t z) (s z)) := by
  have hslots := prim_slots.comp (snd.comp hs) hj
  have hshow := prim_show ha hi hv hs hj ht
  have hpay := prim_payments hb hi hv hs hj hk
  have href := prim_refresh (snd.comp hs) hj (prim_stamp.comp hi ht) hshow
  unfold advance
  exact Primrec.ite (Primrec.eq.comp (list_map (g := fun (_ : X) (h : Hole) => h.1) hslots (fst.comp snd)) hshow)
    ((list_append.comp hpay (fst.comp hs)).pair (snd.comp hs)) ((fst.comp hs).pair href)
end

theorem prim_replay (ha : Primrec a) (hb : Primrec b) (hf : Primrec f) :
    Primrec₂ (fun z : ℕ × Round => replay (ticket a) b f z.1 z.2) := by
  have hstep : Primrec₂ (fun (z : ℕ × Round) (p : ℕ × Ledger) =>
      advance (ticket a) b z.1 z.2 (f p.1).1 (f p.1).2 p.1 p.2) :=
    prim_advance ha hb (fst.comp fst) (snd.comp fst) (fst.comp (hf.comp (fst.comp snd)))
      (snd.comp (hf.comp (fst.comp snd))) (fst.comp snd) (snd.comp snd)
  refine (nat_rec (const ([],[])) hstep).of_eq ?_
  intro z n
  induction n with
  | zero => rfl
  | succ n ih => simp only [replay,ih]

theorem prim_member {X : Type} [Primcodable X] : PrimrecRel (fun x : X => fun l : List X => x ∈ l) :=
  (Primrec.eq.exists_mem_list.comp snd fst).of_eq (by simp)

theorem re_replay (ha : Primrec a) (hb : Primrec b) (hf : Primrec f) :
    REPred (fun z : ℕ × Round × Word => trials (replay (ticket a) b f) z.1 z.2.1 z.2.2) ∧
    REPred (fun z : ℕ × Round × Word => cuts (replay (ticket a) b f) z.1 z.2.1 z.2.2) := by
  let X := ℕ × Round × Word
  have hr := prim_replay ha hb hf
  have hi : Primrec (fun z : X => z.1) := fst
  have hv : Primrec (fun z : X => z.2.1) := fst.comp snd
  have hy : Primrec (fun z : X => z.2.2) := snd.comp snd
  constructor
  · have ht : Primrec (fun z : X × ℕ × ℕ × Hole => z.2.1) := fst.comp snd
    have hj : Primrec (fun z : X × ℕ × ℕ × Hole => z.2.2.1) := fst.comp (snd.comp snd)
    have hh : Primrec (fun z : X × ℕ × ℕ × Hole => z.2.2.2) := snd.comp (snd.comp snd)
    have hs := hr.comp ((hi.pair hv).comp fst) ht
    have hm := prim_member.comp hh (prim_slots.comp (snd.comp hs) hj)
    have he := prim_eligible.comp ((hi.comp fst).pair ((hv.comp fst).pair ((fst.comp hs).pair
      ((prim_past.comp (snd.comp hs) hj).pair (hh.pair (hy.comp fst))))))
    refine (re_ex (re_prim (hm.and he))).of_eq ?_
    intro z; simp only [trials,Prod.exists]
  · exact re_ex (re_prim (prim_member.comp (hy.comp fst) (fst.comp (hr.comp ((hi.pair hv).comp fst) snd))))

#print axioms re_replay
end UniversalPrior.Weak
