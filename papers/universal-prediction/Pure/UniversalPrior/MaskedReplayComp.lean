import Pure.UniversalPrior.MaskedTrial
import Pure.UniversalPrior.MaskedMenu
import Pure.UniversalPrior.SchnorrReplayPrim

/-! Replay a ledger with total computable (possibly non-primitive) interval
checks. A bounded loop evaluates a finite filter, then a second loop runs
through the requested tick. Only the final ledger test is existential. -/
namespace UniversalPrior.Masked
open Weak Primrec Atomless
open scoped Classical

private theorem comp_filter {X Y : Type} [Primcodable X] [Primcodable Y] [Inhabited Y]
    {l : X → List Y} {p : X → Y → Bool} (hl : Primrec l) (hp : Computable₂ p) :
    Computable (fun z => (l z).filter (p z)) := by
  let h (x : X) (s : ℕ × List Y) :=
    let y := (l x)[s.1]?.getD default
    cond (p x y) (s.2 ++ [y]) s.2
  have hh : Computable₂ h := by
    have hy : Computable (fun z : X × ℕ × List Y => (l z.1)[z.2.1]?.getD default) := (option_getD_default.comp (list_getElem?.comp (hl.comp fst) (fst.comp snd))).to_comp
    have hr : Computable (fun z : X × ℕ × List Y => z.2.2) := Computable.snd.comp Computable.snd
    exact (hp.comp Computable.fst hy).cond (list_concat.to_comp.comp hr hy) hr
  refine (Computable.nat_rec (list_length.comp hl).to_comp (Computable.const []) hh).of_eq fun x => ?_
  suffices e : ∀ n ≤ (l x).length, Nat.rec ([] : List Y) (fun k a => h x (k,a)) n =
      ((l x).take n).filter (p x) by simpa using e _ le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have lt : n < (l x).length := hn
    simp only [ih lt.le,List.take_succ_eq_append_getElem lt,List.filter_append,
      List.filter_singleton,h,List.getElem?_eq_getElem lt,Option.getD_some]
    cases p x (l x)[n] <;> simp

variable (W : System) {G : Check} {a : Program} {b : PayCheck}
theorem prim_stampAt : Primrec₂ (stampAt W) := nat_mul.comp (const W.period) prim_stamp

section
variable {X : Type} [Primcodable X] {i j t : X → ℕ} {v : X → Round} {s : X → SLedger}
    {q : X → List Word}

private theorem prim_response (ha : Primrec a) (hi : Primrec i) (hv : Primrec v)
    (ht : Primrec t) (hj : Primrec j) : Primrec (fun z => response W a (i z) (v z) (t z) (j z)) :=
  ha.comp ((hj.pair ((prim_prec W).comp (hi.pair (hv.pair hj)))).pair (prim_epoch.comp ht))

private theorem prim_purge (ha : Primrec a) (hi : Primrec i) (hv : Primrec v) (ht : Primrec t) :
    Primrec₂ (fun z => purge W a (i z) (v z) (t z)) := by
  have h : PrimrecRel (fun r : ℕ × Mask => fun z => (response W a (i z) (v z) (t z) r.1).isSome = true) :=
    Primrec.eq.comp (option_isSome.comp (prim_response W ha (hi.comp snd) (hv.comp snd)
      (ht.comp snd) (fst.comp fst))) (const true)
  refine (h.listFilter.comp snd fst).to₂.of_eq ?_
  intro z l; simp [purge]

private theorem prim_spayments (hb : Primrec b) (hi : Primrec i) (hv : Primrec v)
    (hs : Primrec s) (hj : Primrec j) (ht : Primrec t) :
    Primrec (fun z => spayments W b (i z) (v z) (s z) (j z) (t z)) := by
  have hl := prim_masks.comp (snd.comp hs)
  exact list_flatMap (g := fun (z : X) (h : Mask) => spayList W b (i z) (v z) (s z).1
    ((s z).2.map Prod.snd) h (t z)) (prim_sslots.comp (snd.comp hs) hj)
    ((prim_spayList W hb).comp ((hi.comp fst).pair ((hv.comp fst).pair
      ((fst.comp (hs.comp fst)).pair ((hl.comp fst).pair (snd.pair (ht.comp fst)))))))

private theorem comp_install (hg : Computable G) (hi : Primrec i) (hv : Primrec v) (hs : Primrec s)
    (hj : Primrec j) (ht : Primrec t) (hq : Primrec q) :
    Computable (fun z => install W G (i z) (v z) (s z) (j z) (t z) (q z)) := by
  have hn := (prim_stampAt W).comp hi ht
  have hd := (prim_depth W).comp (hi.pair (hv.pair hj))
  have hh := prim_higher.comp (snd.comp hs) hj
  have hl := prim_lower.comp (snd.comp hs) hj
  have hp : Computable₂ (fun (z : X) x => G (true,i z,v z,q z,(s z).1,higher (s z).2 (j z),x)) :=
    hg.comp ((const true).pair ((hi.comp fst).pair ((hv.comp fst).pair ((hq.comp fst).pair
      ((fst.comp (hs.comp fst)).pair ((hh.comp fst).pair snd)))))).to_comp
  have hm := list_take.to_comp.comp (Computable.const 1) (comp_filter (prim_layerWords.comp hd) hp)
  have hx : Primrec₂ (fun (z : X) (l : List Word) => l.map fun x =>
      (j z,x,stampAt W (i z) (t z),lowerChunks (s z).2 (j z))) :=
    list_map (g := fun (z : X × List Word) (x : Word) => (j z.1,x,stampAt W (i z.1) (t z.1),lowerChunks (s z.1).2 (j z.1)))
      snd ((hj.comp (fst.comp fst)).pair (snd.pair ((hn.comp (fst.comp fst)).pair (hl.comp (fst.comp fst)))))
  refine ((nat_le.comp (nat_add.comp hd (const W.gap)) hn).decide.to_comp.cond (hx.to_comp.comp Computable.id hm) (Computable.const [])).of_eq ?_
  intro z; simp only [install,smenu,Bool.cond_decide,id_eq]

private theorem comp_renew (hg : Computable G) (hi : Primrec i) (hv : Primrec v) (hs : Primrec s)
    (hj : Primrec j) (ht : Primrec t) (hq : Primrec q) :
    Computable (fun z => renew W G (i z) (v z) (s z) (j z) (t z) (q z)) := by
  let u := fun z : X × ℕ × Mask => (false,i z.1,v z.1,q z.1,(s z.1).1,([] : List Mask),z.2.2.1)
  have hu : Primrec u := (const false).pair ((hi.comp fst).pair ((hv.comp fst).pair ((hq.comp fst).pair
    ((fst.comp (hs.comp fst)).pair ((const []).pair (fst.comp (snd.comp snd)))))))
  have hp : Computable₂ (fun (z : X) (r : ℕ × Mask) => decide (r.1 ≠ j z ∨ G (u (z,r)) = true)) := by
    have ne : PrimrecPred (fun z : X × ℕ × Mask => z.2.1 ≠ j z.1) :=
      (Primrec.eq.comp (fst.comp snd) (hj.comp fst)).not
    refine (Primrec.or.to_comp.comp ne.decide.to_comp (hg.comp hu.to_comp)).of_eq ?_
    intro z; simp
  have hl := snd.comp hs
  have he := Primrec.eq.comp (prim_sslots.comp hl hj) (const [])
  have hx := list_append.to_comp.comp (comp_install W hg hi hv hs hj ht hq) hl.to_comp
  refine (he.decide.to_comp.cond hx (comp_filter hl hp)).of_eq ?_
  intro z; simp only [renew,Bool.cond_decide,u]

private theorem comp_sadvance (hg : Computable G) (ha : Primrec a) (hb : Primrec b) (hi : Primrec i)
    (hv : Primrec v) (ht : Primrec t) (hs : Primrec s) :
    Computable (fun z => sadvance W G a b (i z) (v z) (t z) (s z)) := by
  have hj := fst.comp (unpair.comp ht)
  have hr := prim_response W ha hi hv ht hj
  have hq := option_getD.comp hr (const [])
  have hren := comp_renew W hg hi hv hs hj ht hq
  have hnext := (option_isSome.comp hr).to_comp.cond hren (snd.comp hs).to_comp
  refine ((list_append.comp (prim_spayments W hb hi hv hs hj ht) (fst.comp hs)).to_comp.pair
    ((prim_purge W ha hi hv (succ.comp ht)).to_comp.comp Computable.id hnext)).of_eq ?_
  intro z; simp only [sadvance,id_eq,cond_eq_ite]
end

theorem comp_sreplay (hG : Computable G) (ha : Primrec a) (hb : Primrec b) :
    Computable₂ (fun z : ℕ × Round => sreplay W G a b z.1 z.2) := by
  have hs : Computable₂ (fun (z : (ℕ × Round) × ℕ) (p : ℕ × SLedger) =>
      sadvance W G a b z.1.1 z.1.2 p.1 p.2) :=
    comp_sadvance W hG ha hb (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst)) (fst.comp snd) (snd.comp snd)
  refine (Computable.nat_rec Computable.snd (Computable.const ([],[])) hs).of_eq ?_
  rintro ⟨z,n⟩
  induction n with
  | zero => rfl
  | succ n ih => simp only [sreplay] at *; rw [← ih]

theorem re_sreplay (hG : Computable G) (ha : Primrec a) (hb : Primrec b) :
    REPred (fun z : ℕ × Round × Word => strials W (sreplay W G a b) z.1 z.2.1 z.2.2) ∧
    REPred (fun z : ℕ × Round × Word => scuts (sreplay W G a b) z.1 z.2.1 z.2.2) := by
  let Z := ℕ × Round × Word
  have hr := comp_sreplay W hG ha hb
  have hi : Primrec (fun z : Z => z.1) := fst
  have hv : Primrec (fun z : Z => z.2.1) := fst.comp snd
  have hy : Primrec (fun z : Z => z.2.2) := snd.comp snd
  have cut : PrimrecPred (fun z : Z × SLedger => z.1.2.2 ∈ z.2.1) :=
    prim_member.comp (hy.comp fst) (fst.comp snd)
  have trial : PrimrecPred (fun z : (Z × ℕ × Mask) × SLedger => z.1.2 ∈ z.2.2 ∧
      seligible W z.1.1.1 z.1.1.2.1 z.2.1 (z.2.2.map Prod.snd) z.1.2.2 z.1.1.2.2) :=
    (prim_member.comp (snd.comp fst) (snd.comp snd)).and
      ((prim_seligible W).comp ((hi.comp (fst.comp fst)).pair ((hv.comp (fst.comp fst)).pair
        ((fst.comp snd).pair ((prim_masks.comp (snd.comp snd)).pair
          ((snd.comp (snd.comp fst)).pair (hy.comp (fst.comp fst))))))))
  constructor
  · have ht : Primrec (fun z : Z × ℕ × ℕ × Mask => z.2.1) := fst.comp snd
    have hj : Primrec (fun z : Z × ℕ × ℕ × Mask => z.2.2) := snd.comp snd
    have hs := hr.comp ((hi.pair hv).comp fst).to_comp ht.to_comp
    have he := trial.decide.to_comp.comp ((fst.pair hj).to_comp.pair hs)
    refine (re_ex he.computablePred.to_re).of_eq ?_
    intro z; simp only [strials,Prod.exists]
  · have hs := hr.comp ((hi.pair hv).comp fst).to_comp Computable.snd
    have he := cut.decide.to_comp.comp (Computable.fst.pair hs)
    exact re_ex he.computablePred.to_re

#print axioms re_sreplay
end UniversalPrior.Masked
