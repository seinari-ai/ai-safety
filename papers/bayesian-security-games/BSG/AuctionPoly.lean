module

public import BSG.AuctionData

/-! Machine-time proof, including a uniform bound on all intermediate words for
arbitrary input lists. -/

@[expose] public section
namespace BSG.Auction
open Groundwork

section
variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]
  {a : α → Input} {f : α → Flow} {i j : α → ℕ}

@[fun_prop] theorem poly_indices {l : α → List β} (hl : PolyT l) :
    PolyT fun x => indices (l x) := PolyT.range (Unary.of_length hl)

@[fun_prop] theorem poly_tab {l : α → List β} {g : α → ℕ → γ} (hl : PolyT l)
    (hg : PolyT fun p : α × ℕ => g p.1 p.2) : PolyT fun x => tab (l x) (g x) :=
  PolyT.map (f := g) hg (poly_indices hl)

@[fun_prop] theorem poly_val (hf : PolyT f) (hi : PolyT i) :
    PolyT fun x => val (f x) (i x) := hf.getD hi (PolyT.const 0)

@[fun_prop] theorem poly_bid (ha : PolyT a) (hi : PolyT i) :
    PolyT fun x => bid (a x) (i x) := ha.snd.snd.getD hi (PolyT.const _)

@[fun_prop] theorem poly_denoms (ha : PolyT a) : PolyT fun x => denoms (a x) := by
  unfold denoms; fun_prop

@[fun_prop] theorem poly_spent (ha : PolyT a) (hf : PolyT f) (hi : PolyT i) :
    PolyT fun x => spent (a x) (f x) (i x) := by
  unfold spent margin buyer; fun_prop

@[fun_prop] theorem poly_used (ha : PolyT a) (hf : PolyT f) (hi : PolyT i) :
    PolyT fun x => used (a x) (f x) (i x) := by
  unfold used margin site; fun_prop

@[fun_prop] theorem poly_cells (ha : PolyT a) (hf : PolyT f) (hi : PolyT i) (hj : PolyT j) :
    PolyT fun x => cells (a x) (f x) (i x) (j x) := by
  unfold cells buyer site; fun_prop

@[fun_prop] theorem poly_output (ha : PolyT a) (hf : PolyT f) :
    PolyT fun x => output (a x) (f x) := by
  unfold output; fun_prop

@[fun_prop] theorem poly_lacking (ha : PolyT a) (hf : PolyT f) :
    PolyT fun x => lacking (a x) (f x) := by
  refine PolyT.filter (f := fun x i => decide (spent (a x) (f x) i < demand (a x) i)) ?_ (poly_indices ha.fst)
  exact PolyT.decide_ltQ (poly_spent (ha.comp PolyT.id'.fst) (hf.comp PolyT.id'.fst) PolyT.id'.snd)
    (poly_val (ha.fst.comp PolyT.id'.fst) PolyT.id'.snd)

@[fun_prop] theorem poly_first (ha : PolyT a) (hf : PolyT f) :
    PolyT fun x => first (a x) (f x) := (poly_lacking ha hf).headD (PolyT.const 0)

@[fun_prop] theorem poly_allowed (ha : PolyT a) (hf : PolyT f) :
    PolyT fun x => allowed (a x) (f x) := by
  have hl := poly_indices ha.snd.snd
  have h1 := ha.comp (PolyT.id' (α := α × ℕ)).fst
  have h2 := hf.comp (PolyT.id' (α := α × ℕ)).fst
  have hk := (PolyT.id' (α := α × ℕ)).snd
  have hb := poly_bid h1 hk
  have hu := poly_used h1 h2 hb.snd.fst
  have hq := hb.snd.snd.snd
  have hc := (PolyT.id' (α := (α × ℕ) × ℕ)).fst
  have hd := poly_bid (h1.comp hc) (PolyT.id'.snd)
  have hv := poly_used (h1.comp hc) (h2.comp hc) hd.snd.fst
  have hx := (hd.fst.decide_ne (hb.fst.comp hc)).decide_or
    ((hv.decide_ltQ hd.snd.snd.snd).decide_not.decide_or
      ((hb.snd.snd.fst.comp hc).decide_leQ hd.snd.snd.fst))
  have hall := PolyT.all (f := fun z : α × ℕ => fun c => decide (buyer (a z.1) c ≠ buyer (a z.1) z.2 ∨
    ¬Free (a z.1) (f z.1) c ∨ cost (a z.1) z.2 ≤ cost (a z.1) c)) hx (poly_indices h1.snd.snd)
  exact PolyT.filter (f := fun x k => (decide (Free (a x) (f x) k) && (ids (a x)).all fun c =>
    decide (buyer (a x) c ≠ buyer (a x) k ∨ ¬Free (a x) (f x) c ∨ cost (a x) k ≤ cost (a x) c)) ||
      decide (Tight (a x) (f x) k))
    (((hu.decide_ltQ hq).and' hall).or' ((hu.decide_eq hq).decide_and
      ((PolyT.const 0).decide_ltQ (poly_val h2 hk)))) hl

@[fun_prop] theorem poly_walk (ha : PolyT a) (hf : PolyT f) :
    PolyT fun x => walk (a x) (f x) := by
  refine poly_route (s := fun x => srcV (a x) (f x)) (t := fun x => dstV (a x) (f x))
    (poly_allowed ha hf) ?_ ?_ (PolyT.prodMk (PolyT.const false) (poly_first ha hf))
  · unfold srcV Free buyer site quota; fun_prop
  · unfold dstV Free buyer site quota; fun_prop

@[fun_prop] theorem poly_limits (ha : PolyT a) (hf : PolyT f) :
    PolyT fun x => limits (a x) (f x) := by
  have h1 := ha.comp (PolyT.id' (α := α × ℕ)).fst
  have h2 := hf.comp (PolyT.id' (α := α × ℕ)).fst
  have hk := (PolyT.id' (α := α × ℕ)).snd
  have hb := poly_bid h1 hk
  have hu := poly_used h1 h2 hb.snd.fst
  have hq := hb.snd.snd.snd
  have hw := poly_walk ha hf
  have hz := poly_first ha hf
  have hqf := PolyT.filter (f := fun x k => decide (site (a x) k = lastSite (a x) (f x) ∧ Free (a x) (f x) k))
    ((hb.snd.fst.decide_eq (poly_walk h1 h2).snd.snd).decide_and (hu.decide_ltQ hq))
    (poly_indices ha.snd.snd)
  have htf := PolyT.filter (f := fun x k => decide (¬Free (a x) (f x) k)) (hu.decide_ltQ hq).decide_not hw.fst
  have hm := PolyT.map (f := fun x k => quota (a x) k - used (a x) (f x) (site (a x) k)) (hq.subQ hu) hqf
  exact PolyT.append (PolyT.ite' hw.snd.fst.decide_eq_true
    (((poly_val ha.fst hz).subQ (poly_spent ha hf hz)).cons' hm) (PolyT.const []))
    (PolyT.map (f := fun x => val (f x)) (poly_val h2 hk) htf)

@[fun_prop] theorem poly_least (hf : PolyT f) : PolyT fun x => least (f x) := by
  unfold least; fun_prop

@[fun_prop] theorem poly_diff (ha : PolyT a) (hf : PolyT f) (hi : PolyT i) :
    PolyT fun x => diff (a x) (f x) (i x) := by
  unfold diff Free path site quota; fun_prop

@[fun_prop] theorem poly_augment (ha : PolyT a) (hf : PolyT f) :
    PolyT fun x => augment (a x) (f x) := by
  unfold augment; fun_prop

theorem unary_bound (ha : PolyT a) : Unary fun x => bound (a x) :=
  ((Unary.of_length ha.snd.snd).mul
    (((Unary.const 2).mul (poly_denoms ha).unary_len).add (Unary.const 7))).add (Unary.const 2)

theorem unary_fuel (ha : PolyT a) : Unary fun x => fuel (a x) :=
  (Unary.of_length ha.fst).add ((Unary.const 2).mul (Unary.of_length ha.snd.snd))

@[fun_prop] theorem poly_step (ha : PolyT a) (hf : PolyT f) :
    PolyT fun x => step (a x) (f x) := by
  have hl := (poly_augment ha hf).unary_len.poly
  have hb := (unary_bound ha).poly
  unfold step; fun_prop
end

theorem run_size (a : Input) (n : ℕ) : len (run a n) ≤ bound a := by
  induction n with
  | zero => simp [run, bound, len_nil]
  | succ n ih =>
    rw [run, step]
    split
    · exact ih
    split
    · assumption
    · simp [bound, len_nil]

theorem poly_solve : PolyT solve := by
  have hr : PolyT fun a => run a (fuel a) :=
    PolyT.boundedRec (f := run) (g := fun a f _ => step a f) (unary_fuel PolyT.id')
      (PolyT.const []) (by fun_prop) (fun _ _ => rfl) (unary_bound PolyT.id')
      (fun a i _ => run_size a i)
  exact poly_output PolyT.id' hr

end BSG.Auction
