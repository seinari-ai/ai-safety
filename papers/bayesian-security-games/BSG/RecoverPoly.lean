module

public import BSG.RatBounds
public import BSG.RecoverPolyMat

/-! Polynomial-time local correction on rational lists. The denominator-clearing,
Gram construction and final checks are list maps, products and sums. The two searches
have unary indices, so both the precision and the adjugate recursion are affordable. -/

@[expose] public section
namespace BSG
open Groundwork

variable {α : Type} [Enc α] {r : α → Row} {x : α → List ℚ}

@[fun_prop] theorem poly_rowEval (hr : PolyT r) (hx : PolyT x) :
    PolyT fun p => rowEval (r p) (x p) := by
  unfold rowEval
  exact PolyT.sumQ (PolyT.zipWith (f := fun _ a b => a * b)
    (PolyT.id'.snd.fst.mulQ PolyT.id'.snd.snd) hr.fst hx)

namespace Correction

variable {rs : α → List Row} {δ : α → ℚ} {i j : α → ℕ}

@[fun_prop] theorem poly_scale (hr : PolyT r) : PolyT fun p => scale (r p) := by
  unfold scale; fun_prop

@[fun_prop] theorem poly_row (hrs : PolyT rs) (hi : PolyT i) :
    PolyT fun p => row (rs p) (i p) := by unfold row; fun_prop

@[fun_prop] theorem poly_factor (hx : PolyT x) (hδ : PolyT δ) (hr : PolyT r) :
    PolyT fun p => factor (x p) (δ p) (r p) := by
  have he := hr.snd.subQ (poly_rowEval hr hx)
  exact PolyT.ite' (PolyT.decide_and (hδ.negQ.decide_leQ he) (he.decide_leQ hδ))
    (poly_scale hr) (PolyT.const 0)

@[fun_prop] theorem poly_val (hx : PolyT x) (hi : PolyT i) :
    PolyT fun p => val (x p) (i p) := by unfold val; fun_prop

@[fun_prop] theorem poly_coeffs (hrs : PolyT rs) (hx : PolyT x) (hδ : PolyT δ) :
    PolyT fun p => coeffs (rs p) (x p) (δ p) := by
  unfold coeffs
  refine poly_tab (Unary.of_length hrs) (Unary.of_length hx) ?_
  have hr := poly_row (hrs.comp (PolyT.id' (α := (α × ℕ) × ℕ)).fst.fst) PolyT.id'.fst.snd
  exact ((poly_factor (hx.comp PolyT.id'.fst.fst) (hδ.comp PolyT.id'.fst.fst) hr).natCastQ.mulQ
    (poly_val hr.fst PolyT.id'.snd)).num

@[fun_prop] theorem poly_err (hrs : PolyT rs) (hx : PolyT x) (hδ : PolyT δ) (hi : PolyT i) :
    PolyT fun p => err (rs p) (x p) (δ p) (i p) := by
  unfold err; fun_prop

theorem poly_gram {n m : α → ℕ} {A : α → Mat} (hn : Unary n) (hm : Unary m) (hA : PolyT A) :
    PolyT fun p => gram (n p) (m p) (A p) := by
  unfold gram
  refine poly_tab hn hn ?_
  refine poly_dot (hm.comp PolyT.id'.fst.fst) ?_
  exact PolyT.mulZ
    (poly_atZ (hA.comp PolyT.id'.fst.fst.fst) PolyT.id'.fst.fst.snd PolyT.id'.snd)
    (poly_atZ (hA.comp PolyT.id'.fst.fst.fst) PolyT.id'.fst.snd PolyT.id'.snd)

private theorem poly_dotQ {n : α → ℕ} {f : α → ℕ → ℚ} (hn : Unary n)
    (hf : PolyT fun p : α × ℕ => f p.1 p.2) :
    PolyT fun p => ((List.range (n p)).map (f p)).sum :=
  PolyT.sumQ (PolyT.map (f := f) hf (PolyT.range hn))

theorem poly_candidate (hrs : PolyT rs) (hx : PolyT x) (hδ : PolyT δ) (hj : Unary j) :
    PolyT fun p => candidate (rs p) (x p) (δ p) (j p) := by
  have hn := Unary.of_length hrs
  have hm := Unary.of_length hx
  have hA := poly_coeffs hrs hx hδ
  have hC := poly_gram hn hm hA
  have hB := poly_adj hn hC hj
  have ht := poly_tr hn (poly_mul hn hC hB)
  have hc := (hj.poly.natCastQ.addQ (PolyT.const 1)).divQ ht.intCastQ
  unfold candidate
  dsimp only
  refine PolyT.map (l := fun p => List.range (x p).length) ?_ (PolyT.range hm)
  refine PolyT.addQ (poly_val (hx.comp PolyT.id'.fst) PolyT.id'.snd)
    (PolyT.mulQ (hc.comp PolyT.id'.fst) ?_)
  refine poly_dotQ (hn.comp PolyT.id'.fst) ?_
  refine PolyT.mulQ (poly_atZ (hA.comp PolyT.id'.fst.fst) PolyT.id'.snd PolyT.id'.fst.snd).intCastQ ?_
  refine poly_dotQ (hn.comp PolyT.id'.fst.fst) ?_
  exact PolyT.mulQ (poly_atZ (hB.comp PolyT.id'.fst.fst.fst) PolyT.id'.fst.snd PolyT.id'.snd).intCastQ
    (poly_err (hrs.comp PolyT.id'.fst.fst.fst) (hx.comp PolyT.id'.fst.fst.fst)
      (hδ.comp PolyT.id'.fst.fst.fst) PolyT.id'.snd)

theorem poly_radius (k : ℕ) (hrs : PolyT rs) (hi : Unary i) :
    PolyT fun p => radius k (rs p) (i p) := by
  have he := ((hrs.unary_len.add (Unary.const 2)).powConst k).mul hi
  refine (PolyT.divQ (PolyT.const 1) (PolyT.two_pow he).natCastQ).congr fun p => ?_
  simp only [radius, Nat.cast_pow, Nat.cast_ofNat]

@[fun_prop] theorem poly_choices (k : ℕ) (hrs : PolyT rs) (hx : PolyT x) :
    PolyT fun p => choices k (rs p) (x p) := by
  have hn := (Unary.of_length hrs).add (Unary.const 1)
  simp only [choices, List.flatMap_def]
  refine PolyT.cons' hx (PolyT.flatten (PolyT.mapRangeUnary hn ?_))
  intro hi
  have hd := poly_radius k (hrs.comp PolyT.id'.fst) (hi.add (Unary.const 1))
  refine PolyT.mapRangeUnary (hn.comp PolyT.id'.fst) ?_
  intro hj
  exact poly_candidate (hrs.comp PolyT.id'.fst.fst) (hx.comp PolyT.id'.fst.fst)
    (hd.comp PolyT.id'.fst) hj

/-- The correction search is a polynomial-time machine for each fixed exponent. -/
theorem poly_run (k : ℕ) : PolyT (run k) := by
  unfold run
  fun_prop

end Correction
end BSG
