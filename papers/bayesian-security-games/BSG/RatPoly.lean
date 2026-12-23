module

public import BSG.RatEnc
public import BSG.RatGcd
public import Mathlib.Data.Rat.Floor

/-! Polynomial-time arithmetic on signed, reduced rational numbers. Every computed fraction
is returned in the canonical representation, including when dividing by zero. -/

@[expose] public section

namespace Groundwork.PolyT

variable {α : Type} [Enc α]

/-- For a negative dividend `-(k+1)` and positive divisor `d`, the Euclidean quotient is
`-(k/d + 1)`. This computes the result with a single natural division in either branch. -/
theorem edivNat {f : α → ℤ} {g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => f x / (g x : ℤ)) := by
  have h : PolyT (fun x => if g x = 0 then (0 : ℤ) else
      bif sgn (f x) then -((((f x).natAbs - 1) / g x + 1 : ℕ) : ℤ)
      else (((f x).natAbs / g x : ℕ) : ℤ)) :=
    ite' (decide_eq hg (const 0)) (const 0) <| cond' hf.sgn'
      (((hf.natAbs.sub (const 1)).div hg).add (const 1)).natCast.negZ
      (hf.natAbs.div hg).natCast
  refine h.congr fun x => ?_
  cases g x with
  | zero => simp
  | succ n =>
    cases f x with
    | ofNat m => simp [sgn, Int.natCast_ediv]
    | negSucc m =>
      simp only [Nat.succ_ne_zero, ite_false, sgn, Int.negSucc_lt_zero, decide_true,
        Bool.cond_true, Int.natAbs_negSucc]
      rfl

@[fun_prop] theorem divZ {f g : α → ℤ} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => f x / g x) := by
  have h := edivNat hf hg.natAbs
  refine (cond' hg.sgn' h.negZ h).congr fun x => ?_
  by_cases hneg : g x < 0
  · simp only [sgn, hneg, decide_true, Bool.cond_true,
      show ((g x).natAbs : ℤ) = -g x by omega, Int.ediv_neg, neg_neg]
  · simp only [sgn, hneg, decide_false, Bool.cond_false,
      show ((g x).natAbs : ℤ) = g x by omega]

@[fun_prop] theorem signZ {f : α → ℤ} (hf : PolyT f) :
    PolyT (fun x => (f x).sign) := by
  have h : PolyT (fun x => if f x = 0 then (0 : ℤ) else bif sgn (f x) then -1 else 1) := by
    exact ite' (decide_eq hf (const 0)) (const 0) (cond' hf.sgn' (const (-1)) (const 1))
  refine h.congr fun x => ?_
  rcases lt_trichotomy (f x) 0 with hneg | hz | hpos
  · simp [sgn, hneg, hneg.ne, Int.sign_eq_neg_one_of_neg hneg]
  · simp [hz]
  · simp [sgn, hpos.ne', hpos.not_gt, Int.sign_eq_one_of_pos hpos]

@[fun_prop] theorem mkRatQ {n : α → ℤ} {d : α → ℕ} (hn : PolyT n) (hd : PolyT d) :
    PolyT (fun x => mkRat (n x) (d x)) := by
  apply of_num_den
  · simp only [Rat.num_mkRat]; fun_prop
  · simp only [Rat.den_mkRat]; fun_prop

@[fun_prop] theorem intCastQ {z : α → ℤ} (hz : PolyT z) : PolyT (fun x => (z x : ℚ)) := by
  apply of_num_den
  · simp only [Rat.num_intCast]; exact hz
  · simp only [Rat.den_intCast]; exact const 1

@[fun_prop] theorem natCastQ {n : α → ℕ} (hn : PolyT n) : PolyT (fun x => (n x : ℚ)) :=
  hn.natCast.intCastQ.congr fun _ => Int.cast_natCast _

variable {f g : α → ℚ}

@[fun_prop] theorem decide_ltQ (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => decide (f x < g x)) :=
  (decide_ltZ (mulZ hf.num hg.den.natCast) (mulZ hg.num hf.den.natCast)).congr fun x => by
    rw [decide_eq_decide]; exact (Rat.lt_iff _ _).symm

@[fun_prop] theorem decide_leQ (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => decide (f x ≤ g x)) :=
  (decide_leZ (mulZ hf.num hg.den.natCast) (mulZ hg.num hf.den.natCast)).congr fun x => by
    rw [decide_eq_decide]; exact (Rat.le_iff _ _).symm

instance : EqT ℚ := ⟨by
  refine (decide_eq (repQ (fst id')) (repQ (snd id'))).congr fun p => ?_
  rw [decide_eq_decide, Prod.mk.injEq]
  exact ⟨fun h => Rat.ext h.1 h.2, fun h => by rw [h]; simp⟩⟩

@[fun_prop] theorem decide_eqQ (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => decide (f x = g x)) := decide_eq hf hg

@[fun_prop] theorem negQ (hf : PolyT f) : PolyT (fun x => -f x) := by
  apply of_num_den
  · simp only [Rat.num_neg_eq_neg_num]; exact hf.num.negZ
  · simp only [Rat.den_neg_eq_den]; exact hf.den

@[fun_prop] theorem invQ (hf : PolyT f) : PolyT (fun x => (f x)⁻¹) := by
  apply of_num_den
  · simp only [Rat.num_inv]; fun_prop
  · simp only [Rat.den_inv]
    exact ite' (decide_eq hf.num (const 0)) (const 1) hf.num.natAbs

@[fun_prop] theorem addQ (hf : PolyT f) (hg : PolyT g) : PolyT (fun x => f x + g x) := by
  simp only [Rat.add_def']; fun_prop

@[fun_prop] theorem subQ (hf : PolyT f) (hg : PolyT g) : PolyT (fun x => f x - g x) :=
  (hf.addQ hg.negQ).congr fun _ => (sub_eq_add_neg _ _).symm

@[fun_prop] theorem mulQ (hf : PolyT f) (hg : PolyT g) : PolyT (fun x => f x * g x) := by
  simp only [Rat.mul_def']; fun_prop

@[fun_prop] theorem divQ (hf : PolyT f) (hg : PolyT g) : PolyT (fun x => f x / g x) :=
  (hf.mulQ hg.invQ).congr fun _ => (div_eq_mul_inv _ _).symm

@[fun_prop] theorem minQ (hf : PolyT f) (hg : PolyT g) : PolyT (fun x => min (f x) (g x)) :=
  (ite' (hf.decide_leQ hg) hf hg).congr fun _ => (min_def _ _).symm

@[fun_prop] theorem maxQ (hf : PolyT f) (hg : PolyT g) : PolyT (fun x => max (f x) (g x)) :=
  (ite' (hf.decide_leQ hg) hg hf).congr fun _ => (max_def _ _).symm

@[fun_prop] theorem floorQ (hf : PolyT f) : PolyT (fun x => ⌊f x⌋) :=
  (edivNat hf.num hf.den).congr fun _ => Rat.floor_def'.symm

@[fun_prop] theorem ceilQ (hf : PolyT f) : PolyT (fun x => ⌈f x⌉) :=
  (edivNat hf.num.negZ hf.den).negZ.congr fun _ => (Rat.ceil_def' _).symm

@[fun_prop] theorem natFloorQ (hf : PolyT f) : PolyT (fun x => ⌊f x⌋₊) :=
  hf.floorQ.toNat.congr fun _ => Int.floor_toNat _

@[fun_prop] theorem natCeilQ (hf : PolyT f) : PolyT (fun x => ⌈f x⌉₊) :=
  hf.ceilQ.toNat.congr fun _ => Int.ceil_toNat _

end Groundwork.PolyT
