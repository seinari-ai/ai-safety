module

public import ToTuring.Lib.Int
public import Mathlib.Algebra.Field.Rat

/-! Rationals use the pair of the signed numerator and positive denominator in lowest terms. -/

@[expose] public section

namespace Groundwork

instance : Enc ℚ := ⟨fun q => Enc.toV (q.num, q.den)⟩

theorem wd_rat (q : ℚ) : wd q = wd (q.num, q.den) := rfl

theorem len_rat (q : ℚ) : len q = len q.num + len q.den + 2 := len_pair q.num q.den

theorem len_rat_size (q : ℚ) :
    len q = 3 * (Nat.size q.num.natAbs + Nat.size q.den) + 9 := by
  rw [len_rat, len_int, len_nat]; omega

theorem len_num_le (q : ℚ) : len q.num ≤ len q := by rw [len_rat]; omega

theorem len_den_le (q : ℚ) : len q.den ≤ len q := by rw [len_rat]; omega

namespace PolyT

variable {α : Type} [Enc α] {f : α → ℚ}

theorem repQ (hf : PolyT f) : PolyT (fun x => ((f x).num, (f x).den)) :=
  of_wd hf id (fun _ => rfl) fun _ => rfl

@[fun_prop] theorem num (hf : PolyT f) : PolyT (fun x => (f x).num) := (repQ hf).fst

@[fun_prop] theorem den (hf : PolyT f) : PolyT (fun x => (f x).den) := (repQ hf).snd

theorem of_num_den (hn : PolyT (fun x => (f x).num)) (hd : PolyT (fun x => (f x).den)) :
    PolyT f := of_wd (hn.prodMk hd) id (fun _ => rfl) fun _ => rfl

end PolyT
end Groundwork
