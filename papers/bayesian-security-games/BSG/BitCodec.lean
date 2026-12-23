module

public import BSG.BitIO
public import ToTuring.Lib.List2
public import Mathlib.Data.Num.Lemmas

/-! Canonical binary naturals and the self-delimiting product/list grammar.
One scan produces all complete blocks. For a pair the first such block determines
the exact offset of the untouched second component even when it is unframed. -/

@[expose] public section

namespace Groundwork.BitCodec
open BitstringEncoding Computability PolyT

private theorem encodePos_bits (p : PosNum) : encodePosNum p = Nat.bits (p : ℕ) := by
  induction p with
  | one => exact Nat.one_bits.symm
  | bit0 p ih =>
    rw [PosNum.cast_bit0, ← two_mul, Nat.bit0_bits _ (PosNum.to_nat_pos p).ne', ← ih]
    rfl
  | bit1 p ih =>
    rw [PosNum.cast_bit1, ← two_mul, Nat.bit1_bits, ← ih]
    rfl

theorem encodeNat_bits (n : ℕ) : bitEncode n = Nat.bits n := by
  change encodeNum (n : Num) = _
  rw [← Num.to_of_nat n]
  rw [Num.of_to_nat]
  cases (n : Num) with
  | zero => exact Nat.zero_bits.symm
  | pos p => exact encodePos_bits p

instance : BitCodec ℕ where
  read := of_wd (id' (α := ℕ)) Wire.val (fun ⟨n⟩ => by
    change wd (Nat.bits n) = wd (bitEncode n)
    rw [encodeNat_bits]) fun _ => rfl
  write := (bits id').congr fun n => (encodeNat_bits n).symm

private theorem delimit_poly : PolyT delimit := by
  have h : PolyT fun l : List Bool => l.flatMap (fun b => [true, b]) ++ [false] := by fun_prop
  exact h.congr fun l => by
    induction l with
    | nil => rfl
    | cons b l ih => simp [delimit, ih]

private abbrev State := Bool × List Bool × List (List Bool)

/-- The flag distinguishes payload from control. Both accumulators are stacks. -/
private def scan (s : State) (b : Bool) : State :=
  bif s.1 then (false, b :: s.2.1, s.2.2)
  else bif b then (true, s.2) else (false, [], s.2.1.reverse :: s.2.2)

private def blocks (l : List Bool) : List (List Bool) :=
  (l.foldl scan (false, [], [])).2.2.reverse

private theorem blocks_poly : PolyT blocks := by
  have h : PolyT (fun l : List Bool => l.foldl scan (false, [], [])) := by
    refine foldl_add (g := fun _ => scan) id' (const _) (by unfold scan; fun_prop)
      ⟨_, PB.const 4, ?_⟩
    rintro _ ⟨q, a, r⟩ b _
    cases q <;> cases b <;>
      simp [scan, len_pair, len_cons, len_nil, len_bool, len_bools] <;> omega
  exact h.snd.snd.reverse

private theorem scan_delimit (l a : List Bool) (r : List (List Bool)) :
    (delimit l).foldl scan (false, a, r) = (false, [], (a.reverse ++ l) :: r) := by
  induction l generalizing a with
  | nil => simp [delimit, scan]
  | cons b l ih =>
    change (delimit l).foldl scan (false, b :: a, r) = _
    rw [ih]; simp

private theorem scan_suffix (l : List Bool) (q : Bool) (a : List Bool) (r u : List (List Bool)) :
    (l.foldl scan (q, a, r ++ u)).2.2 = (l.foldl scan (q, a, r)).2.2 ++ u := by
  induction l generalizing q a r with
  | nil => rfl
  | cons b l ih =>
    cases q <;> cases b <;> simp only [List.foldl_cons, scan, Bool.cond_true, Bool.cond_false, ← List.cons_append] <;>
      exact ih _ _ _

private theorem blocks_cons (a l : List Bool) : blocks (delimit a ++ l) = a :: blocks l := by
  unfold blocks
  rw [List.foldl_append, scan_delimit]
  simpa using congrArg List.reverse (scan_suffix l false [] [] [a])

private def split (l : List Bool) : List Bool × List Bool :=
  let a := (blocks l).headD []
  (a, l.drop (delimit a).length)

private theorem split_poly : PolyT split := by
  have h := blocks_poly.headD (const [])
  exact h.prodMk ((delimit_poly.comp h).length.drop id')

private theorem split_eq (a l : List Bool) : split (delimit a ++ l) = (a, l) := by
  simp [split, blocks_cons]

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem readPair : PolyT (fun w : Wire (α × β) => (Wire.mk w.val.1, Wire.mk w.val.2)) := by
  refine of_wd split_poly (fun w => bitEncode w.val) (fun _ => rfl) ?_
  rintro ⟨a, b⟩
  change _ = wd (split (delimit (bitEncode a) ++ bitEncode b))
  rw [split_eq]
  rfl

private theorem readList : PolyT (fun w : Wire (List α) => w.val.map Wire.mk) := by
  refine of_wd blocks_poly (fun w => bitEncode w.val) (fun _ => rfl) ?_
  rintro ⟨l⟩
  change wd (l.map Wire.mk) = wd (blocks (bitEncode l))
  induction l with
  | nil => rfl
  | cons a l ih =>
    change wd (Wire.mk a :: l.map Wire.mk) = wd (blocks (delimit (bitEncode a) ++ bitEncode l))
    rw [blocks_cons, wd_cons, wd_cons, ih]
    rfl

variable [Enc α] [Enc β] [BitCodec α] [BitCodec β]

instance : BitCodec (α × β) where
  read := (read.comp readPair.fst).prodMk (read.comp readPair.snd)
  write := (delimit_poly.comp (write.comp id'.fst)).append (write.comp id'.snd)

instance : BitCodec (List α) where
  read := by
    have h := PolyT.map (f := fun (_ : Wire (List α)) (z : Wire α) => z.val)
      (read.comp id'.snd) readList
    exact h.congr fun w => by simp [List.map_map, Function.comp_def]
  write := by
    have h := PolyT.map (f := fun (_ : List α) (z : α) => bitEncode z)
      (write.comp id'.snd) id'
    exact (PolyT.map (f := fun _ => delimit) (delimit_poly.comp id'.snd) h).flatten

end Groundwork.BitCodec
