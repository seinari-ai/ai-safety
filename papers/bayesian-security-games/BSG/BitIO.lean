module

public import FormalConjecturesForMathlib.Computability.Complexity
public import ToTuring.Machine.Host
public import ToTuring.Lib.List1

/-! The bitstring interface to the polynomial-time fragment compiler. The host
reads the raw input once. A final loop strips the brackets of a reversed Boolean
list, restoring the output order as it pushes the bits onto the I/O stack. -/

@[expose] public section

namespace Groundwork

open BitstringEncoding

/-- A value presented to a fragment as the word of its canonical bitstring.
The domain enforces the same input promise as `TM2ComputableInPolyTime`. -/
structure Wire (α : Type) where
  val : α

instance {α : Type} [BitstringEncoding α] : Enc (Wire α) :=
  ⟨fun w => Enc.toV (bitEncode w.val)⟩

/-- Polynomial-time conversion between the public and internal representations. -/
class BitCodec (α : Type) [BitstringEncoding α] [Enc α] : Prop where
  read : PolyT (Wire.val (α := α))
  write : PolyT (bitEncode (α := α))

namespace Host
open TM Turing

private def payload : Sym → Option Bool
  | .bit b => some b
  | _ => none

private def emitQ : TM2.Stmt Γio Unit (Option Sym) :=
  .pop (some .main) (fun _ o => o) <|
    .branch Option.isSome
      (.branch (fun s => (s.bind payload).isSome)
        (.push none bitOf <| .load (fun _ => none) <| .goto fun _ => ())
        (.load (fun _ => none) <| .goto fun _ => ()))
      .halt

private def emit : FrIO := Frag.loop emitQ skip

private theorem emit_step (s : Sym) (m : List Sym) (w : List Bool) :
    TM2.stepAux emitQ none (withIO w (st (s :: m) [] [] [])) =
      ⟨some (), none, withIO ((payload s).toList ++ w) (st m [] [] [])⟩ := by
  cases s <;> simp [emitQ, TM2.stepAux, payload, bitOf]

private theorem emit_runs (m : List Sym) (w : List Bool) :
    emit.Runs none (withIO w (st m [] [] [])) (2 * m.length + 1)
      (withIO ((m.filterMap payload).reverse ++ w) (st [] [] [] [])) := by
  induction m generalizing w with
  | nil =>
    apply Frag.loop_runs_exit
    simp [emitQ, TM2.stepAux]
  | cons s m ih =>
    have h := Frag.loop_runs_iter (emit_step s m w) (skip_runs _) (ih _)
    rw [show 2 * (s :: m).length + 1 = 1 + 1 + (2 * m.length + 1) by
      rw [List.length_cons]; omega]
    cases s <;> simpa [List.filterMap_cons, payload, emit] using h

private theorem payload_wd (w : List Bool) : (wd w).filterMap payload = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [wd_cons, wd_bool, List.filterMap_cons, List.filterMap_append, payload, ih]

private theorem emit_within (w : List Bool) :
    emit.Within (withIO [] (st (wd w.reverse) [] [] [])) (2 * len w.reverse + 1)
      (withIO w (st [] [] [] [])) := by
  refine ⟨_, le_rfl, ?_⟩
  simpa only [len, payload_wd, List.reverse_reverse, List.append_nil] using emit_runs (wd w.reverse) []

open Polynomial in
/-- Execute a fragment on actual input and output bits, including the cost of
both conversions. The local register and all four work stacks finish empty. -/
theorem compileBits {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : PolyT fun w : Wire α => (bitEncode (f w.val)).reverse) :
    ComplexityTheory.IsPolyTime f := by
  obtain ⟨P, t, ht, _, run, size⟩ := hf.elim
  have bound : PB (fun n => 4 * n + 3 + t (3 * n + 2) + (2 * t (3 * n + 2) + 1)) := by
    have pt := ht.comp (((PB.const 3).mul PB.id').add (PB.const 2))
    exact ((((PB.const 4).mul PB.id').add (PB.const 3)).add pt).add
      (((PB.const 2).mul pt).add (PB.const 1))
  obtain ⟨c, hc⟩ := bound
  let H := (prologue.seq P.io).seq emit
  refine ⟨⟨⟨tmOf H, Equiv.refl _, Equiv.refl _⟩, C c * (X + 1) ^ c, fun a => ?_⟩⟩
  have body := within_io (run ⟨a⟩ [] [] [] []) []
  have hs := size ⟨a⟩
  have ln : len (Wire.mk a) = 3 * (bitEncode a).length + 2 := len_bools _
  rw [List.append_nil, List.append_nil, ln] at body
  rw [ln] at hs
  have all := ((prologue_within (bitEncode a)).seq body).seq (emit_within (bitEncode (f a)))
  refine Classical.choice (outputs_of_within (H := H) (all.mono ?_)
    (List.map_id _) (List.map_id _))
  change _ ≤ eval (bitEncode a).length (C c * (X + 1) ^ c)
  rw [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  apply le_trans _ (hc _)
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hs) 1) _

end Host

/-- Compile through the canonical `BitstringEncoding` instances. -/
theorem PolyT.toBitMachine {α β : Type} [Enc α] [Enc β] [BitstringEncoding α]
    [BitstringEncoding β] [BitCodec α] [BitCodec β] {f : α → β} (hf : PolyT f) :
    ComplexityTheory.IsPolyTime f :=
  Host.compileBits (BitCodec.write.comp (hf.comp BitCodec.read)).reverse

end Groundwork
