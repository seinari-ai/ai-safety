module

public import BSG.BitCodec
public import BSG.RatEnc

/-! The public integer code is a pair of unsigned magnitudes, whereas the
fragment library uses sign and magnitude. For canonical rationals, both sides
use the actual numerator and denominator, so no normalization is necessary. -/

@[expose] public section

namespace Groundwork
namespace BitCodec
open PolyT

instance : BitCodec ℤ where
  read := by
    have h : PolyT fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) := by fun_prop
    refine of_wd (h.comp read) (fun w => Wire.mk (w.val.toNat, (-w.val).toNat))
      (fun _ => rfl) ?_
    intro w
    exact congrArg (wd (α := ℤ)) (by dsimp; omega)
  write := by
    have h : PolyT fun z : ℤ => (z.toNat, (-z).toNat) := by fun_prop
    exact (write (α := ℕ × ℕ)).comp h

instance : BitCodec ℚ where
  read := of_wd (read (α := ℤ × ℕ)) (fun w => Wire.mk (w.val.num, w.val.den))
    (fun _ => rfl) fun _ => rfl
  write := (write (α := ℤ × ℕ)).comp (repQ (id' (α := ℚ)))

end BitCodec

/-- Compile any polynomial-time fragment of the Bayesian security game solver's
signature to Mathlib's multi-stack Turing machine on the standard bitstrings. -/
theorem PolyT.bsg_machine
    {f : (ℕ × List (ℚ × ℚ) × List (ℚ × List (ℚ × ℚ))) → (List ℚ × List (List ℚ))}
    (h : PolyT f) : ComplexityTheory.IsPolyTime f :=
  h.toBitMachine

end Groundwork
