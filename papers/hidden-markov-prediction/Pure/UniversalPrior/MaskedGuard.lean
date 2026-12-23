import Pure.UniversalPrior.Masked
import Pure.UniversalPrior.SchnorrMenu

namespace UniversalPrior.Masked
open Weak
abbrev Input := ℕ × Round × List Word × List Word × List Mask × Word
abbrev Check := Bool × Input → Bool

def fit (w : System) (z : Input) (d : ℝ) :=
  let x := z.2.2.2.2.2
  0 < w.μ x ∧
  (1-w.slack z.1/d) * mass w (Weak.cyl x) ≤
    mass w (((closedList z.2.2.1 ∩ localZone z.2.1 z.2.2.2.1) ∩ sclear w z.1 z.2.2.2.2.1) ∩ Weak.cyl x)

structure Guard (w : System) (g : Check) : Prop where
  accept : ∀ z, fit w z 16 → g (true,z) = true
  sound : ∀ z, g (true,z) = true → fit w z 8
  retain : ∀ z, fit w z 8 → g (false,z) = true
  high : ∀ z, g (false,z) = true → fit w z 4

end UniversalPrior.Masked
