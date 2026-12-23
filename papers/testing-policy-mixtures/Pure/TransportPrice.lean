import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity.Finset

/-! Shared query scales for the stopped lower and bounded upper arguments. -/
namespace TransportGame.Pool
open Real
noncomputable section

def scale (d ε : ℝ) := max (d^(2/3:ℝ)/ε^(4/3:ℝ)) (√d/ε^2)

def goalScale (K d ε : ℝ) := max ((K*d^2)^(1/3:ℝ)/ε^(4/3:ℝ)) (√(K*d)/ε^2)

def priceL (a d ε : ℝ) := max (a/ε^2) (goalScale a d ε)

def signal (d ε T : ℝ) := min (T^2*ε^2/d) (min (T*√T*ε^2/√d) (T*ε))

end
end TransportGame.Pool
