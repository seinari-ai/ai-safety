module

public import BSG.RatEnc
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Local correction of approximate rational solutions, given linear inequalities.
The radius depends on the inequalities, never on the approximate solution. -/

@[expose] public section

namespace BSG

abbrev Row := List ℚ × ℚ

def rowEval (r : Row) (x : List ℚ) : ℚ := (List.zipWith (· * ·) r.1 x).sum

def Fits (rows : List Row) (x : List ℚ) (eps : ℚ) : Prop :=
  ∀ r ∈ rows, rowEval r x ≤ r.2 + eps

/-- A uniform polynomial exponent lets callers select precision before learning
which subset of the inequalities needs to be active. -/
def Recovery (k : ℕ) (recover : (List Row × List ℚ) → List ℚ) : Prop :=
  Groundwork.PolyT recover ∧
    ∀ (rows : List Row) (x : List ℚ), (∀ r ∈ rows, r.1.length = x.length) →
      Fits rows x (1 / 2 ^ ((Groundwork.len rows + 2) ^ k)) →
      (recover (rows, x)).length = x.length ∧ Fits rows (recover (rows, x)) 0

end BSG
