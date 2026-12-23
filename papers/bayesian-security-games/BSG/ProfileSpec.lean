module

public import BSG.Game
public import BSG.AuctionSpec
public import BSG.RecoverSpec

/-! The intermediate matrix holds joint attack masses. The defender plays
marginal coverages. Both lists are read with zero extension. -/

@[expose] public section

namespace BSG
open Arxiv.«2610.08796»

def gain (g : GameInput) (t : Fin g.numTargets) : ℚ :=
  (g.defenderPayoff t).2 - (g.defenderPayoff t).1

def cost (g : GameInput) (i : Fin g.numTypes) (t : Fin g.numTargets) (x : ℚ) : ℚ :=
  let a := g.attackerPayoff i t
  (-a.1) + (a.1 - a.2) * x

def Near (g : GameInput) (e : EquilibriumOutput) (eps : ℚ) : Prop :=
  let x (t : Fin g.numTargets) := e.1[t.val]?.getD 0
  let q (i : Fin g.numTypes) (t : Fin g.numTargets) := entry e.2 i t
  let pressure (t : Fin g.numTargets) := gain g t * load g.numTypes e.2 t
  (∀ t, 0 ≤ x t ∧ x t ≤ 1) ∧
  (∑ t, x t) ≤ (g.1 : ℚ) + eps ∧ (g.1 : ℚ) ≤ (∑ t, x t) + eps ∧
  (∀ i t, 0 ≤ q i t) ∧ (∀ i, (∑ t, q i t) = g.prior i) ∧
  (∀ i t s, 0 < q i t → cost g i t (x t) ≤ cost g i s (x s) + eps) ∧
  (∀ t s, 0 < x t → x s < 1 → pressure s ≤ pressure t + eps)

/-- Bit precision is a polynomial-time unary function of the game alone. -/
def ProfileReduction : Prop :=
  ∀ k recover, Recovery k recover →
    ∃ (bits : GameInput → ℕ) (correct : GameInput × EquilibriumOutput → EquilibriumOutput),
      Groundwork.Unary bits ∧ Groundwork.PolyT correct ∧
      ∀ g e, g.Valid → Near g e (1 / 2 ^ bits g) → g.IsBayesNash (correct (g, e))

end BSG
