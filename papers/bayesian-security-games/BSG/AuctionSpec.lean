module

public import BSG.RatEnc
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators

/-! A bid lists a buyer, a site, the cost to that buyer and the total site
load up to which the bid is acceptable. Bids with identical terms are allowed.
The highest quota at a site need not equal the total load. -/

@[expose] public section

namespace BSG

abbrev Bid := ℕ × ℕ × ℚ × ℚ
abbrev MatrixQ := List (List ℚ)

def entry (q : MatrixQ) (i j : ℕ) : ℚ := ((q[i]?).getD [])[j]?.getD 0

def load (n : ℕ) (q : MatrixQ) (j : ℕ) : ℚ := ∑ i : Fin n, entry q i j

/-- The number of sites is represented in unary. Each buyer has an always
acceptable bid, since the total demand is one. -/
abbrev AuctionInput := List ℚ × List Unit × List Bid

def AuctionValid (a : AuctionInput) : Prop :=
  (∀ i : Fin a.1.length, 0 ≤ a.1.get i) ∧
  (∑ i : Fin a.1.length, a.1.get i) = 1 ∧
  (∀ b ∈ a.2.2, b.1 < a.1.length ∧ b.2.1 < a.2.1.length ∧ 0 ≤ b.2.2.2) ∧
  (∀ i : Fin a.1.length, ∃ b ∈ a.2.2, b.1 = i.val ∧ 1 < b.2.2.2)

/-- The returned assignment clears the bids. Each occupied pair has a
feasible bid at least as cheap as every strictly available bid for its buyer. -/
def Clears (a : AuctionInput) (q : MatrixQ) : Prop :=
  (∀ (i : Fin a.1.length) (j : Fin a.2.1.length), 0 ≤ entry q i j) ∧
  (∀ i : Fin a.1.length, (∑ j : Fin a.2.1.length, entry q i j) = a.1.get i) ∧
  (∀ (i : Fin a.1.length) (j : Fin a.2.1.length), 0 < entry q i j →
    ∃ b ∈ a.2.2, b.1 = i.val ∧ b.2.1 = j.val ∧ load a.1.length q j ≤ b.2.2.2 ∧
      ∀ c ∈ a.2.2, c.1 = i.val → load a.1.length q c.2.1 < c.2.2.2 → b.2.2.1 ≤ c.2.2.1)

/-- A polynomial-time solver for finite menus. -/
def AuctionSolver (auction : AuctionInput → MatrixQ) : Prop :=
  Groundwork.PolyT auction ∧ ∀ a, AuctionValid a → Clears a (auction a)

end BSG
