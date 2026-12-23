module

public import ToTuring.Lib.Unary

/-! A finite-menu query. On failure it reports probes `z`. Each probe marks
all integer points following it through the gap before the next menu item. -/

@[expose] public section

namespace BSG

abbrev Menu := List ℕ

def InMenuRange (N : ℕ) (M : Menu) : Prop := ∀ y ∈ M, y ≤ N

def Gap (M : Menu) (z w : ℕ) : Prop := z < w ∧ ∀ y ∈ M, z < y → w < y

/-- On each failure the union of marked gaps hits a fixed, unknown, small set. -/
def Learnable (N K : ℕ) (query : Menu → Bool × List ℕ) : Prop :=
  ∃ W : List ℕ, W.length ≤ K ∧ ∀ M : Menu, InMenuRange N M → (query M).1 = false →
    (query M).2.length ≤ K ∧ ∃ w ∈ W, w ≤ N ∧ ∃ z ∈ (query M).2, Gap M z w

def Learner : Prop :=
  ∀ {α : Type} [Groundwork.Enc α] (N K : α → ℕ) (query : α × Menu → Bool × List ℕ),
    Groundwork.PolyT N → Groundwork.Unary K → Groundwork.PolyT query →
      ∃ choose : α → Menu, Groundwork.PolyT choose ∧
        ∀ x, Learnable (N x) (K x) (fun M => query (x, M)) →
          InMenuRange (N x) (choose x) ∧ (query (x, choose x)).1 = true

end BSG
