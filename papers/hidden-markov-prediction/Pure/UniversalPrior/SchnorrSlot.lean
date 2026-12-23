import Pure.UniversalPrior.WeakRound

/-! A new higher-priority trial leaves all older, lower-priority chunks
untouched. Those exclusions stay fixed for the lifetime of the trial. -/
namespace UniversalPrior.Weak
abbrev Mask := Word × ℕ × List Word
abbrev SBatches := ℕ → Round → ℕ → List Mask

def masked (h : Mask) := opens (· ∈ h.2.2)
def sban (i : ℕ) (h : Mask) := ban i (h.1,h.2.1) \ masked h
def sclear (i : ℕ) (l : List Mask) : Set Path := {α | ∀ h ∈ l, α ∉ sban i h}
def sremnant (K : Event) (B : SBatches) (i : ℕ) (v : Round) :=
  zone K i v ∩ {α | ∀ j, α ∈ sclear i (B i v j)}

end UniversalPrior.Weak
