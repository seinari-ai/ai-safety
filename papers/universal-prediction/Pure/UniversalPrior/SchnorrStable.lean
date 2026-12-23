import Pure.UniversalPrior.SchnorrPermanent
import Pure.UniversalPrior.SchnorrMenu

/-! At a true stage an undefined oracle request has no answer. -/
namespace UniversalPrior.Weak
open Filter Oracle

def Sound (a : Program) := ∀ j n, (∃ l, ∀ᶠ s in atTop, a ((j,n),s) = some l) ∨
  ∀ s, TrueStage s → a ((j,n),s) = none


end UniversalPrior.Weak
