import Pure.UniversalPrior.MaskedCharge
import Pure.UniversalPrior.Ledger

namespace UniversalPrior.Masked
open Weak

theorem funding (w : System) {T K : Event} (h : Legal w T K)
    (ht : REPred (fun z : ℕ × Round × Word => T z.1 z.2.1 z.2.2))
    (hk : REPred (fun z : ℕ × Round × Word => K z.1 z.2.1 z.2.2)) :
    ∃ V : ℕ → Word → ℝ, Lower (fun z : ℕ × Word => V z.1 z.2) ∧ (∀ i, Semimeasure (V i)) ∧
      ∀ i v y, reach w K i v → T i v y →
        scale w i v.2 * w.μ (y++[!w.x]) ≤ V i (y++[!w.x]) := by
  obtain ⟨V,hl,hs,hv⟩ := Ledger.funding_both w h ht hk
  exact ⟨V,hl,hs,fun i v y hr hy => hv i v y hr hy _ (.inr rfl)⟩

#print axioms funding
end UniversalPrior.Masked
