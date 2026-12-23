import Pure.UniversalPrior.Hidden
import Pure.UniversalPrior.RawEffective

/-! Finite difference levels, with the first positive answer counted as
one change from false. The probes are uniformly enumerable and nested. -/
namespace UniversalPrior.Hidden

def Budget (k : ℕ → ℕ) (A : ℕ → Prop) := ∃ P : ℕ → ℕ → Prop,
  REPred (fun z : ℕ × ℕ => P z.1 z.2) ∧ (∀ x i, P x (i+1) → P x i) ∧
  (∀ x, ¬ P x (k x)) ∧ ∀ x, A x ↔ ∃ i : ℕ, P x (2*i) ∧ ¬ P x (2*i+1)

abbrev Level (k : ℕ) := Budget (fun _ => k)

def OmegaCE (A : ℕ → Prop) := ∃ k, Computable k ∧ Budget k A

end UniversalPrior.Hidden
