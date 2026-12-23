import Pure.UniversalPrior.RawChoice
import Pure.UniversalPrior.Reach

namespace UniversalPrior.Atomless
open scoped Classical
abbrev Node := Word × (ℕ × ℕ) × ℕ
abbrev Pick := ℕ → Word → Plan → Prop
abbrev Rate := ℕ → Word → Word → (ℕ × ℕ) → (ℕ × ℕ) → Prop
abbrev Race := ℕ × Node × Plan → Prop

def Edge (P : Pick) (D : Rate) (L R : Race) (i : ℕ) (v z : Node) : Prop :=
  ∃ p, P (2*i) v.1 p ∧
    (z = (p.2.2.1,v.2) ∨
     (L (i,v,p) ∧ z.1 ∈ p.2.2.2 ∧ z.2 = v.2) ∨
     (R (i,v,p) ∧ D (2*i) v.1 (p.1++[!p.2.1]) v.2.1 z.2.1 ∧
      z.1 = p.1++[!p.2.1] ∧ z.2.2 = v.2.2 - 1))

noncomputable def Mark (μ : Word → ℝ) (P : Pick) (i : ℕ) (v : Node) (y : Word) : ℝ :=
  if ∃ p, P (2*i) v.1 p ∧ p.1 = y then val v.2.1 * μ y else 0

end UniversalPrior.Atomless
