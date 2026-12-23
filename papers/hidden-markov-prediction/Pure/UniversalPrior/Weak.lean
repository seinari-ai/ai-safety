import Pure.UniversalPrior.RawEffective
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Measure.Real

/-! Cantor space with the fair Bernoulli law. Weak 2-randomness is avoidance
of all null intersections of uniformly effectively open classes. -/
namespace UniversalPrior.Weak
open MeasureTheory ProbabilityTheory
abbrev Path := ℕ → Bool
noncomputable def bit : Measure Bool := bernoulliMeasure true false ⟨1/2,by constructor <;> norm_num⟩
instance : IsProbabilityMeasure bit := by unfold bit; infer_instance
noncomputable def coin : Measure Path := Measure.infinitePi (fun _ : ℕ => bit)
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance
noncomputable def mass (S : Set Path) : ℝ := coin.real S
def cyl (w : Word) : Set Path := {α | pref α w.length = w}
def opens (U : Word → Prop) : Set Path := {α | ∃ x, U x ∧ α ∈ cyl x}
def ClosedCode (P : Set Path) : Prop := ∃ U : Word → Prop, REPred U ∧ P = (opens U)ᶜ

def WeakTwo (α : Path) : Prop := ∀ U : ℕ → Word → Prop,
  REPred (fun z : ℕ × Word => U z.1 z.2) → mass (⋂ n, opens (U n)) = 0 →
  ∃ n, α ∉ opens (U n)

def Jumps (r : Word → ℝ) (α : Path) : Prop := ∀ N : ℕ, ∃ n ≥ N,
  r (pref α n) = 1/2 ∧ r (pref α (n+1)) = 1

abbrev Hole := Word × ℕ

def forbidden (h : Hole) : Set Path := cyl h.1 ∩ {α | α h.2 = false}

def allowed (l : List Hole) : Set Path := {α | ∀ h ∈ l, α ∉ forbidden h}

end UniversalPrior.Weak

namespace UniversalPrior.Weak

def width (i : ℕ) := 4*(i+1)

def past (B : ℕ → List Hole) (i : ℕ) := ((List.range i).reverse.flatMap B)

def safe (B : ℕ → List Hole) : Set Path := {α | ∀ i, α ∈ allowed (B i)}

structure Chosen (P : ℕ → Set Path) (B : ℕ → List Hole) : Prop where
  one : ∀ i, (B i).length ≤ 1
  shape : ∀ i h, h ∈ B i → h.1.length = width i ∧ h.1.length ≤ h.2 ∧ Even h.2
  high : ∀ i h, h ∈ B i → 3/4 * mass (cyl h.1) ≤ mass ((P i ∩ allowed (past B i)) ∩ cyl h.1)
  found : ∀ i (x : Word), x.length = width i → 3/4 * mass (cyl x) ≤ mass ((P i ∩ allowed (past B i)) ∩ cyl x) →
    ∃ h, h ∈ B i

def Complete (P : ℕ → Set Path) := (∀ i, ClosedCode (P i)) ∧
  ∀ Q, ClosedCode Q → ∀ N : ℕ, ∃ i ≥ N, P i = Q

def Recurrent (H : Set Path) (r : Word → ℝ) := ∀ Q, ClosedCode Q → 0 < mass (Q ∩ H) →
  ∀ N : ℕ, ∃ x : Word, 0 < mass ((Q ∩ H) ∩ cyl x) ∧ ∃ n ≥ N, ∀ α ∈ H ∩ cyl x,
    r (pref α n) = 1/2 ∧ r (pref α (n+1)) = 1

end UniversalPrior.Weak
