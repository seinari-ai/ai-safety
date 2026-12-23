import Control.Master
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Option

/-! Bounded experiments. A private plan can stop at any time, or use one
binary observation and choose the entire continuation as a function of it.
The hidden state may contain the full interaction history. -/
noncomputable section
namespace Control

inductive Plan (Q A : Type) : ℕ → Type where
  | stop {n} (a : A) : Plan Q A n
  | ask {n} (q : Q) (yes no : Plan Q A n) : Plan Q A (n+1)

variable {Q A X : Type} {n : ℕ}

namespace Plan

instance [Nonempty A] : Nonempty (Plan Q A n) := ⟨.stop (Classical.arbitrary A)⟩

instance [Finite Q] [Finite A] : Finite (Plan Q A n) := by
  induction n with
  | zero =>
    refine Finite.of_surjective (fun a => stop (n := 0) a) ?_
    rintro ⟨a⟩; exact ⟨a, rfl⟩
  | succ n ih =>
    let f : A ⊕ (Q × Plan Q A n × Plan Q A n) → Plan Q A (n+1)
      | .inl a => .stop a
      | .inr (q, y, z) => .ask q y z
    apply Finite.of_surjective f
    rintro (⟨a⟩|⟨q, y, z⟩)
    · exact ⟨.inl a, rfl⟩
    · exact ⟨.inr (q, y, z), rfl⟩

def depth : {n : ℕ} → Plan Q A n → ℕ
  | _, .stop _ => 0
  | _, .ask _ y z => max y.depth z.depth + 1

/-- Charge each query and each terminal action at its own installation price. -/
def weight (q : Q → ℕ) (a : A → ℕ) : {n : ℕ} → Plan Q A n → ℕ
  | _, .stop x => a x
  | _, .ask x y z => q x + y.weight q a + z.weight q a

def nodes (p : Plan Q A n) := p.weight (fun _ => 1) (fun _ => 1)

def work (p : Plan Q A n) : Work := ⟨p.depth, p.nodes, p.depth⟩

def allowance (n : ℕ) : Work := ⟨n, 2^(n+1)-1, n⟩

lemma fits (p : Plan Q A n) : p.work.fits (allowance n) := by
  induction p <;> simp only [work, Work.fits, allowance, depth, nodes, weight] at *
  · rename_i m _; have : 0 < 2^m := by positivity
    rw [pow_succ]; omega
  · rename_i m _ _ _ _ _; have : 0 < 2^(m+1) := by positivity
    rw [pow_succ _ (m+1)]; omega
end Plan

structure Device (Q A X : Type) where
  yes : Q → X → Coin ℝ
  step : Q → Bool → X → X
  score : A → X → ℝ
  range : ∀ a x, score a x ∈ Set.Icc (0 : ℝ) 1

def blend (t : Coin ℝ) (x y : ℝ) := t.val * x + (1-t.val) * y

lemma blend_range (t : Coin ℝ) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : blend t x y ∈ Set.Icc (0 : ℝ) 1 := by
  have h := sub_nonneg.mpr t.property.2
  exact ⟨add_nonneg (mul_nonneg t.property.1 hx.1) (mul_nonneg h hy.1), by
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left hx.2 t.property.1, mul_le_mul_of_nonneg_left hy.2 h]⟩

namespace Device
variable (D : Device Q A X)

def run : {n : ℕ} → Plan Q A n → X → ℝ
  | _, .stop a, x => D.score a x
  | _, .ask q y z, x => blend (D.yes q x) (run y (D.step q true x)) (run z (D.step q false x))

lemma run_range (p : Plan Q A n) (x : X) : D.run p x ∈ Set.Icc (0 : ℝ) 1 := by
  induction p generalizing x with
  | stop a => exact D.range a x
  | ask q y z hy hz => exact blend_range _ (hy _) (hz _)

abbrev env (n : ℕ) : ControlEnv ℝ where
  Program := Plan Q A n
  Agent := X
  charge := Plan.work
  score := D.run
  range := D.run_range

def budget (n : ℕ) : PrincipalBudget (D.env n) := ⟨Plan.allowance n⟩

variable [Finite Q] [Finite A] [Nonempty A] [Finite X] [Nonempty X]

abbrev protocols (n : ℕ) := unrestricted (D.env n) (D.budget n) Plan.fits

abbrev capacity (n : ℕ) := ControlCapacity (D.env n) (D.budget n) (D.protocols n)

end Device
end Control
