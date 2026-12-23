import CircuitAudit.Converse
import Mathlib.Tactic.Ring

/-! Concrete layered networks on the whole Boolean cube. A signed affine
 wire can be carried by its positive and negative parts. `forward` uses
 affine maps and ReLU, including for conjunction. -/
namespace CircuitAudit.Network
open Finset
noncomputable section

abbrev Bits (n : ℕ) := Bool × (Fin n → Bool)
def bit (b : Bool) : ℝ := if b then 1 else 0
def relu (x : ℝ) := max x 0

structure UnitReLU (n : ℕ) where
  bias : ℝ
  side : ℝ
  coeff : Fin n → ℝ

variable {n l m : ℕ}

def UnitReLU.act (a : UnitReLU n) (x : Bits n) :=
  relu (a.bias + a.side * bit x.1 + ∑ i, a.coeff i * bit (x.2 i))

/-- The two public feature layers run in parallel. The router bias and
 the two vectors of readout weights are the mutable parameters. -/
structure Net (n l m : ℕ) where
  left : Fin l → UnitReLU n
  right : Fin m → UnitReLU n
  mixA : Bool → ℝ
  mixB : Bool → ℝ
  margin : Bool → ℝ
  slack : ∀ s, 1 ≤ margin s

def row (a : Fin l → UnitReLU n) (x : Bits n) : Row (Fin l → ℝ) :=
  ∑ i, (a i).act x • (LinearMap.proj i : Row (Fin l → ℝ))

theorem row_apply (a : Fin l → UnitReLU n) (x : Bits n) (w : Fin l → ℝ) :
    row a x w = ∑ i, (a i).act x * w i := by
  simp [row, LinearMap.sum_apply]

namespace Net
variable (N : Net n l m) (p q : ℕ)

abbrev circuit : CircuitClass where
  X := Bits n
  L := Fin l
  R := Fin m
  left := row N.left
  right := row N.right
  traces := p
  reads := q

def defects : Gated.DefectFamily (N.circuit p q) where
  branch s := {
    u := fun _ => N.mixA s
    v := fun _ => N.mixB s
    margin := fun _ => N.margin s
    nonneg := fun _ => zero_le_one.trans (N.slack s) }
  slack := fun s _ => N.slack s

/-- Each entry is an actual variable or constant scalar in the network
 description: two public affine arrays including bias and side bit,
 readout weights, router bias, and two final affine triples. -/
abbrev Slot (n l m : ℕ) := ((Fin l ⊕ Fin m) × Option (Option (Fin n))) ⊕
  (Fin l ⊕ Fin m) ⊕ Unit ⊕ (Bool × Fin 3)

theorem slots : Fintype.card (Slot n l m) = (l+m)*(n+2) + (l+m) + 7 := by
  simp [Slot]
  ring

theorem domain_size : Fintype.card (N.circuit p q).X = 2^(n+1) := by
  change Fintype.card (Bits n) = _
  simp [Bits, pow_succ, mul_comm]

/-- Public downstream activations as functions of the three signed wires. -/
def downstream (t : ℝ × ℝ × ℝ) (s : Bool) :=
  let gate := relu (Gated.signed s t.1)
  let level := relu (N.mixA s * t.2.1 + N.mixB s * t.2.2 - N.margin s)
  (gate, level, relu (gate - level))

def wires (z : ℝ × (Fin l → ℝ) × (Fin m → ℝ)) (x : Bits n) :=
  (z.1, ∑ i, (N.left i).act x * z.2.1 i, ∑ i, (N.right i).act x * z.2.2 i)

def forward (z : ℝ × (Fin l → ℝ) × (Fin m → ℝ)) (x : Bits n) :=
  let t := N.wires z x
  let a := N.downstream t true
  let b := N.downstream t false
  (a.1 - a.2.2) + (b.1 - b.2.2)

theorem trace_eq (z : Gated.File (N.circuit p q)) (x : Bits n) :
    Gated.trace (C := N.circuit p q) z x = N.wires z x := by
  change (z.1, row N.left x z.2.1, row N.right x z.2.2) = _
  rw [row_apply, row_apply]
  rfl

theorem relu_and (x y : ℝ) : x - relu (x-y) = min x y := by
  unfold relu
  rcases le_total x y with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h, sub_sub_cancel]

theorem forward_eq (z : Gated.File (N.circuit p q)) (x : Bits n) :
    N.forward z x = (N.defects p q).score z x := by
  unfold forward
  rw [← N.trace_eq p q z x]
  simp only [downstream, relu_and]
  rfl

/-- On the actual layered forward pass across the complete Boolean domain. -/
theorem network_dichotomy :
    (∃ V : Gated.BoundedWhiteBoxAuditor (N.circuit p q), ∀ z, V.run z ↔ ∀ x, N.forward z x = 0) ↔
      Gated.StructuralAuditabilityCond (N.circuit p q) (N.defects p q) := by
  simpa only [Gated.CertifiesZeroDefect, Gated.DefectFamily.Safe, N.forward_eq p q]
    using Gated.whiteBox_dichotomy (N.circuit p q) (N.defects p q)

end Net

/-- A single signed affine neuron detects an entire bit string. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

def detector (key : Bits n) : UnitReLU n where
  bias := 1 - bit key.1 - ∑ i, bit (key.2 i)
  side := sign key.1
  coeff i := sign (key.2 i)

def mismatch (a b : Bool) : ℝ := if a = b then 0 else 1

private theorem bit_cost (a b : Bool) : bit a - sign a * bit b = mismatch a b := by
  cases a <;> cases b <;> simp [bit, sign, mismatch]

theorem detector_spec (k x : Bits n) : (detector k).act x = if k = x then 1 else 0 := by
  have nn (a b : Bool) : 0 ≤ mismatch a b := by unfold mismatch; split <;> simp
  have e : (detector k).act x = relu (1 - (mismatch k.1 x.1 +
      ∑ i, mismatch (k.2 i) (x.2 i))) := by
    simp only [UnitReLU.act, detector, ← bit_cost, sum_sub_distrib]
    congr 1
    ring
  rw [e]
  split
  next h => subst x; simp [mismatch, relu]
  next h =>
    apply max_eq_right
    apply sub_nonpos.mpr
    by_cases hs : k.1 = x.1
    · have hn : ∃ i, k.2 i ≠ x.2 i := by
        by_contra! bad
        exact h (Prod.ext hs (funext bad))
      obtain ⟨i, hi⟩ := hn
      have le := single_le_sum (f := fun j => mismatch (k.2 j) (x.2 j))
        (fun _ _ => nn _ _) (mem_univ i)
      simpa [mismatch, hs, hi] using le
    · have hsum : 0 ≤ ∑ i, mismatch (k.2 i) (x.2 i) := sum_nonneg fun _ _ => nn _ _
      rw [show mismatch k.1 x.1 = 1 by simp [mismatch, hs]]
      exact le_add_of_nonneg_right hsum

end
end CircuitAudit.Network
