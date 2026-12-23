import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Conditional decisions on a finite alphabet

The index `I` of laws is arbitrary, including restrictions of a simplex. We work
with masses: normalization by a positive total changes neither minimizers nor
positive gaps. `A` can contain any number of allowable tied decisions.
-/

noncomputable section
open Set

namespace ConvexReports

abbrev Vector (Y : Type*) := Y → ℝ
abbrev Loss (Y E : Type*) := Y → E → ℝ

variable {Y E I A : Type*} [Fintype Y]

def risk (L : Loss Y E) (p : Vector Y) (u : E) := ∑ y, p y * L y u

def Best (L : Loss Y E) (p : Vector Y) (u : E) : Prop :=
  ∀ v, risk L p u ≤ risk L p v

def FiniteRisk (L : Loss Y E) (p : Vector Y) : Prop := BddBelow (range (risk L p))

/-- Correct at every optimizer, with attainment. -/
def Indirect (P : I → Vector Y) (Γ : I → Set A) (L : Loss Y E) (ψ : E → A) : Prop :=
  ∀ i, (∃ u, Best L (P i) u) ∧ ∀ u, Best L (P i) u → ψ u ∈ Γ i

/-- A positive gap on incorrect reports. Comparing to an anchor avoids requiring
an optimizer. The anchor need not be a minimizer. -/
def Calibrated (P : I → Vector Y) (Γ : I → Set A) (L : Loss Y E) (ψ : E → A) : Prop :=
  ∀ i, FiniteRisk L (P i) ∧ ∃ v ε, 0 < ε ∧ ∀ u, ψ u ∉ Γ i →
    risk L (P i) v + ε ≤ risk L (P i) u

variable {L : Loss Y E} {p q : Vector Y} {u : E}

theorem Best.finiteRisk (h : Best L p u) : FiniteRisk L p := by
  refine ⟨risk L p u, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact h v

theorem risk_add (L : Loss Y E) (p q : Vector Y) (u : E) :
    risk L (p + q) u = risk L p u + risk L q u := by
  simp [risk, add_mul, Finset.sum_add_distrib]

theorem risk_sub (L : Loss Y E) (p q : Vector Y) (u : E) :
    risk L (p - q) u = risk L p u - risk L q u := by
  simp [risk, sub_mul, Finset.sum_sub_distrib]

theorem risk_smul (L : Loss Y E) (c : ℝ) (p : Vector Y) (u : E) :
    risk L (c • p) u = c * risk L p u := by
  simp [risk, mul_assoc, Finset.mul_sum]

theorem FiniteRisk.midpoint (h : FiniteRisk L p) (k : FiniteRisk L q) :
    FiniteRisk L ((1/2 : ℝ) • (p + q)) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  refine ⟨(1/2) * (a+b), ?_⟩
  rintro _ ⟨v, rfl⟩
  rw [risk_smul, risk_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (ha (mem_range_self v))
    (hb (mem_range_self v))) (by norm_num)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def ConvexLoss (L : Loss Y E) : Prop := ∀ y, ConvexOn ℝ univ (L y)

/-- Existence in the specified report space. -/
def ElicitsVia (P : I → Vector Y) (Γ : I → Set A) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ (L : Loss Y E) (ψ : E → A), ConvexLoss L ∧ Indirect P Γ L ψ

def CalibratesVia (P : I → Vector Y) (Γ : I → Set A) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ (L : Loss Y E) (ψ : E → A), ConvexLoss L ∧ Calibrated P Γ L ψ

end ConvexReports
