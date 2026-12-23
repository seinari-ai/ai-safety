import CircuitAudit.Cut
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic

/-! Information dimensions, represented as codimensions of kernels.
 Keeping all intersections in the ambient parameter space avoids identifying
 the same null direction with different elements of subtype spaces. -/
namespace CircuitAudit
open Module Finset
noncomputable section
variable {W X : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

abbrev Row (W : Type) [AddCommGroup W] [Module ℝ W] := W →ₗ[ℝ] ℝ
abbrev dim (P : Submodule ℝ W) := finrank ℝ P

def loss (P H : Submodule ℝ W) := dim P - dim (P ⊓ H)

theorem loss_add (P H : Submodule ℝ W) : loss P H + dim (P ⊓ H) = dim P :=
  Nat.sub_add_cancel (Submodule.finrank_mono inf_le_left)

theorem loss_zero {P H : Submodule ℝ W} : loss P H = 0 ↔ P ≤ H := by
  constructor
  · intro h
    have hh := loss_add P H
    have he : P ⊓ H = P := Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [h, zero_add] at hh; exact hh.ge)
    exact inf_eq_left.mp he
  · intro h
    simp [loss, inf_eq_left.mpr h]

theorem loss_mono {P Q : Submodule ℝ W} (h : P ≤ Q) (H : Submodule ℝ W) :
    loss P H ≤ loss Q H := by
  have m : dim (P ⊔ (Q ⊓ H)) ≤ dim Q := Submodule.finrank_mono (sup_le h inf_le_left)
  have f := P.finrank_sup_add_finrank_inf_eq (Q ⊓ H)
  rw [← inf_assoc, inf_eq_left.mpr h] at f
  have a := loss_add P H
  have b := loss_add Q H
  unfold dim at *
  omega

theorem loss_anti (P : Submodule ℝ W) {H J : Submodule ℝ W} (h : H ≤ J) :
    loss P J ≤ loss P H := Nat.sub_le_sub_left (Submodule.finrank_mono (inf_le_inf_left P h)) _

theorem loss_chain (P H J : Submodule ℝ W) :
    loss P (H ⊓ J) = loss P H + loss (P ⊓ H) J := by
  have a := loss_add P H
  have b := loss_add (P ⊓ H) J
  have c := loss_add P (H ⊓ J)
  rw [inf_assoc] at b
  omega

omit [FiniteDimensional ℝ W] in
theorem loss_top (H : Submodule ℝ W) : loss ⊤ H = finrank ℝ W - dim H := by
  unfold loss
  rw [top_inf_eq, dim, finrank_top]

theorem row_cost (P : Submodule ℝ W) (f : Row W) : loss P f.ker ≤ 1 := by
  apply (loss_mono le_top f.ker).trans
  rw [loss_top]
  have h := f.finrank_range_add_finrank_ker
  have m := f.range.finrank_le
  rw [finrank_self] at m
  unfold dim
  omega

theorem row_cost_eq {P : Submodule ℝ W} {f : Row W} {v : W}
    (hv : v ∈ P) (hf : f v ≠ 0) : loss P f.ker = 1 := by
  have nz : loss P f.ker ≠ 0 := fun h => hf (LinearMap.mem_ker.mp ((loss_zero.mp h) hv))
  have := row_cost P f
  omega

/-- Common zero space of a finite family. -/
def blind (f : X → Row W) (T : Finset X) : Submodule ℝ W := ⨅ x ∈ T, (f x).ker

section
omit [FiniteDimensional ℝ W]
@[simp] theorem mem_blind {f : X → Row W} {T : Finset X} {v : W} :
    v ∈ blind f T ↔ ∀ x ∈ T, f x v = 0 := by
  simp [blind, Submodule.mem_iInf, LinearMap.mem_ker]

@[simp] theorem blind_empty (f : X → Row W) : blind f ∅ = ⊤ := by ext; simp

theorem blind_anti (f : X → Row W) {T U : Finset X} (h : T ⊆ U) :
    blind f U ≤ blind f T := fun _ hv => mem_blind.mpr fun x hx => mem_blind.mp hv x (h hx)

variable [DecidableEq X]

theorem blind_insert (f : X → Row W) (x : X) (T : Finset X) :
    blind f (insert x T) = (f x).ker ⊓ blind f T := by ext; simp [LinearMap.mem_ker]

theorem blind_union (f : X → Row W) (S T : Finset X) :
    blind f (S ∪ T) = blind f S ⊓ blind f T := by
  ext v
  simp only [mem_blind, Submodule.mem_inf, mem_union]
  grind

end
variable [DecidableEq X]

/-- The row rank in an arbitrary finite-dimensional parameter space. -/
def rowRank (f : X → Row W) : Rank X where
  r T := loss ⊤ (blind f T)
  zero := by simp [loss]
  mono h := loss_anti _ (blind_anti f h)
  step x S := by
    rw [blind_insert, inf_comm, loss_chain]
    exact Nat.add_le_add_left (row_cost _ _) _
  submod S T := by
    have h : blind f S ⊔ blind f T ≤ blind f (S ∩ T) :=
      sup_le (blind_anti _ inter_subset_left) (blind_anti _ inter_subset_right)
    have m := Submodule.finrank_mono h
    have eq := (blind f S).finrank_sup_add_finrank_inf_eq (blind f T)
    rw [blind_union]
    have d := loss_add ⊤ (blind f (S ∩ T))
    have e := loss_add ⊤ (blind f S ⊓ blind f T)
    have a := loss_add ⊤ (blind f S)
    have b := loss_add ⊤ (blind f T)
    rw [top_inf_eq] at d e a b
    unfold dim at d e a b
    omega

/-- Independent banks: simultaneous observations have additive rank. -/
theorem rank_pair {P Q : Submodule ℝ W} (h : P ⊔ Q = ⊤) :
    loss ⊤ (P ⊓ Q) = loss ⊤ P + loss ⊤ Q := by
  have e := P.finrank_sup_add_finrank_inf_eq Q
  rw [h, finrank_top] at e
  have := P.finrank_le
  have := Q.finrank_le
  simp only [loss_top, dim]
  omega

end
end CircuitAudit
