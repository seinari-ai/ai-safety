import Pure.ControlledMoments
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Conjugate signed spectral data by a rational rank-one shear.  It fixes
ones and takes the uniform row to the desired signed row. -/
namespace Controlled.Sharp
open Finset Matrix

variable {d : ℕ}

def uniform (d : ℕ) : Fin d → ℚ := fun _ => (d : ℚ)⁻¹

theorem uniform_total (hd : 0 < d) : ∑ i, uniform d i = 1 := by
  simp [uniform,mul_inv_cancel₀ (show (d : ℚ) ≠ 0 by positivity)]

namespace Spectrum
variable (a : Spectrum d)

def bias := a.c - uniform d

def shear : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun _ j => a.bias j

def D : Matrix (Fin d) (Fin d) ℚ := (1 + a.shear) * diagonal a.pole * (1 - a.shear)

def vector (k : ℕ) : Fin d → ℚ := (1 + a.shear) *ᵥ (fun i => a.pole i ^ k)

theorem bias_one (hd : 0 < d) : a.bias ⬝ᵥ 1 = 0 := by
  rw [bias,sub_dotProduct,dotProduct_one,dotProduct_one,a.total,uniform_total hd,sub_self]

theorem shear_vec (v) : a.shear *ᵥ v = (a.bias ⬝ᵥ v) • (1 : Fin d → ℚ) := by
  ext i; simp [shear,mulVec]

theorem unshear (hd : 0 < d) (v) : (1 - a.shear) *ᵥ ((1 + a.shear) *ᵥ v) = v := by
  rw [sub_mulVec,one_mulVec,add_mulVec,one_mulVec,a.shear_vec,a.shear_vec,dotProduct_add,
    dotProduct_smul,a.bias_one hd,smul_zero,add_zero,add_sub_cancel_right]

theorem vector_zero (hd : 0 < d) : a.vector 0 = 1 := by
  rw [vector,show (fun i => a.pole i ^ 0) = (1 : Fin d → ℚ) by ext; simp,
    add_mulVec,one_mulVec,a.shear_vec,a.bias_one hd,zero_smul,add_zero]

theorem step (hd : 0 < d) (k) : a.D *ᵥ a.vector k = a.vector (k+1) := by
  unfold D vector
  rw [← mulVec_mulVec, a.unshear hd, ← mulVec_mulVec]
  congr 1; ext; simp [mulVec_diagonal,pow_succ']

theorem read_vector (hd : 0 < d) (k) : uniform d ⬝ᵥ a.vector k = a.moment k := by
  rw [vector,add_mulVec,one_mulVec,a.shear_vec,dotProduct_add,dotProduct_smul,
    dotProduct_one,uniform_total hd,smul_eq_mul,mul_one,bias,sub_dotProduct,add_sub_cancel]
  rfl

def size := ∑ i, ∑ j, |a.D i j|

theorem entry_le (i j) : |a.D i j| ≤ a.size := by
  refine le_trans (single_le_sum (f := fun j => |a.D i j|) (fun _ _ => abs_nonneg _) (mem_univ j)) ?_
  exact single_le_sum (f := fun i => ∑ j, |a.D i j|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)

theorem size_nn : 0 ≤ a.size := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

#print axioms step
#print axioms read_vector
end Spectrum
end Controlled.Sharp
