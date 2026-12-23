module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring

/-! A division-free version of the Faddeev–LeVerrier recurrence.
Its j-th iterate is j! times the coefficient of X^j in adj(I + XM).
We use the derivative of the determinant to compute each scalar by a trace. -/

@[expose] public section
namespace BSG.Correction
open Matrix Polynomial Finset

abbrev QMat (n m : ℕ) := Matrix (Fin n) (Fin m) ℚ
variable {n m : ℕ}

def block (M : QMat n n) : ℕ → QMat n n
  | 0 => 1
  | j+1 => (M * block M j).trace • (1 : QMat n n) - (j+1 : ℚ) • (M * block M j)

private theorem jacobi (P : Matrix (Fin n) (Fin n) ℚ[X]) :
    derivative P.det = (P.map derivative * P.adjugate).trace := by
  rw [trace_mul_comm, trace, det_apply', derivative_sum]
  simp only [derivative_mul, derivative_intCast, zero_mul, zero_add,
    derivative_prod_finset, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (P.adjugate *ᵥ (fun k => derivative (P k i))) i
  rw [← cramer_eq_adjugate_mulVec, cramer_apply, det_apply']
  refine Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) ?_
  rw [← Finset.prod_erase_mul _ (Finset.mem_univ i) (f := fun k =>
    P.updateCol i (fun a => derivative (P a i)) (σ k) k), Matrix.updateCol_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => (Matrix.updateCol_ne (mem_erase.mp hk).1).symm

private theorem degree_det (P : Matrix (Fin n) (Fin n) ℚ[X])
    (h : ∀ i j, (P i j).natDegree ≤ 1) : P.det.natDegree ≤ n := by
  rw [det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  exact (Finset.sum_le_sum (fun i _ => h (σ i) i)).trans (by simp)

private noncomputable def pencil (M : QMat n n) : Matrix (Fin n) (Fin n) ℚ[X] := 1 + (X : ℚ[X]) • M.map C

private noncomputable def term (M : QMat n n) (j : ℕ) : QMat n n :=
  (pencil M).adjugate.map fun p => p.coeff j

private theorem term_end (M : QMat n n) : term M (n+1) = 0 := by
  ext i l
  simp only [term, Matrix.map_apply, adjugate_apply, Matrix.zero_apply]
  apply coeff_eq_zero_of_natDegree_lt
  apply Nat.lt_succ_of_le
  refine degree_det _ fun a b => ?_
  by_cases ha : a = l
  · subst a; simp [Pi.single_apply]; split <;> simp
  rw [Matrix.updateRow_ne ha]
  simp only [pencil, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  apply (natDegree_add_le _ _).trans
  apply max_le
  · split <;> simp
  · exact natDegree_mul_le.trans (by simp)

private theorem term_trace (M : QMat n n) (j : ℕ) :
    (M * term M j).trace = (pencil M).det.coeff (j+1) * (j+1 : ℚ) := by
  rw [← coeff_derivative, jacobi]
  have h : (pencil M).map derivative = M.map C := by
    ext i l : 2
    simp only [pencil, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul]
    split <;> simp
  rw [h]
  simp only [trace, diag_apply, Matrix.mul_apply, term, Matrix.map_apply,
    finsetSum_coeff, coeff_C_mul]

private theorem term_id (M : QMat n n) (j : ℕ) :
    term M (j+1) = (pencil M).det.coeff (j+1) • (1 : QMat n n) - M * term M j := by
  rw [eq_sub_iff_add_eq]
  ext a b
  have h := congrArg (fun P : Matrix (Fin n) (Fin n) ℚ[X] => (P a b).coeff (j+1))
    (Matrix.mul_adjugate (pencil M))
  rw [show pencil M * _ = (pencil M).adjugate + X • (M.map C * (pencil M).adjugate) from
    by conv_lhs => lhs; unfold pencil
       rw [add_mul, one_mul, Matrix.smul_mul]] at h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.map_apply, coeff_add, coeff_X_mul, finsetSum_coeff, coeff_C_mul, Matrix.one_apply] at h
  simp only [term, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.map_apply, Matrix.one_apply]
  split <;> simp_all

private theorem term_zero (M : QMat n n) : term M 0 = 1 := by
  have h : (evalRingHom (0 : ℚ)).mapMatrix (pencil M) = 1 := by
    ext i l
    simp [pencil, Matrix.one_apply, apply_ite]
  have hh := (evalRingHom (0 : ℚ)).map_adjugate (pencil M)
  rw [h, Matrix.adjugate_one] at hh
  convert hh using 1
  ext i l
  simp [term, coeff_zero_eq_eval_zero]

private theorem block_eq (M : QMat n n) (j : ℕ) : block M j = (j.factorial : ℚ) • term M j := by
  induction j with
  | zero => simp [block, term_zero]
  | succ j ih =>
    rw [block, ih, Matrix.mul_smul, trace_smul, smul_eq_mul, term_trace, term_id,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, smul_sub, smul_smul, smul_smul]
    congr 2; ring

theorem block_end (M : QMat n n) : block M (n+1) = 0 := by
  rw [block_eq, term_end, smul_zero]

theorem block_comm (M : QMat n n) (j : ℕ) : block M j * M = M * block M j := by
  induction j with
  | zero => simp [block]
  | succ j ih =>
    rw [block, sub_mul, mul_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, one_mul, mul_one, mul_assoc, ih]

end BSG.Correction
