import WhiteBox.Frames
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Basic

/-! A high-overcompleteness family. Normalize incidence vectors of polynomial
graphs in a finite affine plane. All activation values and MLP weights are real. -/

namespace WhiteBox
open Polynomial
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {r : ℕ}

def graphValue (a : Fin r → K) (x : K) :=
  eval x ((degreeLTEquiv K r).symm a).val

def grid (K : Type) [Field K] [Fintype K] [DecidableEq K] (r : ℕ)
    (a : Fin r → K) (z : K × K) : ℝ :=
  if z.2 = graphValue a z.1 then 1 / Real.sqrt (Fintype.card K) else 0

theorem grid_shape (K : Type) [Fintype K] (r : ℕ) :
    Fintype.card (Fin r → K) = Fintype.card K ^ r ∧
    Fintype.card (K × K) = Fintype.card K ^ 2 := by simp [pow_two]

private theorem agreements {a b : Fin r → K} (hne : a ≠ b) :
    (Finset.univ.filter fun x => graphValue a x = graphValue b x).card ≤ r - 1 := by
  let e := (degreeLTEquiv K r).symm
  let p := (e a).val - (e b).val
  have hp : p ≠ 0 := sub_ne_zero.mpr fun he => hne (e.injective (Subtype.ext he))
  have hd : p.natDegree < r :=
    (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp ((degreeLT K r).sub_mem
      (e a).property (e b).property))
  refine le_trans (card_le_degree_of_subset_roots (p := p) ?_) (by omega)
  intro x hx
  apply (mem_roots hp).mpr
  change eval x ((e a).val - (e b).val) = 0
  rw [eval_sub]
  exact sub_eq_zero.mpr (Finset.mem_filter.mp hx).2

theorem grid_dot (a b : Fin r → K) : dot (grid K r a) (grid K r b) =
    ((Finset.univ.filter fun x => graphValue a x = graphValue b x).card : ℝ) / Fintype.card K := by
  let n : ℝ := Fintype.card K
  have hn : 0 ≤ n := by unfold n; positivity
  have h (x : K) : (∑ y, grid K r a (x,y) * grid K r b (x,y)) =
      (if graphValue a x = graphValue b x then (1:ℝ) else 0) / n := by
    rw [Finset.sum_eq_single_of_mem (graphValue a x) (Finset.mem_univ _)]
    · change (if graphValue a x = graphValue a x then 1/Real.sqrt n else 0) *
        (if graphValue a x = graphValue b x then 1/Real.sqrt n else 0) = _
      rw [if_pos rfl]
      split <;> simp [← pow_two,Real.sq_sqrt hn]
    · intro y _ hy
      simp [grid,hy]
  rw [dot,Fintype.sum_prod_type]
  simp only [h]
  rw [← Finset.sum_boole]
  simp only [div_eq_mul_inv,← Finset.sum_mul,n]

/-- `Q^r` features in `Q²` real coordinates, with coherence `(r−1)/Q`.
No existence assumption about a trained frame or random construction. -/
theorem grid_frame (K : Type) [Field K] [Fintype K] [DecidableEq K] (r : ℕ) :
    Coherent (grid K r) (((r-1:ℕ):ℝ) / Fintype.card K) := by
  have hp : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨by positivity,?_,?_⟩
  · intro a
    rw [grid_dot]
    simp [hp.ne']
  · intro a b hab
    rw [grid_dot,abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (agreements hab)) hp.le

end
end WhiteBox
