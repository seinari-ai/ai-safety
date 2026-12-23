import Pure.TransportHistogram
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Weighted growth of strict homogeneous thresholds. Use the exponential
tilt directly in Sauer–Shelah; no dimension-versus-sample case split. -/
namespace TransportGame.Pool.Threshold
open Finset Real
open scoped Classical
noncomputable section
variable {D G I : Type} [Fintype G] [Fintype I] [DecidableEq I]

def Realized (V : D → G → ℝ) (S : Finset D) :=
  ∃ m : G → ℝ, ∀ a, a ∈ S ↔ 0 < ∑ g, V a g * m g

omit [Fintype I] in
theorem dimension (V : I → G → ℝ) {A : Finset (Finset I)} (h : ∀ S ∈ A, Realized V S) :
    A.vcDim ≤ Fintype.card G := by
  refine Finset.sup_le fun s hs => ?_
  have sh := mem_shatterer.mp hs
  let W := fun i : s => V i
  have ind : LinearIndependent ℝ W := by
    refine Fintype.linearIndependent_iff.mpr fun c eq i => ?_
    have neg (b : s → ℝ) (zero : ∑ j, b j • W j = 0) : b i ≤ 0 := by
      by_contra! pos
      let t := s.filter (fun j => ∃ a : s, a.val = j ∧ 0 < b a)
      obtain ⟨u,hu,e⟩ := sh (filter_subset _ _ : t ⊆ s)
      obtain ⟨m,hm⟩ := h u hu
      have eqv (j : s) : 0 < ∑ g, W j g * m g ↔ 0 < b j := by
        unfold W; rw [← hm]
        have q : j.val ∈ s ∩ u ↔ j.val ∈ t := by rw [e]
        simpa [t,j.property,← Subtype.ext_iff] using q
      have high : 0 < ∑ j, b j * ∑ g, W j g * m g := by
        refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,mul_pos pos ((eqv _).mpr pos)⟩
        rcases le_or_gt (b j) 0 with l|l
        · exact mul_nonneg_of_nonpos_of_nonpos l (le_of_not_gt fun w => not_lt.mpr l ((eqv j).mp w))
        · exact (mul_pos l ((eqv j).mpr l)).le
      simp only [mul_sum,← mul_assoc] at high; rw [sum_comm] at high
      have z (g : G) : ∑ j, b j * W j g = 0 := by simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun zero g
      simp only [← sum_mul,z,zero_mul,sum_const_zero] at high
      exact lt_irrefl _ high
    exact le_antisymm (neg c eq) (neg_nonpos.mp (neg (-c) (by simp only [Pi.neg_apply,neg_smul,sum_neg_distrib,eq,neg_zero])))
  simpa [Module.finrank_pi] using ind.fintype_card_le_finrank

theorem tilted {A : Finset (Finset I)} {q : ℝ} (p : 0 < q) (u : q ≤ 1)
    {k : ℕ} (v : A.vcDim ≤ k) :
    (A.card:ℝ)*q^k ≤ exp ((Fintype.card I:ℝ)*q) := by
  let n := Fintype.card I
  have vn : A.vcDim ≤ n := Finset.sup_le fun s _ => card_le_univ s
  have s : (A.card:ℝ) ≤ ∑ i ∈ Iic A.vcDim, (n.choose i:ℝ) := by
    exact_mod_cast (card_le_card_shatterer A).trans card_shatterer_le_sum_vcDim
  refine (mul_le_mul_of_nonneg_right s (pow_nonneg p.le k)).trans ?_
  rw [sum_mul,exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (add_one_le_exp q) n)
  rw [add_pow]
  refine le_trans (b:=∑ i ∈ Iic A.vcDim, q^i * 1^(n-i) * (n.choose i:ℝ)) ?_
    (sum_le_sum_of_subset_of_nonneg (fun i h => mem_range.mpr (Nat.lt_succ_of_le ((mem_Iic.mp h).trans vn))) (fun _ _ _ => by positivity))
  refine sum_le_sum fun i hi => ?_
  rw [one_pow,mul_one,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p.le u ((mem_Iic.mp hi).trans v)) (by positivity)

#print axioms dimension
#print axioms tilted
end
end TransportGame.Pool.Threshold
