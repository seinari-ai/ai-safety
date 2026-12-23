import Goodhart.Dominance
import Goodhart.Chosen

/-! The price of every paid comparison. A product-likelihood dynamic program suffices even
for adaptive choice. Its potential gives a linear upper bound on the value of any number
of queries, attained by distinct prompts in the low-data regime for aligned stakes. -/

noncomputable section
namespace Goodhart
open Finset

/-- One noisy vote is a perfect vote with probability 1-2σ and a fair coin otherwise.
Even revealing that choice cannot buy more than the displayed amount. -/
theorem Menu.marginal {F : Menu Bool} (hf : Fair F) (σ : Rate) (hs : σ.val ≤ 1-σ.val)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    V F certain σ 1 x y ≤ F.value (vec x y) + (1-2*σ.val)*(F.oracle-F.blind)*(x+y) := by
  let u := vec ((1-σ.val)*x) (σ.val*y)
  let v := vec (σ.val*x) ((1-σ.val)*y)
  have h : 0 ≤ 1-2*σ.val := by linarith
  have hm := hf.constant (F.best_mem half)
  have hb : (x+y)*F.blind ≤ F.value (vec x y) := by
    have hz := F.le_value (vec x y) hm; rw [vec_dot] at hz
    change x*F.blind + y*F.blind ≤ _ at hz; rwa [add_mul]
  have hu := F.le_value (vec x y) (F.best_mem u)
  have hv := F.le_value (vec x y) (F.best_mem v)
  rw [vec_dot] at hu hv
  change V F certain σ (0+1) x y ≤ _
  rw [V_certain,revealed,V_zero,V_zero]
  change dot u (F.best u) + dot v (F.best v) ≤ _
  rw [show dot u (F.best u) = _ from vec_dot _ _ _, show dot v (F.best v) = _ from vec_dot _ _ _]
  linarith [mul_le_mul_of_nonneg_left hu σ.property.1, mul_le_mul_of_nonneg_left hv σ.property.1,
    mul_le_mul_of_nonneg_left hb h,
    mul_le_mul_of_nonneg_left (Menu.both_le hf (F.best_mem u) true) (mul_nonneg h hx),
    mul_le_mul_of_nonneg_left (Menu.both_le hf (F.best_mem v) false) (mul_nonneg h hy)]

namespace Cube
open Function
variable {I : Type} [Fintype I] [DecidableEq I] (μ : I → ℝ) (F : I → Menu Bool) (σ : I → Rate)

def mass (v : Weights I) := ∏ i, (v i true + v i false)
lemma split_mass (v : Weights I) (i : I) : mass v = (v i true + v i false) * others v i :=
  (mul_prod_erase univ _ (mem_univ i)).symm
lemma step_mass (v : Weights I) (i : I) : (∑ y, mass (next σ v i y)) = mass v := by
  simp only [fun w => split_mass w i,others_self,Fintype.sum_bool]
  simp [next]; ring

lemma one_budget (hμ : μ ∈ simplex I) (hf : ∀ i, Fair (F i)) (hs : ∀ i, (σ i).val ≤ 1-(σ i).val)
    {v : Weights I} (hv : valid v) (i : I) :
    cost μ F σ v (bump (fun _ => 0) i) - cost μ F σ v (fun _ => 0) ≤
      μ i * ((1-2*(σ i).val)*((F i).oracle-(F i).blind)) * mass v := by
  rw [cost,cost,← sum_sub_distrib,sum_eq_single i]
  · rw [bump,update_self,V_zero,← mul_sub,← mul_sub,split_mass v i]
    have h := sub_le_iff_le_add'.mpr (Menu.marginal (hf i) (σ i) (hs i) (hv i true) (hv i false))
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (others_nonneg hv i)) (hμ.1 i))
    exact le_of_eq (by ring)
  · intro j _ hij; simp [bump,update_of_ne hij]
  · simp

variable [Nonempty I]

/-- Store two weights per prompt; the query can depend on all earlier answers. -/
def program : ℕ → Weights I → ℝ
  | 0, v => cost μ F σ v (fun _ => 0)
  | n+1,v => univ.sup' univ_nonempty fun i => ∑ y, program n (next σ v i y)

lemma program_spec (hμ : μ ∈ simplex I) (n : ℕ) {v : Weights I} (hv : valid v) :
    bellman (ask σ) (Survey.tasks μ F) n (joint v) = program μ F σ n v := by
  induction n generalizing v with
  | zero => exact terminal μ F σ hμ hv
  | succ n ih =>
    rw [bellman,program]
    simp_rw [update_joint,fun i y => ih (valid_next σ hv i y)]

theorem program_exact (hμ : μ ∈ simplex I) (hf : ∀ i, Fair (F i)) (n : ℕ) :
    (active (comparePair σ) (Survey.tasks μ F) n).Exact (program μ F σ n (fun _ => half)) := by
  have h := comparison_exact σ μ F hf n
  rw [uniform_joint,program_spec μ F σ hμ n (fun _ => half_prob.1)] at h
  exact h

/-- A distribution-free marginal bound, valid even after arbitrary histories. -/
theorem budget (hμ : μ ∈ simplex I) (hf : ∀ i, Fair (F i)) (hs : ∀ i, (σ i).val ≤ 1-(σ i).val)
    (g : ℝ) (hg : ∀ i, μ i * ((1-2*(σ i).val)*((F i).oracle-(F i).blind)) ≤ g)
    (n : ℕ) {v : Weights I} (hv : valid v) :
    program μ F σ n v ≤ cost μ F σ v (fun _ => 0) + n*g*mass v := by
  induction n generalizing v with
  | zero => simp [program]
  | succ n ih =>
    rw [program]
    apply sup'_le
    intro i _
    apply le_trans (sum_le_sum fun y _ => ih (valid_next σ hv i y))
    rw [sum_add_distrib, cost_step, ← mul_sum, step_mass]
    have hm : 0 ≤ mass v := prod_nonneg (fun j _ => add_nonneg (hv j _) (hv j _))
    have h := (one_budget μ F σ hμ hf hs hv i).trans (mul_le_mul_of_nonneg_right (hg i) hm)
    rw [Nat.cast_succ]; linarith

variable (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (G : Menu Bool) (s : Rate)

theorem linear_upper (hf : Fair G) (hs : s.val ≤ 1-s.val) (n : ℕ) :
    interactive (uniform I) G s n ≤ G.blind + n/(Fintype.card I:ℝ) * ((1-2*s.val)*(G.oracle-G.blind)) := by
  have h := budget (uniform I) (fun _ => G) (fun _ => s) (uniform_prob I) (fun _ => hf) (fun _ => hs)
    ((Fintype.card I:ℝ)⁻¹*((1-2*s.val)*(G.oracle-G.blind))) (fun _ => le_rfl) n
    (v:=fun _ => half) (fun _ => half_prob.1)
  rw [interactive,uniform_joint,program_spec _ _ _ (uniform_prob I) _ (fun _ => half_prob.1)]
  have he : mass (fun _ : I => half) = 1 := by norm_num [mass,half]
  rw [cost_half,← sum_mul,(uniform_prob I).2,one_mul,he,mul_one] at h
  rw [div_eq_mul_inv,mul_assoc]
  exact h

end Cube
end Goodhart
