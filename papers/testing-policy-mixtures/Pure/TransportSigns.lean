import Pure.TransportPacking
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Finite expected signed sums under arbitrary (even sign-dependent)
selection. No measurability assumptions on a parameterization are needed. -/
namespace TransportGame.Pool.Threshold
open Finset Real
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D]

def coin (_ : Bool) : ℝ := 1/2

def sign (b : Bool) : ℝ := if b then 1 else -1

def signed (σ : D → Bool) (w : D → ℝ) := ∑ d, sign (σ d) * w d

def signs (D : Type) [Fintype D] [DecidableEq D] := joint (fun _ : D => coin)

theorem signs_mem : signs D ∈ stdSimplex ℝ _ := by
  refine joint_mem fun _ => ⟨fun b => by unfold coin; norm_num,?_⟩
  rw [Fintype.sum_bool]; norm_num [coin]

theorem mgf (w : D → ℝ) (t : ℝ) :
    avg (signs D) (fun σ => exp (t * signed σ w)) ≤ exp (t^2/2 * ∑ d, w d ^ 2) := by
  simp only [signed,mul_sum,exp_sum,signs]
  rw [independent _ (fun d b => exp (t*(sign b * w d)))]
  refine prod_le_prod (fun d _ => sum_nonneg fun _ _ => by unfold coin; positivity) fun d _ => ?_
  rw [avg,Fintype.sum_bool]
  rw [show t^2/2 * w d ^ 2 = (t*w d)^2/2 by ring]
  refine le_trans (b:=Real.cosh (t*w d)) ?_ (Real.cosh_le_exp_half_sq _)
  rw [Real.cosh_eq]; simp [sign,coin]; linarith

/-- Price one edge of a finite chain. -/
theorem choose_edge {I : Type} {s : Finset I} {V t H : ℝ} (ht : 0 < t)
    (x : I → D → ℝ) (f : (D → Bool) → I) (mem : ∀ σ, f σ ∈ s)
    (size : (s.card:ℝ) ≤ exp H) (bound : ∀ i ∈ s, (∑ d, x i d ^ 2) ≤ V) :
    t * avg (signs D) (fun σ => signed σ (x (f σ))) ≤ H + t^2/2 * V := by
  let c := H + t^2/2 * V
  let Y := fun σ => signed σ (x (f σ))
  have b : avg (signs D) (fun σ => exp (t*Y σ)) ≤ exp c := by
    refine (avg_le (signs_mem (D:=D)) (g:=fun σ => ∑ i ∈ s, exp (t*signed σ (x i))) (fun σ => ?_)).trans ?_
    · exact single_le_sum (f:=fun i => exp (t*signed σ (x i))) (fun i _ => (exp_pos _).le) (mem σ)
    have e : avg (signs D) (fun σ => ∑ i ∈ s, exp (t*signed σ (x i))) =
        ∑ i ∈ s, avg (signs D) (fun σ => exp (t*signed σ (x i))) := by simp only [avg,mul_sum]; rw [sum_comm]
    rw [e]; apply le_trans (b:=∑ _i ∈ s, exp (t^2/2*V))
    · refine sum_le_sum fun i hi => (mgf _ _).trans (exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left (bound i hi) (by positivity)
    rw [sum_const,nsmul_eq_mul,show c = _ from rfl,exp_add]
    exact mul_le_mul_of_nonneg_right size (exp_pos _).le
  have k (σ : D → Bool) : exp c * (t*Y σ - c + 1) ≤ exp (t*Y σ) := by
    apply (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans_eq
    rw [← exp_add]; congr 1; ring
  have a := (avg_le signs_mem k).trans b
  rw [avg_scale] at a
  have u := (mul_le_mul_iff_right₀ (exp_pos c)).mp (a.trans_eq (mul_one _).symm)
  have z : avg (signs D) (fun σ => t*Y σ-c+1) = t * avg (signs D) Y - c + 1 := by
    simp only [avg,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,signs_mem.2,mul_one,one_mul]
    congr 2; rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm ..
  rw [z] at u; change t * avg (signs D) Y ≤ c; linarith

#print axioms choose_edge
end
end TransportGame.Pool.Threshold
