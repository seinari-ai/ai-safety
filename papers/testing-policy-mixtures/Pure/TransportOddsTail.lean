import Pure.TransportOddsMass

/-! Exponential control of the exceptional-panel cost and the unrepaired
likelihood ratio. Both estimates precede extraction and adaptive stopping. -/
namespace TransportGame.Pool.Odds
open Finset Real
open scoped Classical
noncomputable section
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] {t α L : ℝ}

private theorem div_sum {A : Type} [Fintype A] (f : A → ℝ) (x : ℝ) : (∑ i, f i / x) = (∑ i, f i) / x := by
  simp only [div_eq_mul_inv,sum_mul]

def penalty (t : ℝ) (u : I → Option Bool) := exp (2/t * load t u - 1/t)

theorem penalty_le (tp : 0 < t) (tl : t*L ≤ 1)
    (a : α = 1/(128*(Fintype.card I:ℝ)*t)) (np : 0 < (Fintype.card I:ℝ)) :
    avg (joint (fun _ : I => prior α)) (penalty t) ≤ exp (-(7*L/8)) := by
  have ap : 0 < α := by rw [a]; positivity
  let f (x : Option Bool) := prior α x * exp (2/t * weight t x)
  have prod : avg (joint (fun _ : I => prior α)) (penalty t) = (∑ x, f x)^Fintype.card I / exp (1/t) := by
    simp only [avg,penalty,exp_sub,load,mul_sum,exp_sum,joint,← mul_div_assoc,div_sum,← prod_mul_distrib]
    change (∑ x : I → Option Bool, ∏ i, f (x i)) / _ = _
    rw [← Fintype.prod_sum (fun _ : I => f),prod_const,card_univ]
  have ex : exp 2 ≤ 9 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]; nlinarith [exp_one_lt_d9,exp_pos 1]
  have eq : ∑ x, f x = 1 + α * (exp 2-1) := by
    rw [Fintype.sum_option,Fintype.sum_bool]
    simp only [f,prior,weight,if_true,reduceCtorEq,if_false,mul_zero,exp_zero,div_mul_cancel₀ _ tp.ne']; ring
  have dom : ∑ x, f x ≤ exp (8*α) := by
    rw [eq]; linarith only [mul_le_mul_of_nonneg_left ex ap.le,add_one_le_exp (8*α)]
  have nn : 0 ≤ ∑ x, f x := by rw [eq]; have := one_le_exp (by norm_num : (0:ℝ) ≤ 2); nlinarith
  rw [prod]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ nn dom _) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_sub,exp_le_exp,a]
  rw [show (Fintype.card I:ℝ)*(8*(1/(128*Fintype.card I*t))) - 1/t = -(15/16)/t by field_simp; ring]
  rw [div_le_iff₀ tp]; linarith only [tl]

variable {p q : D → ℝ}

theorem product_affine (hp : p ∈ stdSimplex ℝ D) (hq : q ∈ stdSimplex ℝ D) (pos : ∀ d, 0 < q d)
    (hl : 8 ≤ L) (small : (Fintype.card I:ℝ)*chi p q ≤ L/1024)
    (f : (I → D) → ℝ) (hf : ∀ d, f d ∈ Set.Icc (0:ℝ) 1) :
    avg (joint (fun _ : I => p)) f ≤ 1/16 + exp (L/2) * avg (joint (fun _ : I => q)) f := by
  let P := joint (fun _ : I => p); let Q := joint (fun _ : I => q); let M := exp (L/2)
  have pm : 0 < M := exp_pos _
  have step (d : I → D) : P d * f d ≤ P d * P d / Q d / (4*M) + M * (Q d * f d) := by
    have pq : 0 < Q d := pos_joint pos _
    have h := mul_le_mul_of_nonneg_right (sq_nonneg (P d - 2*M*Q d)) (hf d).1
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity),le_div_iff₀ pq]
    linarith only [h,mul_le_mul_of_nonneg_left (hf d).2 (sq_nonneg (P d))]
  have z := sum_le_sum (s := univ) (fun d _ => step d)
  rw [sum_add_distrib,div_sum,← mul_sum] at z
  refine z.trans (add_le_add ?_ le_rfl)
  change cross P P Q / (4*M) ≤ 1/16
  have nn : 0 ≤ chi p q := sum_nonneg fun d _ => div_nonneg (sq_nonneg _) (pos d).le
  unfold P Q; rw [cross_joint,← sub_add_cancel (cross p p q) 1,← chi_eq hp hq pos,div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans ?_
  rw [← exp_nat_mul]; unfold M
  have le : (Fintype.card I:ℝ) * chi p q + (1+1) ≤ L/2 := by linarith
  have b := exp_le_exp.mpr le
  rw [exp_add,exp_add] at b
  have k : 4 ≤ exp 1 * exp 1 := by nlinarith [exp_one_gt_d9]
  linarith only [b,mul_le_mul_of_nonneg_left k (exp_pos ((Fintype.card I:ℝ)*chi p q)).le]

#print axioms product_affine
#print axioms penalty_le
end
end TransportGame.Pool.Odds
