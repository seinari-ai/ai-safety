import Pure.TransportStopClock

/-! Two independent completed clocks. An even exponential moment gives
both the replacement envelope and its second moment at the intensity scale. -/
namespace TransportGame.Pool.Crossing
open Finset Real Threshold
open scoped Classical
noncomputable section
variable {n k : ℕ} {p t : ℝ} {q : Fin k → ℝ}

theorem even_mgf {U : Type} [Fintype U] {w : U → ℝ} (hw : w ∈ stdSimplex ℝ U) (f : U → ℝ)
    {a b : ℝ} (pos : avg w (fun x => exp (t*f x)) ≤ exp a)
    (neg : avg w (fun x => exp (-t*f x)) ≤ exp b) :
    avg w (fun x => avg w (fun y => cosh (t*|f x-f y|))) ≤ exp (a+b) := by
  let F := fun x y => exp (t*(f x-f y))
  have hz (x y : U) : cosh (t*|f x-f y|) = (F x y+F y x)/2 := by
    rw [← cosh_abs,abs_mul,abs_abs,← abs_mul,cosh_abs,cosh_eq,← mul_neg,neg_sub]
  have av (r s : U → ℝ) : avg w (fun i => (r i+s i)/2) = (avg w r + avg w s)/2 := by
    simp only [avg,← mul_div_assoc,mul_add,sum_add_distrib,← sum_div]
  simp_rw [hz,av]; rw [← commute w w F,add_self_div_two,exp_add]
  have e : avg w (fun x => avg w (F x)) = avg w (fun x => exp (t*f x)) * avg w (fun y => exp (-t*f y)) := by
    unfold F; simp only [mul_sub]; simp only [sub_eq_add_neg,exp_add,neg_mul,avg_scale]; simp only [avg,← mul_assoc,← sum_mul]
  rw [e]; exact mul_le_mul pos neg (sum_nonneg fun y _ => mul_nonneg (hw.1 _) (exp_pos _).le) (exp_pos _).le

variable (hp : p ∈ Set.Icc (0:ℝ) 1) (hv : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
include hp hv

theorem clock_even (ht : |t| ≤ 1/8) :
    avg (law p q n) (fun x => avg (law p q n) (fun y => cosh (t*|completed p x-completed p y|))) ≤
      exp (8*Slots.rate q*t^2) := by
  refine (even_mgf (law_mem hp hv) (completed p) (completed_mgf hp hv ht)
    (completed_mgf hp hv (show |-t| ≤ 1/8 by rwa [abs_neg]))).trans_eq ?_; congr 1; ring

theorem clock_variance :
    avg (law p q n) (fun x => avg (law p q n) (fun y => (completed p x-completed p y)^2)) ≤
      24*Slots.rate q := by
  let v := 1+Slots.rate q
  have vp : 1 ≤ v := le_add_of_nonneg_right (sum_nonneg fun i _ => (hv i).1)
  have sp : 1 ≤ √v := by simpa using sqrt_le_sqrt vp
  have z : 0 < v := by linarith
  let u := 1/(8*√v)
  have up : 0 < u := by unfold u; positivity
  have e : u^2*(64*v) = 1 := by unfold u; rw [div_pow,mul_pow,sq_sqrt z.le]; field_simp; norm_num
  have a := clock_even (n:=n) hp hv (show |u| ≤ 1/8 by rw [abs_of_pos up]; exact one_div_le_one_div_of_le (by norm_num) (by linarith))
  have b : exp (8*Slots.rate q*u^2) ≤ 1+12*Slots.rate q*u^2 := by
    have nn : 0 ≤ Slots.rate q := sum_nonneg fun i _ => (hv i).1
    have h : 8*Slots.rate q*u^2 ≤ 1/2 := by unfold v at e; nlinarith only [e,sq_nonneg u]
    have a := (abs_le.mp (abs_exp_sub_one_sub_id_le (show |8*Slots.rate q*u^2| ≤ 1 by rw [abs_of_nonneg (by positivity)]; linarith))).2
    nlinarith only [a,mul_le_mul_of_nonneg_left h (show 0 ≤ 8*Slots.rate q*u^2 by positivity)]
  let w := law p q n
  have vw : w ∈ stdSimplex ℝ _ := law_mem hp hv
  have lo (r : ℝ) : 1+(u^2/2)*r^2 ≤ cosh (u*|r|) := by
    have q : 0 ≤ u*|r|/2 := by positivity
    have h := pow_le_pow_left₀ q (self_le_sinh_iff.mpr q) 2
    rw [div_pow,mul_pow,sq_abs] at h
    have j := cosh_two_mul (u*|r|/2); rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at j
    linarith only [j,h,cosh_sq_sub_sinh_sq (u*|r|/2)]
  have l := (avg_le vw fun x => avg_le vw fun y => lo (completed p x-completed p y)).trans (a.trans b)
  have plus (f : Sample n k → ℝ) : avg w (fun x => 1+f x) = 1+avg w f := by simp [avg,mul_add,sum_add_distrib,vw.2]
  simp only [plus,avg_scale] at l
  apply le_of_mul_le_mul_left _ (show 0 < u^2/2 by positivity)
  linarith only [l]

#print axioms clock_variance
end
end TransportGame.Pool.Crossing
