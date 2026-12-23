import Pure.TransportCrossing
import Pure.TransportSelectedTail

/-! A row of independent, possibly unequal Bernoulli slots. Zero rates
pad unused suffixes. The mean and variance price are the total intensity. -/
namespace TransportGame.Pool.Slots
open Finset Real Crossing Threshold
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Fin n → ℝ}

def mass (p : Fin n → ℝ) := joint (fun j => bit (p j))

def rate (p : Fin n → ℝ) := ∑ j, p j

def count (x : Word n) := hits x true

variable (v : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
include v

theorem valid_mass : mass p ∈ stdSimplex ℝ _ := joint_mem fun i => valid (v i)

theorem intensity : avg (mass p) count = rate p := by
  unfold count hits mass rate; rw [avg_sum]; apply sum_congr rfl; intro i _
  rw [marginal (fun j => valid (v j)) i (hit true),avg,Fintype.sum_bool]; simp [bit,hit]

theorem noise : avg (mass p) (fun x => (count x-rate p)^2) ≤ rate p := by
  simpa [count,mass,rate,bit] using SplitScore.count_variance (fun i => valid (v i)) true

theorem copies : avg (mass p) (fun x => avg (mass p) (fun y => (count x-count y)^2)) ≤ 4*rate p := by
  have h (x y : Word n) : (count x-count y)^2 ≤ 2*(count x-rate p)^2+2*(count y-rate p)^2 := by
    nlinarith only [sq_nonneg (count x+count y-2*rate p)]
  have m := valid_mass v
  have a {A : Type} [Fintype A] (w f g : A → ℝ) : avg w (fun x => f x+g x) = avg w f + avg w g := by
    simp [avg,mul_add,sum_add_distrib]
  refine le_trans (avg_le m fun x => avg_le m (h x)) ?_
  simp_rw [a,avg_const m,avg_scale]; linarith only [noise v]

theorem mgf (t : ℝ) : avg (mass p) (fun x => exp (t*count x)) ≤ exp (rate p*(exp t-1)) := by
  unfold mass rate count hits; simp only [mul_sum,sum_mul,exp_sum]
  rw [independent _ (fun _ b => exp (t*hit true b))]
  refine prod_le_prod (fun i _ => sum_nonneg fun b _ => mul_nonneg ((valid (v i)).1 b) (exp_pos _).le) fun i _ => ?_
  rw [avg,Fintype.sum_bool]; simp [bit,hit]; linarith only [add_one_le_exp (p i*(exp t-1))]

theorem two_mgf {t : ℝ} (ht : |t| ≤ 1) :
    avg (mass p) (fun x => avg (mass p) (fun y => exp (t*(count x-count y)))) ≤ exp (2*rate p*t^2) := by
  have e : avg (mass p) (fun x => avg (mass p) (fun y => exp (t*(count x-count y)))) =
      avg (mass p) (fun x => exp (t*count x)) * avg (mass p) (fun y => exp (-t*count y)) := by
    simp only [mul_sub]; simp only [sub_eq_add_neg,exp_add,neg_mul,avg_scale]; simp only [avg,← mul_assoc,← sum_mul]
  rw [e]; have hv := valid_mass v
  refine (mul_le_mul (mgf v t) (mgf v (-t)) (sum_nonneg fun y _ => mul_nonneg (hv.1 _) (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have r : 0 ≤ rate p := sum_nonneg fun i _ => (v i).1
  have a := (abs_le.mp (abs_exp_sub_one_sub_id_le ht)).2
  have b := (abs_le.mp (abs_exp_sub_one_sub_id_le (show |-t| ≤ 1 by rwa [abs_neg]))).2
  linarith only [mul_le_mul_of_nonneg_left a r,mul_le_mul_of_nonneg_left b r]

theorem cosh_mgf {t : ℝ} (ht : |t| ≤ 1) :
    avg (mass p) (fun x => avg (mass p) (fun y => cosh (t*|count x-count y|))) ≤ exp (2*rate p*t^2) := by
  have hz (x y : Word n) : cosh (t*|count x-count y|) =
      (exp (t*(count x-count y))+exp (-t*(count x-count y)))/2 := by
    rw [← cosh_abs,abs_mul,abs_abs,← abs_mul,cosh_abs,cosh_eq,neg_mul]
  have av {A : Type} [Fintype A] (q r s : A → ℝ) : avg q (fun i => (r i+s i)/2) = (avg q r + avg q s)/2 := by
    simp only [avg,← mul_div_assoc,mul_add,sum_add_distrib,← sum_div]
  simp_rw [hz,av]
  have k := two_mgf v (show |-t| ≤ 1 by rwa [abs_neg]); rw [neg_sq] at k
  linarith only [k,two_mgf v ht]

#print axioms cosh_mgf
end
end TransportGame.Pool.Slots
