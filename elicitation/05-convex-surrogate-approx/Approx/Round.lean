import Approx.SignFrame

/-! # Rounding an operator by a finite average of bounded squares

This uses real signs and scalar sine. With scale 1/64, the quadratic
residual costs at most half the coefficient of the target operator.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace ConvexReports.Approx.Ball
open JL Walsh

variable {X : Type*} [DecidableEq X] [Fintype X] {U : Mat X}

theorem corr (x y : Vector X) :
    (∑ s : Finset X, dot x (bit s) * dot y (bit s)) = Fintype.card (Finset X) * dot x y := by
  simp only [dot,Finset.sum_mul_sum]
  rw [mul_sum,sum_comm]
  apply sum_congr rfl; intro i _; rw [sum_comm]
  simp_rw [mul_mul_mul_comm (x i) (bit _ i),← mul_sum,bit_avg]
  simp [mul_comm]

theorem scalar_error (a b r : ℝ) : |(a+b/64+r)^2 - a^2 - a*b/32| ≤
    a^2/128 + b^2/2048 + 130*r^2 := by
  apply abs_le.mpr
  constructor
  · linarith only [sq_nonneg (a+128*r),sq_nonneg (b/64+r),sq_nonneg r,sq_nonneg b]
  linarith only [sq_nonneg (a-128*r),sq_nonneg (b/64-r)]

def sample (U : Mat X) (s : Finset X) (i : X) := bit s i + sin (phase U s i)

theorem size (U : Mat X) (s : Finset X) (i : X) : |sample U s i| ≤ 2 := by
  apply (abs_add_le ..).trans
  have hh : |bit s i| = 1 := by unfold bit; split <;> norm_num
  linarith [abs_sin_le_one (phase U s i)]

theorem sampled (h : Good U) (x : Vector X) :
    |(∑ s, (dot x (sample U s))^2) - Fintype.card (Finset X) * sq x -
      Fintype.card (Finset X) * form U x / 32| ≤ Fintype.card (Finset X) * sq x / 64 := by
  have he (s) : dot x (sample U s) = dot x (bit s) + dot (act U x) (bit s) / 64 +
      dot x (rest U s) := by
    rw [← commute h.flip]
    simp only [dot,sample,rest,err,phase,Finset.sum_div,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hp := (abs_sum_le_sum_abs (fun s => (dot x (sample U s))^2 - (dot x (bit s))^2 -
    dot x (bit s) * dot (act U x) (bit s) / 32) univ).trans (sum_le_sum fun s _ => by
      simp only [he]; exact scalar_error _ _ (dot x (rest U s)))
  simp only [sum_sub_distrib,← Finset.sum_div,energy,corr,sum_add_distrib,← mul_sum] at hp
  apply hp.trans
  linarith only [frame h x,mul_le_mul_of_nonneg_left (h.action x) (Nat.cast_nonneg
    (Fintype.card (Finset X)) : (0:ℝ) ≤ _),mul_nonneg (Nat.cast_nonneg (Fintype.card (Finset X)))
    (sq_nonneg' x)]

def eye (X : Type*) [DecidableEq X] : Mat X := fun i j => if j = i then 1 else 0

def gram (U : Mat X) : Mat X := (Fintype.card (Finset X):ℝ)⁻¹ • ∑ s, outer (sample U s)

def slack (U : Mat X) : Mat X := gram U - eye X - (1/32:ℝ) • U

theorem gram_form (U : Mat X) (x : Vector X) : form (gram U) x =
    (Fintype.card (Finset X):ℝ)⁻¹ * ∑ s, (dot x (sample U s))^2 := by
  conv_rhs => enter [2,2,s]; rw [← apply_outer]
  simp only [gram,form,act,dot,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro i _
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem slack_small (h : Good U) : bound (slack U) (1/64) := by
  intro x
  have he : form (slack U) x = form (gram U) x - form (eye X) x - form U x / 32 := by
    simp only [slack,form,act,dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,
      Finset.sum_div,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hid : form (eye X) x = sq x := by simp [form,act,dot,eye,sq,ite_mul,pow_two]
  have hn : (0:ℝ) < Fintype.card (Finset X) := by positivity
  rw [he,hid,gram_form]
  apply le_of_mul_le_mul_left _ hn
  rw [← abs_of_pos hn,← abs_mul,abs_of_pos hn,mul_sub,mul_sub,mul_inv_cancel_left₀ hn.ne']
  rw [← mul_div_assoc]
  apply (sampled h x).trans_eq; ring

end ConvexReports.Approx.Ball
