import Pure.TransportGhost
import Pure.TransportRead
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Expose independent blocks in any order. A ghost difference envelope
with an even exponential moment controls the centered log moment generating
function of an arbitrary separately bounded statistic, including maxima. -/
namespace TransportGame.Pool.Threshold
open Finset Real Function
open scoped Classical
noncomputable section
variable {D U I : Type} [Fintype D] [DecidableEq D] [Fintype U] [Fintype I]

theorem commute (p : U → ℝ) (q : I → ℝ) (f : U → I → ℝ) :
    avg p (fun u => avg q (f u)) = avg q (fun i => avg p (fun u => f u i)) := by
  simp only [avg,mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem exp_mean {p : U → ℝ} (hp : p ∈ stdSimplex ℝ U) (f : U → ℝ) :
    exp (avg p f) ≤ avg p (fun u => exp (f u)) := by
  let m := avg p f
  have h (u : U) : exp m * (f u - m + 1) ≤ exp (f u) := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos m).le).trans_eq ?_; rw [← exp_add]; congr 1; ring
  refine le_trans ?_ (avg_le hp h)
  rw [avg_scale]; have e : avg p (fun u => f u-m+1) = 1 := by
    simp only [avg,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,hp.2,one_mul,m]; simp
  rw [e,mul_one]

theorem diff_mgf {p : U → ℝ} (hp : p ∈ stdSimplex ℝ U) (f : U → ℝ)
    (t : ℝ) (b : U → U → ℝ) (bd : ∀ x y, |f x-f y| ≤ b x y) :
    avg p (fun x => exp (t*(f x-avg p f))) ≤ avg p (fun x => avg p (fun y => cosh (t*b x y))) := by
  let g (x y : U) := exp (t*(f x-f y))
  refine le_trans (b:=avg p (fun x => avg p (g x))) (avg_le hp ?_) ?_
  · intro x; apply le_trans _ (exp_mean hp (fun y => t*(f x-f y)))
    rw [avg_scale,show avg p (fun y => f x - f y) = f x - avg p f by simp [avg,mul_sub,sum_sub_distrib,← sum_mul,hp.2]]
  have av {a : Type} [Fintype a] (q r s : a → ℝ) : avg q (fun i => (r i+s i)/2) = (avg q r + avg q s)/2 := by
    simp only [avg,← mul_div_assoc,mul_add,sum_add_distrib,← sum_div]
  have e (x y : U) : (g x y+g y x)/2 ≤ cosh (t*b x y) := by
    rw [show (g x y+g y x)/2 = cosh (t*(f x-f y)) by rw [cosh_eq]; unfold g; rw [← mul_neg,neg_sub]]
    rw [cosh_le_cosh,abs_mul,abs_mul]; exact mul_le_mul_of_nonneg_left ((bd _ _).trans (le_abs_self _)) (abs_nonneg _)
  refine le_trans ?_ (avg_le hp (fun x => avg_le hp (e x)))
  simp_rw [av]; rw [← commute p p g]; linarith

theorem block_mgf {P : D → U → ℝ} (v : ∀ i, P i ∈ stdSimplex ℝ U) (f : (D → U) → ℝ)
    (t : ℝ) (b : D → U → U → ℝ) (C : D → ℝ)
    (bd : ∀ i x a d, |f (update x i a)-f (update x i d)| ≤ b i a d)
    (mom : ∀ i, avg (P i) (fun a => avg (P i) (fun d => cosh (t*b i a d))) ≤ exp (C i)) :
    avg (joint P) (fun x => exp (t*(f x-avg (joint P) f))) ≤ exp (∑ i, C i) := by
  let w := joint P
  have hw : w ∈ stdSimplex ℝ _ := joint_mem v
  let F (S : Finset D) (x : D → U) := avg w (fun y => f (S.piecewise x y))
  have step (S : Finset D) (i : D) (hi : i ∉ S) (x : D → U) :
      avg (P i) (fun a => exp (t*(F (insert i S) (update x i a)-avg w f))) ≤
      exp (C i)*exp (t*(F S x-avg w f)) := by
    let g (a : U) (y : D → U) := f (update (S.piecewise x y) i a)
    let m (a : U) := avg w (g a)
    have eq (a : U) : F (insert i S) (update x i a) = m a := by
      have z (y : D → U) : S.piecewise (update x i a) y = S.piecewise x y := by
        funext j; simp only [piecewise,update_apply]; split_ifs <;> first | rfl | grind
      unfold F; simp only [piecewise_insert,z,update_self]; rfl
    have cm : avg (P i) m = F S x := by
      have z (a : U) (y : D → U) : update (S.piecewise x y) i a = S.piecewise x (update y i a) := by
        funext j; simp only [piecewise,update_apply]; split_ifs <;> first | rfl | grind
      unfold m g; simp_rw [z]; exact refresh v i (fun y => f (S.piecewise x y))
    have bound (a d : U) : |m a - m d| ≤ b i a d := by
      have z : m a - m d = avg w (fun y => g a y - g d y) := by simp [m,avg,mul_sub,sum_sub_distrib]
      rw [z]; refine le_trans (b:=avg w (fun y => |g a y - g d y|)) ?_ ?_
      · unfold avg; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by rw [abs_mul,abs_of_nonneg (hw.1 y)])
      · exact (avg_le hw (fun y => bd i (S.piecewise x y) a d)).trans_eq (avg_const hw _)
    have q := (diff_mgf (v i) m t (b i) bound).trans (mom i)
    rw [cm] at q
    refine le_trans ?_ (mul_le_mul_of_nonneg_right q (exp_pos _).le)
    rw [mul_comm,← avg_scale]; apply avg_le (v i); intro a; rw [eq,← exp_add,exp_le_exp]; linarith
  have h (S : Finset D) : avg w (fun x => exp (t*(F S x-avg w f))) ≤ exp (∑ i ∈ S, C i) := by
    induction S using Finset.induction_on with
    | empty => simp [F,avg_const hw]
    | @insert i S hi ih =>
      rw [sum_insert hi,exp_add]
      refine le_trans (b:=avg w (fun x => exp (C i)*exp (t*(F S x-avg w f)))) ?_ ?_
      · unfold w; rw [← refresh v i (fun x => exp (t*(F (insert i S) x-avg (joint P) f))),commute]
        exact avg_le hw (step S i hi)
      · rw [avg_scale]; exact mul_le_mul_of_nonneg_left ih (exp_pos _).le
  simpa [F,avg_const hw] using h univ

#print axioms block_mgf
end
end TransportGame.Pool.Threshold
