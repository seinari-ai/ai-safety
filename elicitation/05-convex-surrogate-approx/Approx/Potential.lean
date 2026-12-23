import Approx.Rademacher

/-! # Finite projection by exponential potentials

Derandomize one row at a time. The tested vectors and the choice of tail
may carry arbitrary additional indices; the number of indices contributes
through the logarithm of their cardinality.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace ConvexReports.Approx.JL

variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] {b : ℝ}

def error (x : Vector I) (t : Finset I) := (draw x univ t)^2 - sq x

theorem one (x : T → Vector I) (c z : T → ℝ) (hb : ∀ j, 4*(c j)^2*(sq (x j))^2 ≤ b)
    (hc : ∀ j, |c j| * sq (x j) ≤ 1/4) :
    ∃ t : Finset I, (∑ j, exp (z j + c j * error (x j) t)) ≤ (∑ j, exp (z j)) * exp b := by
  refine (exists_le_of_sum_le (powerset_nonempty (univ : Finset I)) ?_).imp fun t ht => ht.2
  simp only [exp_add]
  rw [sum_comm,sum_const,nsmul_eq_mul,mul_left_comm,sum_mul]
  apply sum_le_sum
  intro j _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
  exact (centered (x j) univ (c j) (hc j)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hb j)) (Nat.cast_nonneg _))

def residual {d : ℕ} (x : Vector I) (r : Fin d → Finset I) := ∑ i, error x (r i)

theorem batch (x : T → Vector I) (c : T → ℝ) (hb : ∀ j, 4*(c j)^2*(sq (x j))^2 ≤ b)
    (hc : ∀ j, |c j| * sq (x j) ≤ 1/4) (d : ℕ) :
    ∃ r : Fin d → Finset I, (∑ j, exp (c j * residual (x j) r)) ≤
      Fintype.card T * exp (d*b) := by
  induction d with
  | zero => exact ⟨fun _ => ∅,by simp [residual]⟩
  | succ d ih =>
    obtain ⟨r,h⟩ := ih
    obtain ⟨t,ht⟩ := one x c (fun j => c j * residual (x j) r) hb hc
    have he (y : Vector I) : residual y (Fin.cons t r) = residual y r + error y t := by
      rw [residual,Fin.sum_univ_succ]; simp [residual,add_comm]
    refine ⟨Fin.cons t r,?_⟩
    simp only [he,mul_add,Nat.cast_succ,add_mul (d:ℝ),one_mul,exp_add,← mul_assoc]
    simp only [exp_add] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right h (exp_nonneg _))

variable {δ : ℝ} {d : ℕ}

/-- Preserve the squared norms of bounded vectors in additive error. -/
theorem norms (x : T → Vector I) (hx : ∀ i, sq (x i) ≤ 8) (hp : 0 < δ) (hr : δ ≤ 1)
    (hb : 2 * (Fintype.card T:ℝ) ≤ exp (δ^2*d/1024)) :
    ∃ r : Fin d → Finset I, ∀ i, |residual (x i) r| ≤ δ*d := by
  let y : T × Bool → Vector I := fun i => x i.1
  let c : T × Bool → ℝ := fun i => if i.2 then δ/512 else -(δ/512)
  have he (j : T × Bool) : |c j| = δ/512 := by unfold c; split <;> simp <;> positivity
  have hu (j : T × Bool) : |c j| * sq (y j) ≤ δ/64 := by
    rw [he]; linarith [mul_le_mul_of_nonneg_left (hx j.1) hp.le]
  have hg (j : T × Bool) : 4*(c j)^2 * (sq (y j))^2 ≤ δ^2/1024 := by
    have hh := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (sq_nonneg' _)) (hu j) 2
    rw [mul_pow,sq_abs] at hh
    linarith
  obtain ⟨r,hr'⟩ := batch y c hg (fun j => (hu j).trans (by linarith)) d
  have hh (j : T × Bool) : c j * residual (y j) r ≤ δ^2*d/512 := by
    rw [← exp_le_exp]
    refine (single_le_sum (f := fun j => exp (c j * residual (y j) r)) (fun _ _ => exp_nonneg _)
      (mem_univ j)).trans (hr'.trans ?_)
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,mul_comm (Fintype.card T:ℝ)]
    exact (mul_le_mul_of_nonneg_right hb (exp_nonneg _)).trans_eq (by rw [← exp_add]; congr 1; ring)
  refine ⟨r,fun i => ?_⟩
  have hl := hh (i,false)
  have h := hh (i,true)
  simp only [c,y,Bool.false_eq_true,if_false,if_true] at hl h
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith

end ConvexReports.Approx.JL
