import Approx.Form
import ConvexReports.Walsh

/-! # A finite cube variance bound and the linear variance identity -/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.Ball
open JL Walsh

variable {X : Type*} [DecidableEq X] [Fintype X]

def flip (i : X) (s : Finset X) := if i ∈ s then s.erase i else insert i s

omit [Fintype X] in
theorem flip_bit (i j : X) (s : Finset X) :
    bit (flip i s) j = if j = i then -bit s j else bit s j := by
  by_cases hj : j = i <;> by_cases hi : i ∈ s <;> simp [flip,bit,hj,hi]

omit [Fintype X] in
theorem flip_sign (i : X) (s t : Finset X) :
    sign (flip i s) t = (if i ∈ t then -1 else 1) * sign s t := by
  have he (j : X) : bit (flip i s) j = (if j = i then -1 else 1)*bit s j := by
    rw [flip_bit]; split <;> simp
  simp only [sign,he,prod_mul_distrib,prod_ite_eq']

def changeAt (f : Vector (Finset X)) (i : X) (s : Finset X) : ℝ := (f s - f (flip i s))/2

theorem transform (f : Vector (Finset X)) (i : X) (t : Finset X) :
    coeff t (changeAt f i) = if i ∈ t then coeff t f else 0 := by
  have hi : Function.Involutive (flip i) := by
    intro s; by_cases h : i ∈ s <;> simp [flip,h]
  have ha : (∑ s : Finset X, sign s t * f (flip i s)) =
      (if i ∈ t then -1 else 1) * coeff t f := by
    rw [← Equiv.sum_comp hi.toPerm (fun s => sign s t * f (flip i s)),coeff_apply,mul_sum]
    exact sum_congr rfl fun s _ => by
      change sign (flip i s) t * f (flip i (flip i s)) = _
      rw [hi s,flip_sign,mul_assoc]
  rw [coeff_apply]
  simp only [changeAt,mul_div_assoc',mul_sub,← Finset.sum_div,sum_sub_distrib,ha,← coeff_apply]
  split <;> ring

theorem parseval (f : Vector (Finset X)) :
    (∑ t, (coeff t f)^2) = (2:ℝ)^Fintype.card X * ∑ s, (f s)^2 := by
  have h (s u : Finset X) : (∑ t, sign s t * sign u t) =
      if s = u then (2:ℝ)^Fintype.card X else 0 := by
    simpa only [transpose s,transpose u] using orthogonal s u
  simp only [coeff_apply,pow_two,Finset.sum_mul_sum]
  rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro s _; rw [sum_comm]
  simp_rw [mul_mul_mul_comm (sign s _) (f s),← sum_mul,h]
  simp

theorem variance (f : Vector (Finset X)) (hf : ∀ s, f sᶜ = - f s) :
    (∑ s, (f s)^2) ≤ ∑ s, ∑ i, (changeAt f i s)^2 := by
  have h₀ : coeff ∅ f = 0 := by
    have h : (∑ s, - f s) = ∑ s, f s := by
      rw [← Equiv.sum_comp (show Function.Involutive (fun s : Finset X => sᶜ) from compl_compl).toPerm f]
      exact sum_congr rfl fun s _ => (hf s).symm
    rw [sum_neg_distrib] at h
    simp [coeff_apply,sign]; linarith
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^Fintype.card X by positivity)
  rw [← parseval,sum_comm,mul_sum]
  simp_rw [← parseval,transform]
  rw [sum_comm]
  refine sum_le_sum (fun t _ => ?_)
  rcases t.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp [h₀]
  simpa only [if_pos hi] using single_le_sum (s := univ)
    (f := fun j => (if j ∈ t then coeff t f else 0)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem bit_avg (i j : X) : (∑ s : Finset X, bit s i * bit s j) =
    if i = j then (Fintype.card (Finset X):ℝ) else 0 := by
  simpa [sign,Fintype.card_finset] using orthogonal ({i}:Finset X) {j}

theorem energy (x : Vector X) : (∑ s : Finset X, (dot x (bit s))^2) =
    Fintype.card (Finset X) * sq x := by
  simp only [dot,sq,pow_two,Finset.sum_mul_sum]
  rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i _; rw [sum_comm]
  simp_rw [mul_mul_mul_comm (x i) (bit _ i),← mul_sum,bit_avg]
  simp [mul_comm]

end ConvexReports.Approx.Ball
