import Approx.Steps

/-! # Lifting a cut estimate to real coordinates

Remove the minimum, assigning the last increment of the price to that
index. This is summation by parts without a choice of order on ties.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace ConvexReports.Approx.Arrange
open JL

variable {X : Type*} {x y : Vector X} {a b : ℝ}

theorem peel (hy : ∀ s : Finset X, |∑ i ∈ s, y i| ≤ price a b #s)
    (s : Finset X) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∃ u : Vector X, (∑ i ∈ s, u i) = price a b #s ∧ (∑ i ∈ s, u i ^ 2) ≤ budget a b #s ∧
      |∑ i ∈ s, x i * y i| ≤ ∑ i ∈ s, x i * u i := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|he
    · exact ⟨0,by simp [he,price,budget,reserve]⟩
    obtain ⟨j,hj,hmin⟩ := s.exists_min_image x he
    let t := s.erase j
    have hk : #t+1 = #s := card_erase_add_one hj
    obtain ⟨v,hv,hw,hm⟩ := ih t (erase_ssubset hj) (x := fun i => x i - x j)
      (fun i hi => sub_nonneg.mpr (hmin _ (mem_of_mem_erase hi)))
    let c := price a b #s - price a b #t
    let u (i : X) := if i = j then c else v i
    have eu (i) (hi : i ∈ t) : u i = v i := if_neg (ne_of_mem_erase hi)
    have ej : u j = c := if_pos rfl
    have hs : (∑ i ∈ s, u i) = price a b #s := by
      rw [← sum_erase_add _ _ hj,sum_congr rfl eu,ej,hv]; unfold c; ring
    refine ⟨u,hs,?_,?_⟩
    · rw [← sum_erase_add _ _ hj,sum_congr rfl (fun i hi => congrArg (· ^ 2) (eu i hi)),ej]
      apply (add_le_add_left hw _).trans
      unfold c; rw [← hk]; exact step a b #t
    have split (z : Vector X) : (∑ i ∈ s, x i * z i) =
        (∑ i ∈ t, (x i - x j) * z i) + x j * ∑ i ∈ s, z i := by
      simp only [t,sum_erase_eq_sub hj,sub_mul,sum_sub_distrib,← mul_sum]; ring
    rw [split y,split u,hs,sum_congr rfl (fun i hi => congrArg ((x i - x j) * ·) (eu i hi))]
    refine (abs_add_le ..).trans (add_le_add hm ?_)
    rw [abs_mul,abs_of_nonneg (hx _ hj)]
    exact mul_le_mul_of_nonneg_left (hy s) (hx _ hj)

variable [Fintype X]

theorem lift_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : ∀ s : Finset X, |∑ i ∈ s, y i| ≤ price a b #s)
    (hx : ∀ i, 0 ≤ x i) : |dot x y| ≤ √(sq x) * (3 * (a + b*q (Fintype.card X))) := by
  obtain ⟨u,_,hu,he⟩ := peel hy univ (x := x) (fun i _ => hx i)
  rw [card_univ] at hu
  have hq := q_nonneg (Fintype.card X)
  refine he.trans (le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq univ x u) |>.trans ?_)
  rw [sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨by positivity,hu.trans (budget_le ha hb _)⟩)
    (sqrt_nonneg _)

theorem lift_cut (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : ∀ s : Finset X, |∑ i ∈ s, y i| ≤ price a b #s)
    (x : Vector X) : |dot x y| ≤ 6 * √(sq x) * (a + b*q (Fintype.card X)) := by
  have hq := q_nonneg (Fintype.card X)
  have he (z : Vector X) (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, (z i)^2 ≤ (x i)^2) :
      |dot z y| ≤ √(sq x) * (3 * (a + b*q (Fintype.card X))) :=
    (lift_pos ha hb hy hz).trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt
      (sum_le_sum (fun i _ => hw i))) (by positivity))
  have hp := he (fun i => max (x i) 0) (fun i => le_max_right ..)
    (fun i => by rw [max_def]; split <;> simp [sq_nonneg])
  have hm := he (fun i => max (-x i) 0) (fun i => le_max_right ..)
    (fun i => by rw [max_def]; split <;> simp [sq_nonneg])
  rw [show dot x y = dot (fun i => max (x i) 0) y - dot (fun i => max (-x i) 0) y by
    simp only [dot,← sum_sub_distrib,← sub_mul,max_zero_sub_eq_self]]
  linarith only [(abs_sub ..).trans (add_le_add hp hm)]

end ConvexReports.Approx.Arrange
