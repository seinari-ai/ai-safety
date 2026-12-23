import Approx.Layers

/-! # Operator norm of a centered ordering matrix -/

noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace ConvexReports.Approx.Arrange
open Ball JL

variable {X : Type*} [Fintype X] {U : Mat X} {C D : ℝ}

theorem cut_to_bound (hC : 0 ≤ C) (h : ∀ s t, |rect U s t| ≤ C * bill #s #t) :
    bound U (72 * C * q (Fintype.card X)) := by
  intro x
  let n := Fintype.card X
  let b := 6 * √(sq x) * C
  have hb : 0 ≤ b := by unfold b; positivity
  have ha := mul_nonneg hb (q_nonneg n)
  have he (s : Finset X) : |∑ i ∈ s, act U x i| ≤ price (b * q n) b #s := by
    have hs := q_nonneg #s
    let y (j) := ∑ i ∈ s, U i j
    have hi (t : Finset X) : |∑ j ∈ t, y j| ≤ price (C*q #s ^ 3) (C*q #s) #t := by
      unfold y
      rw [sum_comm,← rect]
      exact (h s t).trans_eq (by unfold price bill; ring)
    rw [show (∑ i ∈ s, act U x i) = dot x y by
      simp only [act,dot,y,mul_sum]; rw [sum_comm]; simp only [mul_comm]]
    exact (lift_cut (by positivity) (by positivity) hi x).trans_eq (by unfold price b n; ring)
  apply (lift_cut ha hb he x).trans_eq
  unfold b n
  linear_combination 72*C*q (Fintype.card X) * sq_sqrt (sq_nonneg' x)

variable [DecidableEq X]

def rate (n : ℕ) (D : ℝ) := 1440000000 * D * √(n:ℝ) / H n

theorem rate_pos {n : ℕ} (hn : 0 < n) (h : 0 < D) : 0 < rate n D :=
  div_pos (by positivity) (pos n)

theorem spectral (ht : twin U) (h : spread U D) (hd : ∀ i j, |U i i - U j j| ≤ 2*D)
    (hn : 3 ≤ Fintype.card X) : ∃ c, bound (off U c) (rate (Fintype.card X) D) := by
  obtain ⟨i,j,hij⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card X by omega)
  let c := 𝔼 p : Equiv.Perm X, U (p i) (p j)
  have hu := swap_off ht h hd c
  refine ⟨c,?_⟩
  have he := cut_to_bound (mul_nonneg (by norm_num : (0:ℝ) ≤ 400) hu.nonneg)
    (hu.all (recenter U hij) hn (fun i => if_pos rfl))
  rw [show 72 * (400 * factor (Fintype.card X) D) * q (Fintype.card X) = rate (Fintype.card X) D
    by unfold factor rate; rw [← q_two]; ring] at he
  exact he

end ConvexReports.Approx.Arrange
