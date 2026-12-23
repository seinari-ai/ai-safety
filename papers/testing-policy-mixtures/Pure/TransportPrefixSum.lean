import Pure.TransportFeedbackTape

/-! A contraction averaged across fixed auxiliary tapes at every prefix
sums to a contraction of the full physical experiment. -/
namespace TransportGame.Pool.Physical
open Finset
open scoped Classical
noncomputable section
variable {A G D : Type} [Fintype A] [Fintype G] [Fintype D]

theorem prefix_sum (M H : ℕ) (w : A → ℝ) {P : G → D → ℝ} {p : A → Clock.History G D → G → ℝ}
    (hp : ∀ a h, p a h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (C : A → Clock.History G D → ℝ)
    (step : ∀ h : Clock.History G D, h.length < H →
      avg w (fun a => reach (weight M P (p a)) h * ∑ o, weight M P (p a) h o * C a (o::h)) ≤
      avg w (fun a => reach (weight M P (p a)) h * C a h)) :
    avg w (fun a => Clock.physical M P (p a) (C a) H []) ≤ avg w (fun a => C a []) := by
  induction H with
  | zero => exact le_rfl
  | succ k ih =>
    refine le_trans ?_ (ih (fun h l => step h (Nat.lt_succ_of_lt l)))
    simp_rw [fun a => physical_succ (hp a) hP M k (C a),fun a => physical_prefix (hp a) hP M k,avg_sum]
    exact sum_le_sum fun u _ => step (List.ofFn u) (by simp)

omit [Fintype G] [Fintype D] in
theorem reach_nonneg {Ω : Type} {W : List Ω → Ω → ℝ} (hw : ∀ h o, 0 ≤ W h o) (h : List Ω) :
    0 ≤ reach W h := by
  induction h with
  | nil => exact zero_le_one
  | cons o h ih => exact mul_nonneg ih (hw _ _)

theorem weight_nonneg {M : ℕ} {P : G → D → ℝ} {p : Clock.History G D → G → ℝ}
    (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hm : 1 ≤ (M:ℝ))
    (h : Clock.History G D) (o : Option (G × D)) : 0 ≤ weight M P p h o := by
  rcases o with _ | ⟨g,a⟩
  · exact sub_nonneg.mpr ((div_le_iff₀ (show 0 < (M:ℝ) by positivity)).mpr (by linarith))
  · exact div_nonneg (mul_nonneg ((hp h).1 g) ((hP g).1 a)) (by positivity)

open Real in
theorem prefix_tail (M H : ℕ) {w : A → ℝ} (hw : w ∈ stdSimplex ℝ A)
    {P : G → D → ℝ} {p : A → Clock.History G D → G → ℝ}
    (hp : ∀ a h, p a h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hm : 1 ≤ (M:ℝ))
    (good : A → Clock.History G D → Prop) (L : A → Clock.History G D → ℝ) (z : ℝ)
    (initial : ∀ a, (if good a [] then exp (L a []) else 0) ≤ 1)
    (step : ∀ h : Clock.History G D, h.length < H →
      avg w (fun a => reach (weight M P (p a)) h * ∑ o, weight M P (p a) h o *
        (if good a (o::h) then exp (L a (o::h)) else 0)) ≤
      avg w (fun a => reach (weight M P (p a)) h * (if good a h then exp (L a h) else 0))) :
    avg w (fun a => Clock.physical M P (p a) (fun h => if good a h ∧ z ≤ L a h then 1 else 0) H []) ≤ exp (-z) := by
  let C := fun a h => if good a h then exp (L a h) else 0
  have e := (prefix_sum M H w hp hP C step).trans ((avg_le hw initial).trans_eq (avg_const hw _))
  have bound := mul_le_mul_of_nonneg_left e (exp_pos (-z)).le
  rw [mul_one,← avg_scale] at bound
  refine le_trans (avg_le hw ?_) bound; intro a
  rw [physical_prefix (hp a) hP,physical_prefix (hp a) hP,mul_sum]
  apply sum_le_sum; intro u _; rw [mul_left_comm (exp (-z))]
  apply mul_le_mul_of_nonneg_left _ (reach_nonneg (weight_nonneg (hp a) hP hm) _)
  unfold C; split
  · rename_i h; rw [if_pos h.1,← exp_add,one_le_exp_iff]; linarith only [h.2]
  · split <;> positivity

#print axioms prefix_sum
#print axioms prefix_tail
end
end TransportGame.Pool.Physical
