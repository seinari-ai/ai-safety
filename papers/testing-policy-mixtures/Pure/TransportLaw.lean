import Pure.TransportFinalNoise

/-! Positive, mass-one, additive path integration. These lemmas need no
finiteness instance for the space of variable-length histories. -/
namespace TransportGame.Pool.OneRow
open Finset Real Physical
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [Fintype G] {M H : ℕ}
  {P : G → D → ℝ} {p : Clock.History G D → G → ℝ}
variable (hm : 1 ≤ (M:ℝ)) (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
include hm hp hP

theorem mono {f g : Clock.History G D → ℝ} (le : ∀ h, f h ≤ g h) (n : ℕ) (h : Clock.History G D) :
    Clock.physical M P p f n h ≤ Clock.physical M P p g n h := by
  induction n generalizing h with
  | zero => exact le h
  | succ n ih =>
    rw [compile hp hP,compile hp hP,tree,tree]; refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_ ((weight_ok hm hp hP h).1 o)
    rw [← compile hp hP,← compile hp hP]; exact ih _

theorem unit (c : ℝ) (n : ℕ) (h : Clock.History G D) : Clock.physical M P p (fun _ => c) n h = c := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [compile hp hP,tree]; simp_rw [← compile hp hP,ih]; exact avg_const (weight_ok hm hp hP h) _

omit hm in
theorem add (f g : Clock.History G D → ℝ) (n : ℕ) (h : Clock.History G D) :
    Clock.physical M P p (fun h => f h+g h) n h = Clock.physical M P p f n h+Clock.physical M P p g n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [compile hp hP,compile hp hP,compile hp hP,tree,tree,tree]
    simp_rw [← compile hp hP,ih,mul_add,sum_add_distrib]

end
end TransportGame.Pool.OneRow
