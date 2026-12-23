import Pure.TransportClippedLaw

/-! A known deterministic relabelling turns live observations into baseline goal observations.
The pivot is the sole stream whose law changes between the two experiments. -/
namespace TransportGame.Pool
open Categorical
open scoped Classical

structure Compared {I D : Type} [Fintype I] [Fintype D] (w : I → ℝ) (p q : I → D → ℝ)
    (flip : D → D) (T h : ℕ) (ε : ℝ) (r : ℝ → ℝ → Prop) : Prop where
  prior : w ∈ stdSimplex ℝ I
  live : ∀ i, p i ∈ stdSimplex ℝ D
  base : ∀ i, q i ∈ stdSimplex ℝ D
  far : ∀ i, ε ≤ tv (p i) (q i)
  convert : ∀ i (f : D → ℝ), avg (q i) f = avg (p i) (fun x => f (flip x))
  indist : ∀ f : (Fin T → D) → (Fin h → D) → ℝ, (∀ u v, f u v ∈ Set.Icc (0:ℝ) 1) →
    r (avg w (fun i => avg (iid (p i) T) (fun u => avg (iid (p i) h) (f u))))
      (avg w (fun i => avg (iid (p i) T) (fun u => avg (iid (q i) h) (f u))))

variable {I D : Type} [Fintype I] [Fintype D]

abbrev Unequal (w : I → ℝ) (p q : I → D → ℝ) (flip : D → D) (T h : ℕ) (ε τ : ℝ) :=
  Compared w p q flip T h ε (fun a b => a-b ≤ τ)

abbrev Confident (w : I → ℝ) (p q : I → D → ℝ) (flip : D → D) (T h : ℕ) (ε L : ℝ) :=
  Compared w p q flip T h ε (fun a b => b ≤ 1/4 + Real.exp (L/2)*a ∧ a ≤ 1/4 + Real.exp (L/2)*b)

theorem Unequal.gap {w : I → ℝ} {p q : I → D → ℝ} {flip : D → D} {T h : ℕ} {ε τ : ℝ}
    (H : Unequal w p q flip T h ε τ) (f : (Fin T → D) → (Fin h → D) → ℝ)
    (hf : ∀ u v, f u v ∈ Set.Icc (0:ℝ) 1) :
    avg w (fun i => avg (iid (p i) T) (fun u => avg (iid (p i) h) (f u)) -
      avg (iid (p i) T) (fun u => avg (iid (q i) h) (f u))) ≤ τ := by
  simpa only [avg,mul_sub,Finset.sum_sub_distrib] using H.indist f hf

end TransportGame.Pool
