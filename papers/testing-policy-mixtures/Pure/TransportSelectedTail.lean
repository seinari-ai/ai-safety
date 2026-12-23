import Pure.TransportBlockTail

/-! Finite extrema of affine-clock fields. The selected clock may use the
same blocks that determine the field, and the candidate set is arbitrary. -/
namespace TransportGame.Pool.Threshold
open Finset Real Function
open scoped Classical
noncomputable section
variable {D G U : Type} [Fintype D] [DecidableEq D] [Fintype G] [Fintype U]

def centered (P : D → U → ℝ) (V : D → G → ℝ) (F : D → U → ℝ → ℝ)
    (x : D → U) (m : G → ℝ) :=
  ∑ i, (F i (x i) (atTime V m i) - avg (P i) (fun y => F i y (atTime V m i)))

def diameter (P : D → U → ℝ) (b : D → U → U → ℝ) :=
  ∑ i, avg (P i) (fun x => avg (P i) (fun y => b i x y ^ 2))

theorem selected {P : D → U → ℝ} (v : ∀ i, P i ∈ stdSimplex ℝ U) (V : D → G → ℝ)
    (F : D → U → ℝ → ℝ) (b r : D → U → U → ℝ) (prof : ∀ i, Profile (F i) (b i))
    (bd : ∀ i x y z, |F i x z - F i y z| ≤ r i x y) (t : ℝ) (tp : 0 ≤ t) (C : D → ℝ)
    (mom : ∀ i, avg (P i) (fun a => avg (P i) (fun d => cosh (t*r i a d))) ≤ exp (C i))
    (m : (D → U) → G → ℝ) :
    avg (joint P) (fun x => exp (t * (centered P V F x (m x) - 410*√(Fintype.card G+2:ℝ)*√(diameter P b)))) ≤
      exp (∑ i, C i) := by
  cases isEmpty_or_nonempty (D → U) with
  | inl e => simp [avg]; exact (exp_pos _).le
  | inr e =>
    choose u _ best using fun x => univ.exists_max_image (fun y => centered P V F x (m y)) univ_nonempty
    let f := fun x => centered P V F x (m (u x))
    have dom (x y) : centered P V F x (m y) ≤ f x := best x y (mem_univ _)
    have e (i : D) (x : D → U) (a d : U) (y : D → U) :
        |centered P V F (update x i a) (m y)-centered P V F (update x i d) (m y)| ≤ r i a d := by
      unfold centered; rw [← sum_sub_distrib,sum_eq_single i]
      · simp only [update_self,sub_sub_sub_cancel_right]; exact bd _ _ _ _
      · intro j _ ne; simp [update_of_ne ne]
      · simp
    have updateBound (i : D) (x : D → U) (a d : U) : |f (update x i a)-f (update x i d)| ≤ r i a d := by
      let A := update x i a
      let B := update x i d
      have s : |f A - centered P V F B (m (u A))| ≤ r i a d := e i x a d (u A)
      have l : |centered P V F A (m (u B)) - f B| ≤ r i a d := e i x a d (u B)
      change |f A - f B| ≤ _
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp l).1,dom A (u B)],by linarith only [(abs_le.mp s).2,dom B (u A)]⟩
    refine le_trans ?_ (block_mgf v f t r C updateBound mom)
    have a : avg (joint P) f ≤ 410*√(Fintype.card G+2:ℝ)*√(diameter P b) := ghost v V F b prof (fun x => m (u x))
    apply avg_le (joint_mem v); intro x; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub (dom x x) a) tp)

#print axioms selected
end
end TransportGame.Pool.Threshold
