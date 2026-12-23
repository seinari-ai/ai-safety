import Pure.TransportIX

/-! A potential telescopes against a single exponential charge for either
ordinary bandit feedback or a row with a returned symbol and flag. -/
namespace TransportGame
open Real Finset
noncomputable section
variable {Ω : Type} {r g : List Ω → Ω → ℝ} {η γ C B R : ℝ}

theorem telescope {V : List Ω → ℝ} (hη : 0 < η) (start : V [] ≤ C) (pos : ∀ h, 0 ≤ V h)
    (one : ∀ h o, η * (r h o - g h o) ≤ V h - V (o::h)) (h : List Ω) :
    total r h ≤ C/η + total g h := by
  have l (s) : η * (total r s - total g s) ≤ C - V s := by
    induction s with
    | nil => simp [total,start]
    | cons o s ih => rw [total,total]; linarith only [one s o,ih]
  rw [← sub_le_iff_le_add,le_div_iff₀ hη,mul_comm]
  exact (l h).trans (sub_le_self _ (pos h))

theorem potential_tail [Fintype Ω] {w : List Ω → Ω → ℝ} (T : ℕ) (hw : ∀ h o, 0 ≤ w h o)
    (hg : 0 < γ) (path : ∀ h, total r h ≤ C + total g h)
    (mgf : ∀ h, ∑ o, w h o * exp (γ/3*g h o) ≤ exp (γ/3*B)) :
    tree w (fun h => if R ≤ total r h then 1 else 0) T [] ≤ exp (γ/3*(C+T*B-R)) := by
  have last (h) : (if R ≤ total r h then 1 else 0) ≤ exp (γ/3*(total g h - (R-C))) := by
    split
    · rename_i a; apply Real.one_le_exp_iff.mpr
      exact mul_nonneg (by positivity) (by linarith only [a,path h])
    · exact (exp_pos _).le
  refine (tree_exp hw mgf last T []).trans_eq ?_
  rw [total]; congr 1; ring

end
end TransportGame
