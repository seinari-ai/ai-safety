import Pure.TransportClippedLaw

/-! One-hot optional-label experiments on independent coordinates. -/
namespace TransportGame.Pool.Tape
open Finset Real
open scoped Classical
noncomputable section

def flag (w : Bool → ℝ) : Option Bool → ℝ
  | none => 1/(1+(w true+w false))
  | some b => w b/(1+(w true+w false))

theorem flag_mem {w : Bool → ℝ} (hw : ∀ b, 0 ≤ w b) : flag w ∈ stdSimplex ℝ (Option Bool) := by
  have z : 0 < 1 + (w true+w false) := by linarith [hw true,hw false]
  constructor
  · rintro (_|b); exact div_nonneg zero_le_one z.le; exact div_nonneg (hw b) z.le
  rw [Fintype.sum_option,Fintype.sum_bool]; simp only [flag]; field_simp

abbrev _root_.TransportGame.Pool.Tape (n r : ℕ) (I : Type) := I → (Fin n → Option Bool) × (Fin r → Option Bool)

variable {I : Type} [Fintype I]

def total (w : I → Bool → ℝ) := ∑ i, (w i true+w i false)

def norm (w : I → Bool → ℝ) (x : I × Bool) := w x.1 x.2 / total w

theorem norm_mem {w : I → Bool → ℝ} (hw : ∀ i b, 0 ≤ w i b) (ht : 0 < total w) :
    norm w ∈ stdSimplex ℝ (I × Bool) := by
  refine ⟨fun x => div_nonneg (hw _ _) ht.le,?_⟩
  simp only [norm,Fintype.sum_prod_type,Fintype.sum_bool,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ ht.ne'

variable [DecidableEq I]

def tape (w v : I → Bool → ℝ) (n r : ℕ) := joint (fun i => pair (iid (flag (w i)) n) (iid (flag (v i)) r))

theorem tape_mem {w v : I → Bool → ℝ} (hw : ∀ i b, 0 ≤ w i b) (hv : ∀ i b, 0 ≤ v i b) (n r : ℕ) :
    tape w v n r ∈ stdSimplex ℝ (Tape n r I) :=
  joint_mem fun i => pair_mem (joint_mem fun _ => flag_mem (hw i)) (joint_mem fun _ => flag_mem (hv i))

end
end TransportGame.Pool.Tape
