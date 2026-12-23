import Pure.ControlledSharp

/-! An edge-wise interval also bounds every next-bit conditional, even
following arbitrary interventions and extremely rare observations. -/
namespace Controlled.Sharp.Close
open Finset Machine
noncomputable section
variable {n : ℕ} {P : Machine Bool Bool (Fin n)} {R : ℚ} (h : Close P R)
include h

private theorem row_bounds (x : Bool × Bool) (i : Fin n) :
    1/2 - 1/(R : ℝ) ≤ ∑ j, P.edge x.1 x.2 i j ∧
    ∑ j, P.edge x.1 x.2 i j ≤ 1/2 + 1/(R : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt i.isLt)
  have all (j) := abs_le.mp (h x.1 x.2 i j)
  rw [one_div (R : ℝ)]
  constructor
  · apply le_of_mul_le_mul_left _ hn
    rw [mul_sum]
    calc
      _ = ∑ _j : Fin n, (1/2 - (R : ℝ)⁻¹) := by simp [mul_sub]
      _ ≤ _ := sum_le_sum fun j _ => by linarith [(all j).1]
  · apply le_of_mul_le_mul_left _ hn
    rw [mul_sum]
    calc
      _ ≤ ∑ _j : Fin n, (1/2 + (R : ℝ)⁻¹) := sum_le_sum fun j _ => by linarith [(all j).2]
      _ = _ := by simp [mul_add]

omit h in
private theorem propagate (l u : ℝ) (v w : Fin n → ℝ)
    (hb : ∀ i, l * v i ≤ w i ∧ w i ≤ u * v i) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    l * (d ⬝ᵥ v) ≤ d ⬝ᵥ w ∧ d ⬝ᵥ w ≤ u * (d ⬝ᵥ v) := by
  simp only [dotProduct,mul_sum]
  constructor
  · apply sum_le_sum; intro i _; rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hb i).1 (hd i)
  · apply sum_le_sum; intro i _; rw [mul_left_comm u]; exact mul_le_mul_of_nonneg_left (hb i).2 (hd i)

theorem extend (w : Word) (x : Bool × Bool) :
    (1/2 - 1/(R : ℝ)) * P.law w ≤ P.law (w++[x]) ∧
    P.law (w++[x]) ≤ (1/2 + 1/(R : ℝ)) * P.law w := by
  let l := 1/2 - 1/(R : ℝ)
  let u := 1/2 + 1/(R : ℝ)
  have b (i) : l * column P.act 1 w i ≤ column P.act 1 (w++[x]) i ∧
      column P.act 1 (w++[x]) i ≤ u * column P.act 1 w i := by
    induction w generalizing i with
    | nil =>
      change l * (1 : ℝ) ≤ P.edge x.1 x.2 i ⬝ᵥ 1 ∧ P.edge x.1 x.2 i ⬝ᵥ 1 ≤ u * 1
      rw [dotProduct_one,mul_one,mul_one]; exact h.row_bounds x i
    | cons y w ih => exact propagate l u _ _ ih (P.edge y.1 y.2 i) (P.edge_nn _ _ _)
  exact propagate l u _ _ b P.initial P.initial_nn

theorem positive (hR : 10 ≤ R) (w : Word) : 0 < P.law w := by
  have e : 10 ≤ (R : ℝ) := by exact_mod_cast hR
  have l : 0 < 1/2 - 1/(R : ℝ) := by
    rw [sub_pos,div_lt_iff₀ (show 0 < (R : ℝ) by linarith)]; linarith
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih => exact (mul_pos l ih).trans_le (h.extend w x).1

theorem conditional (hR : 10 ≤ R) (u : Word) (a : Bool) :
    0 < P.law u ∧ |P.law (u++[(a,true)]) / P.law u - 1/2| ≤ 1 / (R : ℝ) := by
  have p := h.positive hR u
  have b := h.extend u (a,true)
  refine ⟨p,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [(le_div_iff₀ p).mpr b.1]
  · linarith [(div_le_iff₀ p).mpr b.2]

#print axioms conditional
end
end Controlled.Sharp.Close
