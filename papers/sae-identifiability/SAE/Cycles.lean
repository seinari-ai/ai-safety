import SAE.Network
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Arbitrarily long connected examples. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE.Graph

def strength : Option R → ℝ
  | none => 0
  | some i => 99/1000 + (i.val:ℝ)/40000

theorem strengthRange (r : R) : 99/1000 ≤ strength (some r) ∧ strength (some r) ≤ 101/1000 := by
  have h : (r.val:ℝ) < 64 := by exact_mod_cast r.isLt
  unfold strength; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) r.val]

theorem strengthSep (r s : Option R) (h : r ≠ s) : 1/100000 ≤ |strength r - strength s| := by
  cases r <;> cases s
  · contradiction
  · rename_i j; rw [strength,zero_sub,abs_neg]; linarith [(strengthRange j).1, le_abs_self (strength (some j))]
  · rename_i j; rw [strength,sub_zero]; linarith [(strengthRange j).1, le_abs_self (strength (some j))]
  · rename_i i j
    have ne : i.val ≠ j.val := fun e => h (congrArg some (Fin.ext e))
    unfold strength
    rcases lt_or_gt_of_ne ne with u|u
    · have v : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast u
      linarith [neg_le_abs ((99/1000 + (i.val:ℝ)/40000) - (99/1000 + (j.val:ℝ)/40000))]
    · have v : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast u
      linarith [le_abs_self ((99/1000 + (i.val:ℝ)/40000) - (99/1000 + (j.val:ℝ)/40000))]

def cycle (n : ℕ) : Law (Fin (n+128)) (EuclideanSpace ℝ (Fin (n+128))) where
  D i := EuclideanSpace.single i 1
  L i := EuclideanSpace.single i 1
  next := Equiv.addRight 1
  diff i := by
    change i + 1 ≠ i
    intro h
    have e : (1 : Fin (n+128)) = 0 := add_left_cancel (h.trans (add_zero i).symm)
    have k := congrArg Fin.val e; simp at k
  size := by simp
  diag i := by simp
  off i j h := by simp [EuclideanSpace.inner_single_left, h]
  atom i := by rw [EuclideanSpace.single,PiLp.norm_single,norm_one]; norm_num
  dual i := by rw [EuclideanSpace.single,PiLp.norm_single,norm_one]; norm_num
  b _ := strength
  zero _ := rfl
  range _ := strengthRange
  sep _ := strengthSep

end SAE.Graph
