import Approx.Self

/-! # Harmonic gain of a long middle block -/

noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace ConvexReports.Approx.Arrange

variable {k l n : ℕ}

theorem H_le (h : k ≤ l) : H k ≤ H l := by
  rcases k.eq_zero_or_pos with rfl|hk
  · simpa [H] using log_natCast_nonneg l
  exact add_le_add le_rfl (log_le_log (by positivity) (Nat.cast_le.mpr h))

theorem last_pay (k l : ℕ) (hk : 0 < k) : (𝔼 i : Fin k, w (k+l+i.val)) ≤ w (k+l) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  exact expect_le univ_nonempty fun i _ => by unfold w; exact one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr (Nat.le_add_right _ _)) le_rfl)

theorem mid_log (hk : 0 < k) (hl : 0 < l) : H l ≤ H k + 2 + l * middle k l := by
  have he : (∑ j : Fin l, w (k+j.val)) = (harmonic (k+l):ℝ) - harmonic k := by
    rw [← avg_weight,← avg_weight,Fin.sum_univ_eq_sum_range w,
      Fin.sum_univ_eq_sum_range w,Fin.sum_univ_eq_sum_range (fun j => w (k+j)),sum_range_add]
    ring
  have hf : l * (𝔼 j : Fin l, w (k+j.val)) = (harmonic (k+l):ℝ) - harmonic k := by
    rw [expect_eq_sum_div_card,he,card_univ,Fintype.card_fin,mul_div_cancel₀ _ (by positivity)]
  have hs := (log_le_log (by positivity : (0:ℝ)<l) (show (l:ℝ) ≤ ↑(k+l+1) by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])).trans (log_add_one_le_harmonic _)
  have hb : (l:ℝ) * w (k+l) ≤ 1 := by
    unfold w; push_cast; field_simp; linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold H middle
  linarith only [hf,hs,hb,harmonic_le_one_add_log k,
    mul_le_mul_of_nonneg_left (last_pay k l hk) (Nat.cast_nonneg (α := ℝ) l)]

theorem mid_point (h : k ≤ l) (i : Fin l) : (l:ℝ) - i.val ≤
    6 * (l:ℝ)^2 * (w (k+i.val) - w (k+l)) := by
  have h₁ : (k:ℝ) ≤ l := by exact_mod_cast h
  have h₂ : (i.val:ℝ) + 1 ≤ l := by exact_mod_cast i.isLt
  have h₃ := Nat.cast_nonneg (α := ℝ) i.val
  have hb : ((k:ℝ)+i.val+1) * (k+l+1:ℝ) ≤ 6 * (l:ℝ)^2 :=
    (mul_le_mul (show (k:ℝ)+i.val+1 ≤ 2*l by linarith)
      (show (k:ℝ)+l+1 ≤ 3*l by linarith) (by positivity) (by positivity)).trans_eq (by ring)
  unfold w; push_cast; field_simp
  linarith only [mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ l-i.val by linarith)]

theorem mid_unit (hk : 0 < k) (h : k ≤ l) : 1 ≤ 12 * (l:ℝ) * middle k l := by
  have hl := hk.trans_le h
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  have hp (i : Fin l) : (l:ℝ) ≤ 6 * (l:ℝ)^2 * (w (k+i.val) - w (k+l)) +
      6 * (l:ℝ)^2 * (w (k+i.rev.val) - w (k+l)) := by
    have he : (i.val:ℝ) + i.rev.val + 1 = l := by
      exact_mod_cast (show i.val + i.rev.val + 1 = l by rw [Fin.val_rev]; omega)
    linarith only [he,mid_point h i,mid_point h i.rev]
  have he : (𝔼 i : Fin l, w (k+i.rev.val)) = 𝔼 i : Fin l, w (k+i.val) :=
    Fintype.expect_equiv Fin.revPerm _ _ fun _ => rfl
  have hm := le_expect univ_nonempty fun i _ => hp i
  simp only [expect_add_distrib,← mul_expect,expect_sub_distrib,he,Fintype.expect_const] at hm
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < l by positivity)
  unfold middle
  linarith only [hm,mul_le_mul_of_nonneg_left (last_pay k l hk) (sq_nonneg (l:ℝ))]

theorem harmonic_gain (hk : 0 < k) (h : k ≤ l) : H l ≤ 37 * H k * (l * middle k l) := by
  have ht := mid_unit hk h
  have hu := unit k
  have hp : 0 ≤ l * middle k l := by linarith
  linarith only [hu,mid_log hk (hk.trans_le h),mul_le_mul_of_nonneg_right hu hp,
    mul_le_mul_of_nonneg_left ht (pos k).le]

end ConvexReports.Approx.Arrange
