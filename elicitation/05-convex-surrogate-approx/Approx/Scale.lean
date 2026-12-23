import Approx.BridgeSize

/-! # A separable majorant for the rectangle cost

The small side pays a fourth root, the large side three quarters. Taking
square sums costs a further fourth root of the alphabet size, on the
large side alone.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace ConvexReports.Approx.Arrange

variable {k l n : ℕ}

def q (k : ℕ) := √(√(k:ℝ))

theorem q_nonneg (k) : 0 ≤ q k := sqrt_nonneg _

theorem q_pos (h : 0 < k) : 0 < q k := by unfold q; positivity

theorem q_mono (h : k ≤ l) : q k ≤ q l := sqrt_le_sqrt (sqrt_le_sqrt (Nat.cast_le.mpr h))

@[simp] theorem q_zero : q 0 = 0 := by simp [q]
@[simp] theorem q_one : q 1 = 1 := by simp [q]

theorem q_unit (h : 0 < k) : 1 ≤ q k := q_one.symm.trans_le (q_mono h)

theorem q_two (k : ℕ) : (q k)^2 = √(k:ℝ) := sq_sqrt (sqrt_nonneg _)

theorem q_four (k : ℕ) : (q k)^4 = k := by
  rw [show 4 = 2*2 by rfl,pow_mul,q_two,sq_sqrt (by positivity)]

theorem q_small (h : 0 < k) : (H k)^2 ≤ 64 * q k := by
  have hp := q_pos h
  have hl := log_le_sub_one_of_pos (sqrt_pos_of_pos hp)
  unfold q at hl
  rw [log_sqrt (by positivity),log_sqrt (by positivity),log_sqrt (by positivity)] at hl
  have he : H k ≤ 8 * √(q k) := by unfold H q; linarith
  exact (pow_le_pow_left₀ (pos k).le he 2).trans_eq (by rw [mul_pow,sq_sqrt hp.le]; norm_num)

theorem q_large (hl : 0 < l) (h : l ≤ n) : q l * H n ≤ 4 * q n * H l := by
  have hh := log_le_sub_one_of_pos (div_pos (q_pos (hl.trans_le h)) (q_pos hl))
  rw [log_div (q_pos (hl.trans_le h)).ne' (q_pos hl).ne'] at hh
  unfold q at hh
  simp only [log_sqrt (by positivity : (0:ℝ) ≤ √(n:ℝ)),log_sqrt (by positivity : (0:ℝ) ≤ n),
    log_sqrt (by positivity : (0:ℝ) ≤ √(l:ℝ)),log_sqrt (by positivity : (0:ℝ) ≤ l)] at hh
  have hu : (H n - H l)/4 + 1 ≤ q n / q l := by unfold H q; linarith
  have he := (le_div_iff₀ (q_pos hl)).mp hu
  linarith only [he,mul_le_mul_of_nonneg_right (q_mono h) (sub_nonneg.mpr (unit l)),
    mul_le_mul_of_nonneg_left (unit l) (q_nonneg n),q_nonneg l]

def factor (n : ℕ) (D : ℝ) := 50000 * D * q n / H n

theorem factor_nonneg {D : ℝ} (h : 0 ≤ D) (n : ℕ) : 0 ≤ factor n D :=
  div_nonneg (mul_nonneg (by positivity) (q_nonneg n)) (pos n).le

variable {D T : ℝ}

theorem scale (hD : 0 ≤ D) (hk : 0 < k) (hl : k ≤ l) (hn : l ≤ n)
    (h : |T| * middle k l ≤ 5 * D * H k) : |T| ≤ factor n D * q k * q l ^ 3 := by
  have hh := harmonic_gain hk hl
  have he : |T| * H l ≤ 185 * D * (H k)^2 * (l:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg T),
      mul_le_mul_of_nonneg_left h (mul_nonneg (pos k).le (Nat.cast_nonneg (α := ℝ) l))]
  have hf : |T| * H l ≤ 11840 * D * q k * (l:ℝ) := by
    linarith only [he,mul_le_mul_of_nonneg_left (q_small hk) (show 0 ≤ D * l by positivity)]
  have hp := q_large (hk.trans_le hl) hn
  have hq := q_pos (hk.trans_le hl)
  have hu := q_pos hk
  have hm : |T| * H n ≤ 50000 * D * q n * q k * (q l)^3 := by
    apply le_of_mul_le_mul_left _ (pos l)
    rw [← q_four l] at hf
    linarith only [mul_le_mul_of_nonneg_right hf (pos n).le,
      mul_le_mul_of_nonneg_left hp (show 0 ≤ D * q k * q l ^ 3 by positivity),
      show 0 ≤ D * q k * q l ^ 3 * q n * H l from mul_nonneg (mul_nonneg (by positivity)
        (q_nonneg n)) (pos l).le]
  rw [factor,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (pos n)]
  exact hm

end ConvexReports.Approx.Arrange
