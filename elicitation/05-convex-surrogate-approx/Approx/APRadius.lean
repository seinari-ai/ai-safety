import Approx.Hollow

/-! # The first MAP dimension drop is at order (1+log n)/n^(3/2) -/

noncomputable section
open Finset Module Real
open scoped Classical
namespace ConvexReports.Approx
open Chain Ball Rewards Arrange

namespace Tariff
variable {X : Type*} [DecidableEq X] [Fintype X] {v : Vector (Finset X)}
  {F : Dual ℝ (Mat X)} {D : ℝ}

theorem split (v : Vector (Finset X)) (c a : ℝ) : raw X v = off (val v) c +
    (∑ i, (contain per_hit v {i} - a) • unit i) + a • eye X + c • (whole X - eye X) := by
  ext i j
  simp only [read,off,Arrange.val,unit,whole,eye,outer,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Pi.sub_apply,Pi.single_apply,mul_ite,mul_zero,mul_one,
    sum_ite_eq,mem_univ,if_true]
  by_cases he : i = j
  · subst j; simp
  simp [he,Ne.symm he]

theorem Valid.upper [Nonempty X] (hf : Valid F)
    (hv : ∀ i j, |mapScore X i v - mapScore X j v| ≤ D) (c : ℝ) :
    F (raw X v) ≤ F (off (val v) c) + Fintype.card X * (2*D) := by
  obtain ⟨a,_,ha⟩ := univ.exists_min_image (fun i => contain per_hit v {i}) univ_nonempty
  rw [split v c (contain per_hit v {a})]
  simp only [map_add,map_sum,map_smul,map_sub,hf.all,hf.trace,sub_zero,smul_eq_mul,mul_zero,add_zero]
  apply add_le_add le_rfl
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum; intro i hi
  have hi' := hf.lock {i}
  rw [singleton,card_singleton,Nat.cast_one] at hi'
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (ha i hi)) hi').trans (abs_le.mp (singles hv i a)).2

theorem Valid.support (hn : 3 ≤ Fintype.card X) (hf : Valid F) (hD : 0 < D)
    (hv : ∀ i j, |mapScore X i v - mapScore X j v| ≤ D) :
    F (raw X v) ≤ 512 * Fintype.card X * rate (Fintype.card X) (2*D) + Fintype.card X * (2*D) := by
  have h : 0 < Fintype.card X := by omega
  let _ : Nonempty X := Fintype.card_pos_iff.mp h
  have hd (i j : X) : |val v i i - val v j j| ≤ 2*(2*D) := by
    simp only [Arrange.val,if_true,pair_eq_singleton,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (singles hv i j) (by norm_num)
  obtain ⟨c,hc⟩ := spectral (same v) (map_spread v hv) hd hn
  exact (hf.upper hv c).trans (add_le_add ((le_abs_self _).trans
    (hf.cost (same v) (rate_pos h (by positivity)) hc)) le_rfl)

theorem threshold {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (ht : 3000000000000 * n * √(n:ℝ) * ε < H n) :
    512 * n * rate n (2*(2*ε)) + n * (2*(2*ε)) < 1 := by
  have hl := log_le_sub_one_of_pos (show 0 < √(n:ℝ) by positivity)
  rw [log_sqrt (by positivity)] at hl
  have hh : H n ≤ 2*√(n:ℝ) := by unfold H; linarith
  rw [rate,← mul_div_assoc,← lt_sub_iff_add_lt,div_lt_iff₀ (Arrange.pos n)]
  linarith only [ht,mul_le_mul_of_nonneg_left hh (show 0 ≤ n * ε by positivity),
    show 0 ≤ n * ε * √(n:ℝ) by positivity]

end Tariff

theorem map_radius (X : Type*) [DecidableEq X] [Fintype X] (hn : 3 ≤ Fintype.card X)
    {ε : ℝ} (hε : 0 ≤ ε)
    (ht : 3000000000000 * Fintype.card X * √(Fintype.card X:ℝ) * ε < 1 + log (Fintype.card X)) :
    dim (mapScore X) hε = Fintype.card X + (Fintype.card X).choose 2 - 2 := by
  rcases hε.eq_or_lt with he|he
  · apply map_persists _ (by omega) hε; rw [← he,mul_zero]; norm_num
  have hJ : ∀ j ∈ ({1,2} : Finset ℕ), j ≤ Fintype.card X := by simp; omega
  have hr : rank (mapScore X) (ref X) = Fintype.card X + (Fintype.card X).choose 2 - 2 := by
    simpa only [Chain.count,sum_pair (by decide : 1 ≠ (2:ℕ)),card_pair (by decide : 1 ≠ (2:ℕ)),
      Nat.choose_one_right,mapScore,binary] using exact_size (X := X) reciprocal_dec per_hit_ne hJ
  rw [← hr]
  apply Inball.resistance Tariff.uniform hε
  intro v g hg ha hv
  obtain ⟨F,hf,hw⟩ := Tariff.charges g hg ha
  rw [← hw]
  exact (hf.support hn (by positivity) hv).trans_lt (Tariff.threshold (by omega) he ht)

end ConvexReports.Approx
