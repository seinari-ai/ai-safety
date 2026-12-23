module

public import BSG.Transport
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-! A regularized market at a scalar defender threshold. At site load `u`
the posted price is its clipped coverage plus `u / A`. The latter term and
the additional slope `1 / A` on every attack give strict monotonicity even
at a flat payoff. Both perturbations disappear in the final linear correction. -/

@[expose] public section

namespace BSG
open Arxiv.«2610.08796»

variable {g : GameInput} {A : ℚ}

def diff (g : GameInput) (i : Fin g.numTypes) (j : Fin g.numTargets) : ℚ :=
  (g.attackerPayoff i j).1 - (g.attackerPayoff i j).2

def slope (g : GameInput) (A : ℚ) (i : Fin g.numTypes) (j : Fin g.numTargets) : ℚ :=
  diff g i j + A⁻¹

def ask (g : GameInput) (A : ℚ) (i : Fin g.numTypes) (j : Fin g.numTargets) (y : ℚ) : ℚ :=
  (-(g.attackerPayoff i j).1) + slope g A i j * y

structure Tame (g : GameInput) (A : ℚ) : Prop where
  valid : g.Valid
  big : 16 ≤ A
  count : (g.numTargets : ℚ) ≤ A
  gain_le : ∀ j, gain g j ≤ A
  slope_le : ∀ i j, slope g A i j ≤ A

namespace Tame
variable (H : Tame g A)
include H

theorem pos : 0 < A := lt_of_lt_of_le (by norm_num) H.big

theorem one : 1 ≤ A := le_trans (by norm_num) H.big

theorem inv_lt : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ (lt_of_lt_of_le (by norm_num) H.big)

theorem gain_nonneg (j : Fin g.numTargets) : 0 ≤ gain g j :=
  sub_nonneg.mpr (H.valid.2.2.2.1 j)

theorem diff_nonneg (i : Fin g.numTypes) (j : Fin g.numTargets) : 0 ≤ diff g i j :=
  sub_nonneg.mpr ((H.valid.2.2.2.2 i).2.2 j)

theorem slope_ge (i : Fin g.numTypes) (j : Fin g.numTargets) : A⁻¹ ≤ slope g A i j :=
  le_add_of_nonneg_left (H.diff_nonneg i j)

theorem slope_pos (i : Fin g.numTypes) (j : Fin g.numTargets) : 0 < slope g A i j :=
  (inv_pos.mpr H.pos).trans_le (H.slope_ge i j)

theorem ask_mono (i : Fin g.numTypes) (j : Fin g.numTargets) : Monotone (ask g A i j) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h (H.slope_pos i j).le) _

theorem ask_upper (i : Fin g.numTypes) (j : Fin g.numTargets) {x y d : ℚ}
    (hd : 0 ≤ d) (h : x ≤ y + d) : ask g A i j x ≤ ask g A i j y + A*d := by
  apply (H.ask_mono i j h).trans
  unfold ask
  rw [mul_add, ← add_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (H.slope_le i j) hd) _

theorem ask_lower (i : Fin g.numTypes) (j : Fin g.numTargets) {x y d : ℚ}
    (hd : 0 ≤ d) (h : y + d < x) : ask g A i j y + A⁻¹*d < ask g A i j x := by
  have h' := mul_lt_mul_of_pos_left h (H.slope_pos i j)
  have h'' := mul_le_mul_of_nonneg_right (H.slope_ge i j) hd
  unfold ask
  linarith only [h',h'']

end Tame

def clip (z : ℚ) := min 1 (max 0 z)
def coverage (A t d u : ℚ) := clip (A * (d*u-t))
def price (A t d u : ℚ) := coverage A t d u + A⁻¹ * u

def quota (A t d y : ℚ) :=
  max 0 (max ((y-1) / A⁻¹) (min (y / A⁻¹) ((y+A*t)/(A*d+A⁻¹))))

abbrev cov (g : GameInput) (A t : ℚ) (q : MatrixQ) (j : Fin g.numTargets) :=
  coverage A t (gain g j) (mass g q j)
abbrev quote (g : GameInput) (A t : ℚ) (q : MatrixQ) (j : Fin g.numTargets) :=
  price A t (gain g j) (mass g q j)

theorem clip_nonneg (z : ℚ) : 0 ≤ clip z := le_min zero_le_one (le_max_left _ _)
theorem clip_le (z : ℚ) : clip z ≤ 1 := min_le_left _ _

theorem clip_step {u v e : ℚ} (he : 0 ≤ e) (huv : u ≤ v + e) : clip u ≤ clip v + e := by
  unfold clip
  rw [← min_add_add_right, ← max_add_add_right]
  exact min_le_min (le_add_of_nonneg_right he) (max_le_max (le_add_of_nonneg_right he) huv)

theorem price_lt_quota {t d u y : ℚ} (hA : 0 < A) (hd : 0 ≤ d) (hu : 0 ≤ u) :
    price A t d u < y ↔ u < quota A t d y := by
  have hi := inv_pos.mpr hA
  have hs : 0 < A*d + A⁻¹ := by positivity
  unfold price coverage clip quota
  rw [← min_add_add_right, ← max_add_add_right, min_lt_iff, max_lt_iff, lt_max_iff,
    or_iff_right (not_lt.mpr hu), lt_max_iff, lt_min_iff, lt_div_iff₀ hi,
    lt_div_iff₀ hi, lt_div_iff₀ hs]
  constructor
  · rintro (h | ⟨h,h'⟩)
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, by linarith⟩
  · rintro (h | ⟨h,h'⟩)
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, by linarith⟩

theorem price_le_quota {t d u y : ℚ} (hA : 0 < A) (hd : 0 ≤ d) (hu : 0 < u) :
    price A t d u ≤ y ↔ u ≤ quota A t d y := by
  have hi := inv_pos.mpr hA
  have hs : 0 < A*d + A⁻¹ := by positivity
  unfold price coverage clip quota
  rw [← min_add_add_right, ← max_add_add_right, min_le_iff, max_le_iff, le_max_iff,
    or_iff_right (not_le.mpr hu), le_max_iff, le_min_iff, le_div_iff₀ hi,
    le_div_iff₀ hi, le_div_iff₀ hs]
  constructor
  · rintro (h | ⟨h,h'⟩)
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, by linarith⟩
  · rintro (h | ⟨h,h'⟩)
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, by linarith⟩

theorem price_step {t s d u v e : ℚ} (hA : 0 < A) (hd : 0 ≤ d) (hu : u ≤ v)
    (he : 0 ≤ e) (ht : A*(s-t) ≤ e) : price A t d u ≤ price A s d v + e := by
  have hc : coverage A t d u ≤ coverage A s d v + e := by
    apply clip_step he
    linarith only [ht, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hd) hA.le]
  unfold price
  linarith only [hc, mul_le_mul_of_nonneg_left hu (inv_pos.mpr hA).le]

namespace Tame
variable (H : Tame g A)
include H

theorem price_nonneg (t d : ℚ) {u : ℚ} (hu : 0 ≤ u) : 0 ≤ price A t d u :=
  add_nonneg (clip_nonneg _) (mul_nonneg (inv_pos.mpr H.pos).le hu)

theorem price_upper (t d : ℚ) {u : ℚ} (hu : u ≤ 1) : price A t d u ≤ 1 + A⁻¹ :=
  add_le_add (clip_le _) (mul_le_of_le_one_right (inv_pos.mpr H.pos).le hu)

theorem quote_nonneg {q : MatrixQ} (a : Assignment g q) (t : ℚ) (j : Fin g.numTargets) :
    0 ≤ quote g A t q j := H.price_nonneg _ _ (a.mass_nonneg j)

theorem quote_upper {q : MatrixQ} (a : Assignment g q) (t : ℚ) (j : Fin g.numTargets) :
    quote g A t q j ≤ 1 + A⁻¹ := H.price_upper _ _ (a.mass_le H.valid j)

theorem price_full (t d : ℚ) (hd : 0 ≤ d) : 1 < quota A t d 2 := by
  rw [← price_lt_quota H.pos hd zero_le_one]
  linarith only [H.price_upper t d (le_refl 1), H.inv_lt]

end Tame

/-- A menu quotes all posted levels at every site. -/
def Posted (g : GameInput) (A t : ℚ) (q : MatrixQ) (menu : List ℚ) : Prop :=
  ∀ (i : Fin g.numTypes) (j k : Fin g.numTargets), 0 < entry q i j →
    ∀ y ∈ menu, quote g A t q k < y → ask g A i j (quote g A t q j) ≤ ask g A i k y

def Responds (g : GameInput) (A t : ℚ) (q : MatrixQ) (e : ℚ) : Prop :=
  ∀ (i : Fin g.numTypes) (j k : Fin g.numTargets), 0 < entry q i j →
    ask g A i j (quote g A t q j) ≤ ask g A i k (quote g A t q k) + e

end BSG
