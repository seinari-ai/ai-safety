module

public import BSG.Market

/-! Comparison of two clearing profiles. A buyer moving mass into an
expensive site forces every site it used in the reference profile to have
become expensive at the next finer scale. The cut lemma bounds the number
of times this implication can be iterated. -/

@[expose] public section

namespace BSG
open Arxiv.«2610.08796»

variable {g : GameInput} {A t s e d : ℚ} {q r : MatrixQ}

/-- A restricted assignment compared with a reference at a nearby threshold.
A deviation to site k is priced at the reference price plus a known allowance. -/
def Shift (g : GameInput) (A t s : ℚ) (q r : MatrixQ) (d : ℚ) : Prop :=
  ∀ (i : Fin g.numTypes) (j k : Fin g.numTargets), 0 < entry q i j →
    quote g A t q k ≤ quote g A s r k + d →
    ask g A i j (quote g A t q j) ≤ ask g A i k (quote g A s r k) + 2*A*d

def scale (A d : ℚ) (h : ℕ) := (A^4)^h * d

theorem scale_zero (A d : ℚ) : scale A d 0 = d := by simp [scale]

theorem scale_succ (A d : ℚ) (h : ℕ) : scale A d (h+1) = A^4 * scale A d h := by
  unfold scale
  rw [pow_succ', mul_assoc]

theorem scale_mono (hA : 1 ≤ A) (hd : 0 ≤ d) : Monotone (scale A d) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ hA) h) hd

theorem scale_ge (hA : 1 ≤ A) (hd : 0 ≤ d) (h : ℕ) : d ≤ scale A d h := by
  simpa only [scale_zero] using scale_mono hA hd (Nat.zero_le h)

theorem Responds.mono (h : Responds g A t q e) (hed : e ≤ d) : Responds g A t q d :=
  fun i j k hp => (h i j k hp).trans (by gcongr)

theorem Responds.shift (h : Responds g A t q e) (H : Tame g A) (hd : 0 ≤ d)
    (he : e ≤ A*d) (r : MatrixQ) (s : ℚ) : Shift g A t s q r d := by
  intro i j k hp hq
  linarith only [h i j k hp, H.ask_upper i k hd hq, he]

private theorem step_width (hA : 16 ≤ A) (he : 0 ≤ e) : 3*A*e ≤ A⁻¹ * (A^4 * e) := by
  have h0 : 0 < A := by linarith
  have h : 3 ≤ A^2 := by nlinarith
  calc
    _ ≤ A^2*A*e := by gcongr
    _ = _ := by field_simp

/-- A one-sided prediction at every target; neither assignment needs to be unique. -/
theorem Assignment.compare (a : Assignment g q) (b : Assignment g r) (H : Tame g A)
    (hd : 0 ≤ d) (ht : A*(s-t) ≤ d)
    (hb : Responds g A s r (A*d))
    (ha : ∀ h, h < g.numTargets → Shift g A t s q r (scale A d h))
    (j : Fin g.numTargets) : quote g A t q j ≤ quote g A s r j + scale A d g.numTargets := by
  let S (h : ℕ) := Finset.univ.filter fun k : Fin g.numTargets =>
    quote g A s r k + scale A d h < quote g A t q k
  have mem (k : Fin g.numTargets) (h : ℕ) : k ∈ S h ↔
      quote g A s r k + scale A d h < quote g A t q k := by simp [S]
  have nested (h : ℕ) : S (h+1) ⊆ S h := by
    intro k hk
    refine (mem k h).mpr (lt_of_le_of_lt ?_ ((mem _ _).mp hk))
    exact add_le_add_right (scale_mono H.one hd (Nat.le_succ h)) _
  have over (h : ℕ) : ∀ k ∈ S h, mass g r k < mass g q k := by
    intro k hk
    apply lt_of_not_ge
    intro hle
    have hc := price_step H.pos (H.gain_nonneg k) hle hd ht
    exact ((mem k h).mp hk).not_ge (hc.trans (add_le_add_right (scale_ge H.one hd h) _))
  have htfr (h : ℕ) (hh : h < g.numTargets) (i : Fin g.numTypes) (j k : Fin g.numTargets)
      (hj : j ∈ S (h+1)) (hq : 0 < entry q i j) (hr : 0 < entry r i k) : k ∈ S h := by
    apply (mem k h).mpr
    apply lt_of_not_ge
    intro hk
    have hup := ha h hh i j k hq hk
    have hre := hb i k j hr
    have hlo := H.ask_lower i j (hd.trans (scale_ge H.one hd (h+1))) ((mem j (h+1)).mp hj)
    rw [scale_succ] at hlo
    have hwd := step_width H.big (hd.trans (scale_ge H.one hd h))
    have hh' := mul_le_mul_of_nonneg_left (scale_ge H.one hd h) H.pos.le
    linarith only [hup, hre, hlo, hwd, hh']
  have emp := a.cut b S nested over htfr
  exact le_of_not_gt fun hj => (Finset.notMem_empty j) (emp ▸ (mem j _).mpr hj : j ∈ (∅ : Finset _))

private theorem mass_close (H : Tame g A) (hd : 0 ≤ d) (j : Fin g.numTargets)
    (h : quote g A t q j ≤ quote g A t r j + d) :
    mass g q j ≤ mass g r j + A*d := by
  rcases le_total (mass g q j) (mass g r j) with hu | hu
  · exact hu.trans (le_add_of_nonneg_right (mul_nonneg H.pos.le hd))
  have hc : cov g A t r j ≤ cov g A t q j := by
    unfold cov coverage clip
    have h0 := H.pos
    have hg := H.gain_nonneg j
    gcongr
  have hi : A⁻¹ * mass g q j ≤ A⁻¹ * mass g r j + d := by
    change cov g A t q j + A⁻¹ * mass g q j ≤ cov g A t r j + A⁻¹ * mass g r j + d at h
    linarith only [hc,h]
  have h' := mul_le_mul_of_nonneg_left hi H.pos.le
  rwa [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ H.pos.ne', one_mul, one_mul] at h'

/-- Total load is fixed. Thus a bound on increases at all sites also bounds
all decreases. The extra load term in the price gives a uniform inverse bound. -/
theorem Assignment.reverse_bound (a : Assignment g q) (b : Assignment g r) (H : Tame g A)
    (hd : 0 ≤ d) (h : ∀ j, quote g A t q j ≤ quote g A t r j + d)
    (j : Fin g.numTargets) : quote g A t r j ≤ quote g A t q j + 2*A^4*d := by
  have hA := H.pos
  have h0 (k : Fin g.numTargets) : 0 ≤ mass g r k + A*d - mass g q k :=
    sub_nonneg.mpr (mass_close H hd k (h k))
  have hs := Finset.single_le_sum (f := fun k => mass g r k + A*d - mass g q k)
    (fun k _ => h0 k) (Finset.mem_univ j)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, a.mass_sum H.valid,
      b.mass_sum H.valid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hu : mass g r j ≤ mass g q j + A^2*d := by
    have h' := mul_le_mul_of_nonneg_right H.count (mul_nonneg hA.le hd)
    linarith only [hs,h',mul_nonneg hA.le hd]
  have hc : cov g A t r j ≤ cov g A t q j + A^4*d := by
    apply clip_step (by positivity)
    have hg := H.gain_nonneg j
    have h' := mul_le_mul_of_nonneg_left hu (mul_nonneg hA.le hg)
    have h'' := mul_le_mul_of_nonneg_right (H.gain_le j) (show 0 ≤ A^3*d by positivity)
    linarith only [h',h'']
  have hp : A⁻¹ * mass g r j ≤ A⁻¹ * mass g q j + A^4*d := by
    have h' := mul_le_mul_of_nonneg_left hu (inv_pos.mpr hA).le
    have h'' : A⁻¹ * A^2 ≤ A^4 := by
      calc
        _ = A := by field_simp
        _ ≤ A^4 := by simpa using (pow_le_pow_right₀ H.one (show 1 ≤ 4 by decide))
    linarith only [h',mul_le_mul_of_nonneg_right h'' hd]
  change cov g A t r j + A⁻¹ * mass g r j ≤ cov g A t q j + A⁻¹ * mass g q j + 2*A^4*d
  linarith only [hc,hp]

/-- A menu with the comparison property at the final scale already certifies
all deviations of the returned allocation. -/
theorem Assignment.responds (a : Assignment g q) (b : Assignment g r) (H : Tame g A)
    (hd : 0 ≤ d) (hb : Responds g A t r (A*d))
    (ha : ∀ h, h ≤ g.numTargets → Shift g A t t q r (scale A d h)) :
    Responds g A t q (4*A^5 * scale A d g.numTargets) := by
  have hc := a.compare b H hd (by simpa using hd : A*(t-t) ≤ d) hb (fun h hh => ha h hh.le)
  have hn := hd.trans (scale_ge H.one hd g.numTargets)
  have hr := a.reverse_bound b H hn hc
  intro i j k hq
  have hA := H.pos
  have h' := ha g.numTargets le_rfl i j k hq (hc k)
  have h'' := H.ask_upper i k (by positivity) (hr k)
  have hp : A ≤ A^5 := by simpa using pow_le_pow_right₀ H.one (show 1 ≤ 5 by decide)
  linarith only [h',h'',mul_le_mul_of_nonneg_right hp hn]

end BSG
