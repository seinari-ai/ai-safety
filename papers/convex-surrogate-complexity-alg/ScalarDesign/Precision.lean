import ScalarDesign.Segment

/-!
Height obstruction. The active pair of coordinates forces the next scale
by two inequalities; the other pair changes strictly. At every wall there
is a positive coordinate with unscaled slope Q. Hence the growth theorem
uses two actual slopes and does not charge for reading off the scales.
-/

noncomputable section
namespace ScalarDesign.Precision

theorem force {a c q h : ℝ} (hh : 0 < h)
    (low : a * (q+1) ≤ c * q) (high : a * (-h * (q+1)) ≤ c * (-h * q)) :
    c * q = a * (q+1) := by
  apply le_antisymm _ low
  apply le_of_mul_le_mul_left _ hh
  linarith

/-- On the other parity the positive coordinate goes from q to q+1.
The negative multiplier decreases from h+2 to h. -/
theorem strict {a c q h : ℝ} (ha : 0 < a) (hq : 1 ≤ q) (hh : 2*h ≤ q)
    (e : c*q = a*(q+1)) :
    a*q < c*(q+1) ∧ a*(-(h+2)*q) < c*(-h*(q+1)) := by
  have hp : 0 < q := by linarith
  have hn : 0 < c := pos_of_mul_pos_left (e ▸ (by positivity : 0 < a*(q+1))) hp.le
  refine ⟨by linarith, ?_⟩
  apply lt_of_mul_lt_mul_right _ hp.le
  have h1 : h * (2*q+1) < 2*q^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2*q+1 by linarith)]
  linarith [mul_lt_mul_of_pos_left h1 ha,congrArg (· * (-h*(q+1))) e]

theorem chain (s : ℕ → ℝ) {q : ℝ} (n : ℕ)
    (h : ∀ i < n, s (i+1) * q = s i * (q+1)) :
    s n * q^n = s 0 * (q+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := ih (fun i hi => h i (by omega))
    calc
      _ = s (n+1) * q * q^n := by rw [pow_succ']; ring
      _ = s n * (q+1) * q^n := by rw [h n (by omega)]
      _ = s n * q^n * (q+1) := by ring
      _ = _ := by rw [he,pow_succ,mul_assoc]

theorem obstruction {b H n A B C D : ℕ} (ha : 0 < A) (hd : 0 < D)
    (hA : A < 2^H) (hD : D < 2^H)
    (he : (2^b)^n * (C*B) = (2^b+1)^n * (A*D)) :
    b*n < H+H := by
  have cop : Nat.Coprime (2^b) (2^b+1) := Nat.coprime_self_add_right.mpr (by simp)
  have h1 := (cop.pow n n).dvd_of_dvd_mul_left (Dvd.intro (C*B) he)
  have h2 := (Nat.le_of_dvd (Nat.mul_pos ha hd) h1).trans_lt (Nat.mul_lt_mul_of_lt_of_lt hA hD)
  rw [← pow_mul,← pow_add] at h2
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2

/-- The first and last slopes are represented by A/B and C/D. -/
theorem bits {b H n A B C D : ℕ} (a h : ℕ → ℝ)
    (hh : ∀ i < n, 0 < h i)
    (low : ∀ i < n, a i * ((2:ℝ)^b+1) ≤ a (i+1) * 2^b)
    (high : ∀ i < n, a i * (-h i * ((2:ℝ)^b+1)) ≤ a (i+1) * (-h i * 2^b))
    (h0 : a 0 * 2^b * B = A) (hn : a n * 2^b * D = C)
    (ha : 0 < A) (hd : 0 < D) (hA : A < 2^H) (hD : D < 2^H) :
    b*n < H+H := by
  have he := chain a n (fun i hi => force (hh i hi) (low i hi) (high i hi))
  refine obstruction (B := B) (C := C) ha hd hA hD ?_
  have hw : ((2:ℝ)^b)^n * ((C:ℝ)*B) = (2^b+1)^n * ((A:ℝ)*D) := by
    rw [← hn,← h0]
    linarith [congrArg (· * ((2:ℝ)^b*D*B)) he]
  exact_mod_cast hw

end ScalarDesign.Precision
