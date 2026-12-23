import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Precision and finite seed budgets. The two lower counts pay for the two
logarithms. For the upper count, increase the alphabet until one more symbol
would exceed the precision budget, then round the number of trials upward. -/

namespace WhiteBox.Robust
noncomputable section
open Real

def rate (N L h : ℕ) (δ : ℝ) : ℝ :=
  1 + (log N / h + log (min (N : ℝ) ((L : ℝ) / h))) / log (1 / δ)

private lemma half_log_two : (1 : ℝ) / 2 ≤ log 2 := by
  have a := log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at a
  linarith

private lemma precision {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1 / 2) :
    log 2 ≤ log (1 / δ) :=
  log_le_log (by norm_num) ((le_div_iff₀ hd).2 (by linarith))

private lemma pair_bound {N L h Q : ℕ} (hN : 0 < N) (hL : 0 < L) (hh : 0 < h)
    (hpairs : L * N ≤ Q * (L + (h - 1) * (N - 1))) :
    min (N : ℝ) ((L : ℝ) / h) ≤ 2 * Q := by
  have a : L * N ≤ Q * (L + h * N) := hpairs.trans (by gcongr <;> omega)
  have b : (L : ℝ) * N ≤ Q * (L + (h : ℝ) * N) := by exact_mod_cast a
  let x := min (N : ℝ) ((L : ℝ) / h)
  have c : x * h ≤ L := (le_div_iff₀ (by positivity : (0 : ℝ) < h)).1 (min_le_right _ _)
  have e : x * L ≤ (N : ℝ) * L := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  apply (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < (L : ℝ) * N)).1
  calc
    x * (L * (N : ℝ)) ≤ x * (Q * (L + (h : ℝ) * N)) :=
      mul_le_mul_of_nonneg_left b (by unfold x; positivity)
    _ = Q * (x * L + (x * h) * N) := by ring
    _ ≤ (Q : ℝ) * (N * (L : ℝ) + (L : ℝ) * N) := by gcongr
    _ = 2 * Q * (L * (N : ℝ)) := by ring

private lemma log_boxes {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1 / 2) (p : ℕ) :
    log ((⌈2 / δ⌉₊ : ℝ) ^ p) ≤ p * (3 * log (1 / δ)) := by
  have c : (0 : ℝ) < ⌈2 / δ⌉₊ := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
  have b : (⌈2 / δ⌉₊ : ℝ) ≤ 2 ^ 2 * (1 / δ) := by
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / δ)).le.trans
    field_simp
    linarith
  rw [log_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a := log_le_log c b
  rw [log_mul (by norm_num) (by positivity), log_pow] at a
  norm_num only [Nat.cast_ofNat] at a
  linarith [precision hd hd']

theorem rate_lower {N L h p Q : ℕ} {δ : ℝ}
    (hN : 2 ≤ N) (hh : 0 < h) (hhL : h ≤ L) (hd : 0 < δ) (hd' : δ < 1 / 2)
    (hp : 0 < p) (hQ : Q = ⌈2 / δ⌉₊ ^ p) (hc : N ≤ Q ^ h)
    (hpairs : L * N ≤ Q * (L + (h - 1) * (N - 1))) : rate N L h δ ≤ 8 * p := by
  have hn : 0 < N := by omega
  have hl : 0 < L := by omega
  have hq : 0 < Q := by rw [hQ]; positivity
  have d := precision hd hd'
  have dp : 0 < log (1 / δ) := by linarith [half_log_two]
  have a : log N / h ≤ log Q := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < h)).2
    have c := log_le_log (by positivity : (0 : ℝ) < N)
      (show (N : ℝ) ≤ (Q : ℝ) ^ h by exact_mod_cast hc)
    rwa [log_pow, mul_comm] at c
  have b := log_le_log (by positivity) (pair_bound hn hl hh hpairs)
  rw [log_mul (by norm_num) (by positivity)] at b
  have q : log Q ≤ p * (3 * log (1 / δ)) := by
    rw [hQ, Nat.cast_pow]
    exact log_boxes hd hd' p
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold rate
  rw [← le_sub_iff_add_le', div_le_iff₀ dp]
  linarith [mul_le_mul_of_nonneg_right p1 dp.le]

/-! A natural alphabet with a guaranteed log advantage over the collision cost. -/

private def scale (s : ℕ) : ℝ := 1 + s * (1 + 8 * (s : ℝ) * s)

def rateConstant (s : ℕ) : ℝ := scale s * (s + 2 : ℝ) + 1

theorem rateConstant_pos (s : ℕ) : 0 < rateConstant s := by
  unfold rateConstant scale
  positivity

private lemma alphabet {s : ℕ} {δ : ℝ} (hs : 2 ≤ s) (hd : 0 < δ) :
    ∃ q : ℕ, 2 * s * s ≤ q ∧ (q ≤ 2*s*s ∨ 2*δ*(2*q:ℝ)^s < 1) ∧
      1 / δ ≤ 2 * (2 * ((q : ℝ) + 1)) ^ s := by
  classical
  have ex : ∃ n : ℕ, 2 * s * s ≤ n ∧ 1 / δ ≤ 2 * (2 * ((n : ℝ) + 1)) ^ s := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    refine ⟨n + 2*s*s, by omega, ?_⟩
    have a : (n : ℝ) ≤ ((n + 2*s*s : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    have b := le_self_pow₀ (show (1 : ℝ) ≤ 2 * (((n + 2*s*s : ℕ) : ℝ) + 1) by linarith)
      (show s ≠ 0 by omega)
    linarith
  let q := Nat.find ex
  obtain ⟨a, b⟩ := Nat.find_spec ex
  refine ⟨q, a, ?_, b⟩
  by_cases z : q ≤ 2*s*s
  · exact Or.inl z
  right
  have small : 2 * (2 * (((q - 1 : ℕ) : ℝ) + 1)) ^ s < 1 / δ := by
    exact lt_of_not_ge (fun c => Nat.find_min ex (m := q - 1) (show q - 1 < q by omega)
      ⟨by omega, c⟩)
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, sub_add_cancel, lt_div_iff₀ hd] at small
  linarith

private lemma advantage {s q : ℕ} {δ : ℝ} (hs : 2 ≤ s) (hd : 0 < δ)
    (a : 2 * s * s ≤ q) (b : 1 / δ ≤ 2 * (2 * ((q : ℝ) + 1)) ^ s) :
    0 < log q - log ((s : ℝ) * s) ∧
    log (1 / δ) ≤ scale s * (log q - log ((s : ℝ) * s)) := by
  have sp : 0 < s := by omega
  have qp : 0 < q := lt_of_lt_of_le (by positivity) a
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast qp
  have l := log_le_log (by positivity : (0 : ℝ) < 2 * ((s : ℝ) * s))
    (show 2 * ((s : ℝ) * s) ≤ q by rw [← mul_assoc]; exact_mod_cast a)
  rw [log_mul (by norm_num) (by positivity)] at l
  let g := log q - log ((s : ℝ) * s)
  have g2 : log 2 ≤ g := by unfold g; linarith
  have gh : 1 / 2 ≤ g := half_log_two.trans g2
  refine ⟨by change 0 < g; linarith, ?_⟩
  have m := log_le_log (by positivity : (0 : ℝ) < 2 * ((q : ℝ) + 1))
    (show 2 * ((q : ℝ) + 1) ≤ 4 * (q : ℝ) by linarith)
  rw [log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity)] at m
  have u : log (2 * ((q : ℝ) + 1)) ≤ (1 + 8 * (s : ℝ) * s) * g := by
    have c := log_le_self (show (0 : ℝ) ≤ 4 * ((s : ℝ) * s) by positivity)
    rw [log_mul (by norm_num) (by positivity)] at c
    have e : log q = g + log ((s : ℝ) * s) := by unfold g; ring
    linarith [mul_le_mul_of_nonneg_left gh (show (0 : ℝ) ≤ (s : ℝ) * s by positivity)]
  have d := log_le_log (by positivity) b
  rw [log_mul (by norm_num) (by positivity), log_pow] at d
  change log (1 / δ) ≤ scale s * g
  unfold scale
  linarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg s)]

/-- Charge all coalitions using the term of degree `h` in `exp h`. -/
private lemma log_choose {L h : ℕ} (hh : 0 < h) (hhL : h ≤ L) :
    log (L.choose h) ≤ h * (1 + log ((L : ℝ) / h)) := by
  have hl : 0 < L := hh.trans_le hhL
  have c : (L.choose h : ℝ) ≤ exp h * ((L : ℝ) / h) ^ h := calc
    _ ≤ (L : ℝ) ^ h / h.factorial := Nat.choose_le_pow_div h L
    _ = ((h : ℝ) ^ h / h.factorial) * ((L : ℝ) / h) ^ h := by
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp h (by positivity) h)
      (by positivity)
  have a := log_le_log (Nat.cast_pos.mpr (Nat.choose_pos hhL)) c
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow] at a
  linarith

private lemma trial_count {N s r B q : ℕ} (hn : 0 < N) (hs : 0 < s) (hb : 0 < B)
    (hq : 0 < q) (a : s * log N + log B < r * (log q - log ((s : ℝ) * s))) :
    N ^ s * B * (s*s) ^ r < q ^ r := by
  suffices (N : ℝ) ^ s * B * ((s : ℝ) * s) ^ r < (q : ℝ) ^ r by exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).1
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow]
  linarith

/-- Round up strictly, since the union bound must be strictly less than one. -/
private lemma trials {s : ℕ} {g d x : ℝ} (hg : 0 < g) (hd : 1 / 2 ≤ d)
    (hgd : d ≤ scale s * g) (hx : 0 ≤ x) :
    ∃ t : ℕ, (t : ℝ) ≤ rateConstant s * (1 + x / d) ∧
      1 + s * x < t * g := by
  let y := scale s * (s + 2 : ℝ) * (1 + x / d)
  have dp : 0 < d := by linarith
  have yp : 0 ≤ y := by unfold y scale; positivity
  refine ⟨⌊y⌋₊ + 1, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    unfold rateConstant
    have b := Nat.floor_le yp
    unfold y at b
    linarith [div_nonneg hx dp.le]
  rw [Nat.cast_add, Nat.cast_one]
  calc
    1 + s * x ≤ (s + 2 : ℝ) * (d + x) := by linarith [mul_nonneg (Nat.cast_nonneg s) dp.le]
    _ = (s + 2 : ℝ) * (1 + x / d) * d := by field_simp
    _ ≤ (s + 2 : ℝ) * (1 + x / d) * (scale s * g) := by gcongr
    _ = y * g := by unfold y; ring
    _ < _ := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one y) hg

/-- When there are too many coalitions, pay for one deterministic seed and
repeat it. Otherwise the `h` simultaneous trials amortize the support count. -/
theorem rate_upper {N L h s : ℕ} {δ : ℝ}
    (hN : 2 ≤ N) (hh : 0 < h) (hhL : h ≤ L) (hd : 0 < δ) (hd' : δ < 1 / 2)
    (hs : 2 ≤ s) :
    ∃ q t : ℕ, 0 < q ∧ (q ≤ 2*s*s ∨ 2*δ*(2*q:ℝ)^s < 1) ∧
      (t : ℝ) ≤ rateConstant s * rate N L h δ ∧
      (N^s*L.choose h*(s*s)^(h*t) < q^(h*t) ∨ N^s*(s*s)^t < q^t) := by
  obtain ⟨q, hq, option, budget⟩ := alphabet hs hd
  have hn : 0 < N := by omega
  have sp : 0 < s := by omega
  have qp : 0 < q := lt_of_lt_of_le (by positivity) hq
  obtain ⟨gp, gd⟩ := advantage hs hd hq budget
  have n := log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hn)
  have r : 1 ≤ (L : ℝ) / h := (one_le_div (by positivity)).2 (by exact_mod_cast hhL)
  have x := add_nonneg (div_nonneg n (Nat.cast_nonneg h))
    (log_nonneg (le_min (show (1 : ℝ) ≤ N by exact_mod_cast hn) r))
  obtain ⟨t, bound, cost⟩ := trials gp (half_log_two.trans (precision hd hd')) gd x
  refine ⟨q, t, qp, option, bound, ?_⟩
  rcases le_total ((L : ℝ) / h) (N : ℝ) with c | c
  · left
    rw [min_eq_right c] at cost
    apply trial_count hn sp (Nat.choose_pos hhL) qp
    rw [Nat.cast_mul]
    have z := mul_lt_mul_of_pos_left cost (show (0 : ℝ) < h by positivity)
    have a : (h : ℝ) * (log N / h) = log N := by field_simp
    have b : (1 : ℝ) ≤ s := by exact_mod_cast sp
    have e := mul_le_mul_of_nonneg_right b
      (mul_nonneg (Nat.cast_nonneg h) (log_nonneg r))
    linarith [log_choose hh hhL, congrArg (fun y : ℝ => (s : ℝ) * y) a]
  · right
    rw [min_eq_left c] at cost
    have a := trial_count (r := t) hn sp (show 0 < 1 by decide) qp (by
      rw [Nat.cast_one, log_one]
      linarith [mul_nonneg (Nat.cast_nonneg s) (div_nonneg n (Nat.cast_nonneg h))])
    simpa using a

end
end WhiteBox.Robust
