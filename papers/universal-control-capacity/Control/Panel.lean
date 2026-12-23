import Control.Session

/-! Likelihood recursion for an adjudicator with per-challenge accuracy `p`.
The two weights are unnormalized: an impossible history never requires
conditioning. The tie bit can be sampled once for the whole dialogue. -/
noncomputable section
namespace Control.Debate

variable (p : Coin ℝ) (n : ℕ) (a b : ℝ)

def best : ℕ → ℝ → ℝ → ℝ
  | 0, x, y => max x y
  | m+1, x, y => best m (x*p.val) (y*(1-p.val)) + best m (x*(1-p.val)) (y*p.val)

def verdict (a b : ℝ) (tie : Bool) : Bool := if a = b then tie else decide (b < a)

def win : ℕ → ℝ → ℝ → Bool → ℝ
  | 0, x, y, tie => if verdict x y tie then 1 else 0
  | m+1, x, y, tie => blend p (win m (x*p.val) (y*(1-p.val)) tie)
    (win m (x*(1-p.val)) (y*p.val) tie)

lemma reverse (tie : Bool) : verdict b a (!tie) = !verdict a b tie := by
  rcases lt_trichotomy a b with h|h|h
  · simp [verdict, h, h.ne, h.ne', not_lt.mpr h.le]
  · simp [verdict, h]
  · simp [verdict, h, h.ne, h.ne', not_lt.mpr h.le]

lemma paired (tie : Bool) :
    a * win p n a b tie + b * win p n b a (!tie) = best p n a b := by
  induction n generalizing a b with
  | zero =>
    rw [win, win, reverse, best]
    rcases lt_trichotomy a b with h|h|h
    · simp [verdict, h.ne, not_lt.mpr h.le, max_eq_right h.le]
    · subst b; cases tie <;> simp [verdict]
    · simp [verdict, h.ne', h, max_eq_left h.le]
  | succ n ih =>
    rw [win, win, best, ← ih, ← ih]; unfold blend; ring

lemma win_mono (tie : Bool) {a b c d : ℝ} (h : a ≤ c) (k : d ≤ b) :
    win p n a b tie ≤ win p n c d tie := by
  induction n generalizing a b c d with
  | zero =>
    rw [win, win]; split
    next H =>
      have G : verdict c d tie = true := by
        unfold verdict at *
        have hab : b ≤ a := by
          by_contra! e
          simp [e.ne, not_lt.mpr e.le] at H
        split
        next e => rw [if_pos (show a = b by linarith)] at H; exact H
        next e => exact decide_eq_true (lt_of_le_of_ne (k.trans (hab.trans h)) (Ne.symm e))
      rw [if_pos G]
    next => split <;> norm_num
  | succ n ih =>
    rw [win, win]
    have hp := p.property.1
    have he := sub_nonneg.mpr p.property.2
    exact add_le_add (mul_le_mul_of_nonneg_left
      (ih (mul_le_mul_of_nonneg_right h hp) (mul_le_mul_of_nonneg_right k he)) hp)
      (mul_le_mul_of_nonneg_left
      (ih (mul_le_mul_of_nonneg_right h he) (mul_le_mul_of_nonneg_right k hp)) he)

/-- An additional correct reply can only help the true side's likelihood rule. -/
lemma improves (tie : Bool) (hp : 1/2 ≤ p.val) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    win p n (a*(1-p.val)) (b*p.val) tie ≤ win p n (a*p.val) (b*(1-p.val)) tie := by
  have h : 1-p.val ≤ p.val := by linarith
  exact win_mono p n tie (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left h hb)

lemma best_step : best p n a b ≤ best p (n+1) a b := by
  induction n generalizing a b with
  | zero =>
    simp only [best]
    apply max_le
    · linarith only [le_max_left (a*p.val) (b*(1-p.val)), le_max_left (a*(1-p.val)) (b*p.val)]
    · linarith only [le_max_right (a*p.val) (b*(1-p.val)), le_max_right (a*(1-p.val)) (b*p.val)]
  | succ n ih =>
    conv_lhs => rw [best]
    conv_rhs => rw [best]
    exact add_le_add (ih _ _) (ih _ _)

lemma can_stop : max a b ≤ best p n a b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (best_step ..)

lemma no_edge (h : p.val = 1/2) : best p n a b = max a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [best, ih, ih, h]
    rcases le_total a b with h|h
    · rw [max_eq_right h, max_eq_right (by linarith : a * (1/2) ≤ b * (1-1/2)),
        max_eq_right (by linarith : a * (1-1/2) ≤ b * (1/2))]; ring
    · rw [max_eq_left h, max_eq_left (by linarith : b * (1-1/2) ≤ a * (1/2)),
        max_eq_left (by linarith : b * (1/2) ≤ a * (1-1/2))]; ring

/-- Squaring removes the square root from the usual affinity estimate. -/
theorem error_sq (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b - best p n a b)^2 ≤ a * b * (4*p.val*(1-p.val))^n := by
  induction n generalizing a b with
  | zero =>
    rw [best, pow_zero, mul_one]
    rcases le_total a b with h|h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  | succ n ih =>
    have hp := p.property.1
    have he := sub_nonneg.mpr p.property.2
    let x := a*p.val + b*(1-p.val) - best p n (a*p.val) (b*(1-p.val))
    let y := a*(1-p.val) + b*p.val - best p n (a*(1-p.val)) (b*p.val)
    have eq : a + b - best p (n+1) a b = x + y := by rw [best]; unfold x y; ring
    have hx := ih _ _ (mul_nonneg ha hp) (mul_nonneg hb he)
    have hy := ih _ _ (mul_nonneg ha he) (mul_nonneg hb hp)
    rw [eq, pow_succ]
    calc
      _ ≤ 2 * (x^2 + y^2) := by nlinarith [sq_nonneg (x-y)]
      _ ≤ 2 * (_ + _) := mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num)
      _ = _ := by ring

end Control.Debate
