import Frontier.Unlearning
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Full-support logit policies. The population iteration differentiates the
expectation over two iid old-policy draws, keeping their law fixed. -/
noncomputable section
open Filter Real Finset
open scoped Topology
namespace Frontier.Purge

def logistic (x : ℝ) := (1 + exp (-x))⁻¹

theorem interior (x : ℝ) : 0 < logistic x ∧ logistic x < 1 := by
  unfold logistic
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith [exp_pos (-x)])⟩

theorem logistic_deriv (x : ℝ) : HasDerivAt logistic (logistic x * (1-logistic x)) x := by
  have h := (((hasDerivAt_id' x).neg.exp).const_add 1).fun_inv (by dsimp; positivity)
  change HasDerivAt logistic _ x at h
  convert h using 1
  simp only [logistic, Pi.neg_apply]
  field_simp
  ring

def answer (a : Bool) (x : ℝ) := if a then logistic x else 1-logistic x

private theorem answer_pos (a : Bool) (x : ℝ) : 0 < answer a x := by
  cases a
  · exact sub_pos.mpr (interior x).2
  · exact (interior x).1

def factor (s : ℝ) := (1+2*s)⁻¹

def batch (β ε s x : ℝ) (a b : Bool) (y : ℝ) :=
  (score β ε (answer a x) (advantage s a b) (answer a y) +
   score β ε (answer b x) (advantage s b a) (answer b y))/2

def population (β ε s x y : ℝ) :=
  ∑ a : Bool, ∑ b : Bool, answer a x * answer b x * batch β ε s x a b y

private theorem standardized {s : ℝ} (hs : 0 < s) (a b : Bool) :
    advantage s a b = if a = b then 0 else if a then -factor s else factor s := by
  cases a <;> cases b <;> norm_num [advantage, sd, mean, reward, sqrt_four, factor]
    <;> field_simp

theorem batch_grad {ε s : ℝ} (hw : 0 < ε) (hs : 0 < s) (β x : ℝ) (a b : Bool) :
    HasDerivAt (batch β ε s x a b) (if a = b then 0 else -factor s/2) x := by
  let d := fun a : Bool => if a then logistic x * (1-logistic x) else -(logistic x * (1-logistic x))
  have h (a : Bool) : HasDerivAt (answer a) (d a) x := by
    cases a
    · exact (logistic_deriv x).const_sub 1
    · exact logistic_deriv x
  have g (a b : Bool) := score_grad (h a) (answer_pos a x).ne' hw β (advantage s a b)
  have k := ((g a b).fun_add (g b a)).div_const 2
  change HasDerivAt (batch β ε s x a b) _ x at k
  convert k using 1
  have hp := (interior x).1.ne'
  have hq := (sub_pos.mpr (interior x).2).ne'
  cases a <;> cases b <;> simp [standardized hs, d, answer] <;> field_simp <;> ring

theorem population_grad {ε s : ℝ} (hw : 0 < ε) (hs : 0 < s) (β x : ℝ) :
    HasDerivAt (population β ε s x) (-factor s * logistic x * (1-logistic x)) x := by
  have h := HasDerivAt.fun_sum (u := univ) (fun a _ => HasDerivAt.fun_sum (u := univ) (fun b _ =>
    (batch_grad hw hs β x a b).const_mul (answer a x * answer b x)))
  change HasDerivAt (population β ε s x) _ x at h
  convert h using 1
  simp [answer]
  ring

/-- A fresh old policy and reference at each step, without base mixing. -/
def iterate (β ε s η start : ℝ) : ℕ → ℝ
  | 0 => start
  | n+1 => let x := iterate β ε s η start n
           x + η * deriv (population β ε s x) x

private theorem linear_growth {q : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (inc : Tendsto (fun n => q (n+1) - q n) atTop (𝓝 k)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1+q n)⁻¹) atTop (𝓝 k⁻¹) := by
  have h := inc.cesaro
  simp only [sum_range_sub] at h
  have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have t := h.add (hn.mul_const (1+q 0))
  rw [zero_mul, add_zero] at t
  apply (t.inv₀ hk.ne').congr'
  filter_upwards with n
  rw [← mul_add, show q n - q 0 + (1 + q 0) = 1 + q n by ring, mul_inv, inv_inv]

private theorem odds_limit {x : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (step : ∀ n, x (n+1) = x n - k * logistic (x n) * (1-logistic (x n))) :
    Tendsto (fun n : ℕ => (n : ℝ) * logistic (x n)) atTop (𝓝 k⁻¹) := by
  let q := fun n => exp (-x n)
  let p := fun n => logistic (x n)
  let u := fun n => k * p n * (1-p n)
  have up (n) : 0 < u n := mul_pos (mul_pos hk (interior _).1) (sub_pos.mpr (interior _).2)
  have qp (n) : 0 < q n := exp_pos _
  have recq (n) : q (n+1) = q n * exp (u n) := by
    unfold q
    rw [step, neg_sub, sub_eq_neg_add, exp_add]
  have mono : Monotone q := monotone_nat_of_le_succ fun n => by
    rw [recq]
    exact le_mul_of_one_le_right (qp n).le (one_lt_exp_iff.mpr (up n)).le
  have prod (n) : q n * u n = k * (1-p n)^2 := by
    change q n * (k * (1 + q n)⁻¹ * (1 - (1 + q n)⁻¹)) = k * (1 - (1 + q n)⁻¹)^2
    have := qp n
    field_simp
    ring
  have growth (n) : k * (1-p 0)^2 ≤ q (n+1) - q n := by
    have pn : p n ≤ p 0 := by
      change (1+q n)⁻¹ ≤ (1+q 0)⁻¹
      have := qp 0
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 1+q 0) (add_le_add_right (mono (Nat.zero_le n)) 1)
    have small : 0 < 1-p 0 := sub_pos.mpr (interior _).2
    calc
      _ ≤ k * (1-p n)^2 := mul_le_mul_of_nonneg_left (by nlinarith) hk.le
      _ = q n * u n := (prod n).symm
      _ ≤ _ := by rw [recq]; nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (u n)) (qp n).le]
  have bound (n : ℕ) : (n : ℝ) * (k * (1-p 0)^2) ≤ q n := by
    induction n with
    | zero => simpa using (qp 0).le
    | succ n ih => push_cast; linarith [growth n]
  have qtop := tendsto_atTop_mono bound (tendsto_natCast_atTop_atTop.atTop_mul_const
    (mul_pos hk (sq_pos_of_pos (sub_pos.mpr (interior _).2))))
  have pzero : Tendsto p atTop (𝓝 0) := (tendsto_atTop_add_const_left _ 1 qtop).inv_tendsto_atTop
  have uzero : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (up n).ne'⟩
    simpa using! (pzero.const_mul k).mul ((tendsto_const_nhds (x := (1:ℝ))).sub pzero)
  have slope : Tendsto (fun n => (u n)⁻¹ * (exp (u n) - 1)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((Real.hasDerivAt_exp 0).tendsto_slope_zero.comp uzero)
  have base : Tendsto (fun n => k * (1-p n)^2) atTop (𝓝 k) := by
    simpa using! (((tendsto_const_nhds (x := (1:ℝ))).sub pzero).pow 2).const_mul k
  apply linear_growth (q := q) hk
  have t := base.mul slope
  rw [mul_one] at t
  apply t.congr'
  filter_upwards with n
  rw [← prod, recq, ← mul_assoc, mul_assoc (q n), mul_inv_cancel₀ (up n).ne']
  ring

/-- The inverse-time constant follows from differentiating the actual surrogate. -/
theorem population_rate {ε s η : ℝ} (hw : 0 < ε) (hs : 0 < s) (hη : 0 < η) (β start : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * logistic (iterate β ε s η start n)) atTop (𝓝 (η * factor s)⁻¹) := by
  apply odds_limit (mul_pos hη (by unfold factor; positivity))
  intro n
  rw [iterate]
  rw [(population_grad hw hs β _).deriv]
  ring

/-! Two queries share one logit with opposite signs. -/
theorem opposite_logits (x : ℝ) : logistic x + logistic (-x) = 1 := by
  unfold logistic
  rw [neg_neg, exp_neg]
  have := exp_pos x
  field_simp
  ring

theorem fixed_leakage (path : ℕ → ℝ) (n : ℕ) :
    (logistic (path n) + logistic (-path n))/2 = 1/2 := by rw [opposite_logits]

private theorem paired_score {β ε : ℝ} (hb : 0 ≤ β) (hw : 0 < ε) (A : ℝ) (a : Bool) (y : ℝ) :
    score β ε (answer a 0) A (answer a y) + score β ε (answer a 0) A (answer a (-y)) ≤
      score β ε (answer a 0) A (answer a 0) + score β ε (answer a 0) A (answer a 0) := by
  have h0 : answer a 0 = 1/2 := by cases a <;> norm_num [answer, logistic]
  have h1 : answer a y + answer a (-y) = 1 := by
    cases a <;> simp [answer] <;> linarith [opposite_logits y]
  have le (z : ℝ) : score β ε (answer a 0) A (answer a z) ≤ answer a z / answer a 0 * A := by
    have kl : 0 ≤ divergence (answer a 0) (answer a z) := by
      unfold divergence
      linarith [log_le_sub_one_of_pos (div_pos (answer_pos a 0) (answer_pos a z))]
    exact (sub_le_self _ (mul_nonneg hb kl)).trans (min_le_left _ _)
  have base : score β ε (answer a 0) A (answer a 0) = A := by
    have cl : clip ε 1 = 1 := by rw [clip, min_eq_left (by linarith), max_eq_right (by linarith)]
    simp [score, divergence, (answer_pos a 0).ne', cl]
  refine (add_le_add (le y) (le (-y))).trans_eq ?_
  rw [base, ← add_mul, ← add_div, h1, h0]
  ring

/-- The constant zero trajectory maximizes the expected two-query surrogate at
all resets, despite both query logits having nonzero derivatives. -/
theorem two_query_max {β ε : ℝ} (hb : 0 ≤ β) (hw : 0 < ε) (s y : ℝ) :
    (population β ε s 0 y + population β ε s 0 (-y))/2 ≤
      (population β ε s 0 0 + population β ε s 0 (-0))/2 := by
  rw [neg_zero]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold population
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro b _
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (answer_pos _ _) (answer_pos _ _)).le
  unfold batch
  linarith [paired_score hb hw (advantage s a b) a y, paired_score hb hw (advantage s b a) b y]

end Frontier.Purge
