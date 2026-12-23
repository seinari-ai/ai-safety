import Goodhart.Walk

/-! The same sharp large-deviation exponent controls ranking error and minimax utility
regret with the reject option. We retain finite-sample, dimension-dependent factors. -/

noncomputable section
namespace Goodhart
open Finset Real Filter Topology
namespace Walk
variable (c σ : Rate)

lemma affinity_nonneg : 0 ≤ affinity c σ := by
  have := c.property.1
  exact add_nonneg (sub_nonneg.mpr c.property.2) (by positivity)

lemma affinity_le : affinity c σ ≤ 1 := by
  have h : √(σ.val * (1-σ.val)) ≤ 1/2 := sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (σ.val-1/2)]⟩
  unfold affinity; linarith [mul_le_mul_of_nonneg_left h c.property.1]

lemma affinity_lt (hc : 0 < c.val) (hs : σ.val < 1-σ.val) : affinity c σ < 1 := by
  have h : √(σ.val * (1-σ.val)) < 1/2 := (sqrt_lt' (by norm_num)).mpr (by nlinarith [sq_pos_of_ne_zero (show σ.val-1/2 ≠ 0 by linarith)])
  unfold affinity; linarith [mul_lt_mul_of_pos_left h hc]

lemma affinity_pos (hs : 0 < σ.val) (ht : σ.val < 1) : 0 < affinity c σ := by
  rcases c.property.1.eq_or_lt with he|he
  · simp [affinity, ← he]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr c.property.2) (mul_pos (by positivity)
    (sqrt_pos_of_pos (mul_pos hs (sub_pos.mpr ht))))

lemma lower (hs : 0 < σ.val) (ht : σ.val < 1) (n : ℕ) :
    affinity c σ / ((n:ℝ)+2) * affinity c σ ^ n ≤ risk c σ n 1 1 := by
  have hnn := affinity_nonneg c σ
  have hr : 0 ≤ risk c σ n 1 1 := by
    have h := (accuracy_bounds c σ n).2
    rw [← sub_nonneg, error_eq] at h
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← pow_succ']
  obtain ⟨k,h|h⟩ := Nat.even_or_odd' n
  · rw [pow_succ]
    have he := even_lower c σ hs ht k
    rw [← h] at he
    have hn : (n:ℝ) = 2*k := by exact_mod_cast h
    linarith [mul_le_of_le_one_right (pow_nonneg hnn n) (affinity_le c σ),
      mul_nonneg (by linarith : (0:ℝ) ≤ n+2-(2*k+1)) hr]
  · have he := even_lower c σ hs ht (k+1)
    have hn : n+1 = 2*(k+1) := by omega
    rw [← hn] at he
    have hm : risk c σ (n+1) 1 1 ≤ risk c σ n 1 1 := sub_le_sub_left
      (V_mono_samples guess c σ _ _ (Nat.le_succ n)) _
    have h' : 2*((k+1:ℕ):ℝ)+1 = n+2 := by exact_mod_cast (show 2*(k+1)+1 = n+2 by omega)
    rw [h'] at he
    exact he.trans (by rw [mul_comm _ ((n:ℝ)+2)]; exact mul_le_mul_of_nonneg_left hm (by positivity))

/-- The polynomial factors lose at most log(n+2)/n in the rate, plus a constant/n term. -/
theorem squeeze_rate (f : ℕ → ℝ) {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (hp : 0 < affinity c σ)
    (hl : ∀ n : ℕ, A / ((n:ℝ)+2) * affinity c σ ^ n ≤ f n)
    (hu : ∀ n, f n ≤ B * affinity c σ ^ n) :
    Tendsto (fun n => log (f n) / n) atTop (𝓝 (log (affinity c σ))) := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => log ((n:ℝ)+2) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 2 hnat)
  have h₁ : Tendsto (fun n : ℕ => log A / n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
  have h₂ : Tendsto (fun n : ℕ => log B / n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
  have ht := tendsto_const_nhds (x := log (affinity c σ)) (f := (atTop : Filter ℕ))
  have l := (h₁.sub hlog).add ht
  have u := h₂.add ht
  rw [sub_zero,zero_add] at l
  rw [zero_add] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by positivity
    have h := log_le_log (by positivity) (hl n)
    rw [log_mul (by positivity) (by positivity),log_div ha.ne' (by positivity),log_pow] at h
    rw [← sub_div, ← mul_div_cancel_left₀ (log (affinity c σ)) hn'.ne', ← add_div]
    exact div_le_div_of_nonneg_right h hn'.le
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by positivity
    have h := log_le_log (lt_of_lt_of_le (by positivity) (hl n)) (hu n)
    rw [log_mul hb.ne' (by positivity),log_pow] at h
    rw [← mul_div_cancel_left₀ (log (affinity c σ)) hn'.ne', ← add_div]
    exact div_le_div_of_nonneg_right h hn'.le

theorem exponent (hs : 0 < σ.val) (ht : σ.val < 1) :
    Tendsto (fun n => log (1 - accuracy c σ n) / n) atTop (𝓝 (log (affinity c σ))) := by
  have hp := affinity_pos c σ hs ht
  apply squeeze_rate c σ (fun n => 1 - accuracy c σ n) (A := 1/2 * affinity c σ) (B := 1/2)
    (by positivity) (by norm_num) hp
  · intro n
    rw [error_eq, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (lower c σ hs ht n) (by norm_num)
  · intro n; rw [error_eq]; exact mul_le_mul_of_nonneg_left (upper c σ n) (by norm_num)

end Walk
namespace Stakes
open Walk
variable (R : Stakes) (c σ : Rate)

def regret (n : ℕ) := R.a - optimum (R.payoff allPolicies) c σ n

private lemma gap_test {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * R.a * min x y ≤ R.a * (x+y) - (R.payoff allPolicies).value (vec x y) ∧
    R.a * (x+y) - (R.payoff allPolicies).value (vec x y) ≤ (R.a+R.b) * min x y := by
  rw [reject_value]
  have ha := R.pos
  have hb := R.cost
  constructor
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', max_le_iff, max_le_iff]
    have hm := mul_le_mul_of_nonneg_left (min_le_left x y) ha.le
    have hn := mul_le_mul_of_nonneg_left (min_le_right x y) ha.le
    exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_right hb hy],
      by linarith [mul_le_mul_of_nonneg_right hb hx]⟩
  · have hm := le_max_right 0 (max (R.a*x-R.b*y) (R.a*y-R.b*x))
    rcases le_total x y with h|h
    · rw [min_eq_left h]; linarith [(le_max_right _ _).trans hm]
    · rw [min_eq_right h]; linarith [(le_max_left _ _).trans hm]

/-- The exact comparison with ordinary two-point error is uniform over all experiments in
this family. The constants include a possible cost imbalance between correct and wrong bets. -/
theorem regret_bounds (n : ℕ) : 2 * R.a * (1-accuracy c σ n) ≤ R.regret c σ n ∧
    R.regret c σ n ≤ (R.a+R.b) * (1-accuracy c σ n) := by
  let p (w : Word n) := 1/2 * likelihood c σ true w
  let q (w : Word n) := 1/2 * likelihood c σ false w
  let g := fun w => R.a * (p w + q w) - (R.payoff allPolicies).value (vec (p w) (q w))
  have he : R.regret c σ n = ∑ w, g w := by
    have h := expand c σ (R.payoff allPolicies) n 0 (1/2) (1/2)
    rw [Nat.zero_add] at h
    simp only [regret, optimum, h, V_zero, g, p, q, sum_sub_distrib, ← mul_sum, sum_add_distrib, mass]
    ring
  have hr : 1-accuracy c σ n = ∑ w, min (p w) (q w) := by
    have h := sum_min c σ n (1/2) (1/2)
    rw [risk, show (1:ℝ)/2+1/2=1 by norm_num] at h; exact h
  rw [he, hr, mul_sum, mul_sum]
  have hg (w : Word n) := R.gap_test (x := p w) (y := q w)
    (mul_nonneg (by norm_num) (nonneg _ _ _ _)) (mul_nonneg (by norm_num) (nonneg _ _ _ _))
  exact ⟨sum_le_sum fun w _ => (hg w).1, sum_le_sum fun w _ => (hg w).2⟩

theorem regret_exponent (hs : 0 < σ.val) (ht : σ.val < 1) :
    Tendsto (fun n => log (R.regret c σ n) / n) atTop (𝓝 (log (affinity c σ))) := by
  have hp := affinity_pos c σ hs ht
  have ha := R.pos
  have hb := R.bpos
  apply squeeze_rate c σ (R.regret c σ) (A := R.a * affinity c σ) (B := (R.a+R.b) * (1/2))
    (by positivity) (by positivity) hp
  · intro n; apply le_trans _ (R.regret_bounds c σ n).1
    rw [error_eq, mul_div_assoc, mul_assoc]; linarith [mul_le_mul_of_nonneg_left (lower c σ hs ht n) ha.le]
  · intro n; apply le_trans (R.regret_bounds c σ n).2
    rw [error_eq, mul_assoc]; exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (upper c σ n) (by norm_num)) (by positivity)

end Stakes
end Goodhart
