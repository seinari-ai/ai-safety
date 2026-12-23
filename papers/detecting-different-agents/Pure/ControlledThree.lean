import Pure.ControlledSamples
import Pure.ControlledCloseness
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A pair whose laws first differ at five rounds, but which needs more
than 3.3 × 10^53 rounds in expectation for 5% identification error. -/
namespace Controlled
open Coin Real Filter Machine
open scoped Topology
noncomputable section

/-- Every conditional within h/2 of fair can be simulated with strength h,
even when the two deviations point in opposite directions. -/
theorem Coin.near {p q h : ℝ} (hh : 0 < h) (hu : h < 1)
    (hp : |p-1/2| ≤ h/2) (hq : |q-1/2| ≤ h/2) : Channel h p q := by
  obtain ⟨l,r⟩ := abs_le.mp hp
  obtain ⟨l',r'⟩ := abs_le.mp hq
  rw [channel_iff hh,abs_le,abs_le]
  have t := sub_nonneg.mpr hu.le
  have u : 0 ≤ 1+h := by linarith
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [mul_le_mul_of_nonneg_left l t,mul_le_mul_of_nonneg_left l u,
      mul_le_mul_of_nonneg_left r t,mul_le_mul_of_nonneg_left r u,
      mul_le_mul_of_nonneg_left l' t,mul_le_mul_of_nonneg_left l' u,
      mul_le_mul_of_nonneg_left r' t,mul_le_mul_of_nonneg_left r' u]

theorem Coin.info_upper {h : ℝ} (hh : 0 < h) (hu : h < 1) : info h ≤ 2*h^2/(1-h) := by
  have ht : 0 < 1-h := by linarith
  apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0 < (1+h)/(1-h) by positivity)) hh.le).trans
  field_simp; linarith

private theorem log19 : (294:ℝ)/100 < log 19 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  rw [show (294:ℝ)/100 = (3:ℕ)*1-6/100 by norm_num,exp_sub,exp_nat_mul,div_lt_iff₀ (exp_pos _)]
  have t := pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos _).le (by decide : (3:ℕ) ≠ 0)
  linarith [add_one_le_exp (6/100)]

/-- An arithmetic certificate independent of the source construction. -/
theorem Coin.cost {h n C : ℝ} (hh : 0 < h) (hu : h < 1) (hc : 0 ≤ C)
    (budget : C*(2*h^2/(1-h)) ≤ 2646/1000)
    (ev : (1-2*(1/20))*log ((1-1/20)/(1/20)) ≤ n * info h) : C < n := by
  have e : (1-1/20)/(1/20) = (19:ℝ) := by norm_num
  rw [e] at ev
  have nn : 0 ≤ info h := by
    have p : 0 < 1-h := by linarith
    exact mul_nonneg hh.le (log_nonneg ((one_le_div p).mpr (by linarith)))
  by_contra! small
  have lo := mul_le_mul_of_nonneg_right small nn
  have up := mul_le_mul_of_nonneg_left (info_upper hh hu) hc
  linarith only [ev,lo,up,budget,log19]

/-- Original numerical threshold: this implication exposes the entire
required one-step comparison instead of assuming a block-TV extrapolation. -/
theorem Machine.Below.five_percent {A S U : Type} [Fintype S] [Fintype U]
    {P : Machine A Bool S} {Q : Machine A Bool U} (g : P.Below Q (155/10^28))
    {k : ℕ} (e : Experiment A Bool k) (ha : 1-1/20 ≤ P.report e) (hb : Q.report e ≤ 1/20) :
    55*10^50 < P.expected e := by
  exact cost (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (g.sample_lower (by norm_num) (by norm_num) e (by norm_num) (by norm_num) ha hb)

namespace Sharp
variable {n m : ℕ} {P : Machine Bool Bool (Fin n)} {Q : Machine Bool Bool (Fin m)}

theorem Close.below {R : ℚ} (hp : Close P R) (hq : Close Q R) (hr : 10 ≤ R) :
    P.Below Q (2/(R:ℝ)) := by
  have r : 10 ≤ (R:ℝ) := by exact_mod_cast hr
  have rp : 0 < (R:ℝ) := by linarith
  refine ⟨hp.positive hr,hq.positive hr,fun u a => near (by positivity)
    ((div_lt_iff₀ rp).mpr (by linarith)) ?_ ?_⟩
  · rw [show 2/(R:ℝ)/2 = 1/R by ring]; exact (hp.conditional hr u a).2
  · rw [show 2/(R:ℝ)/2 = 1/R by ring]; exact (hq.conditional hr u a).2

/-- The same positive rational pair works for every horizon, experiment,
and convergent sequence of truncations. Its five-step discrepancy has a
nonzero parity coefficient. All bounds are charged under the first law. -/
theorem three : ∃ P Q : Machine Bool Bool (Fin 3), Attains P Q ∧
    (∀ k : ℕ, (∃ e : Experiment Bool Bool k, P.report e ≠ Q.report e) ↔ 5 ≤ k) ∧
    (∀ k (e : Experiment Bool Bool k), 1-1/20 ≤ P.report e → Q.report e ≤ 1/20 →
      33*10^52 < P.expected e) ∧
    ∀ (e : ∀ k, Experiment Bool Bool k) (a b n : ℝ),
      Tendsto (fun k => P.report (e k)) atTop (𝓝 a) →
      Tendsto (fun k => Q.report (e k)) atTop (𝓝 b) →
      Tendsto (fun k => P.expected (e k)) atTop (𝓝 n) →
      1-1/20 ≤ a → b ≤ 1/20 → 33*10^52 < n := by
  have hR : (10:ℚ) ≤ 10^27 := by norm_num
  obtain ⟨P,Q,g,l,r⟩ := optimal (by decide : 0 < 3) (by decide : 0 < 3) hR
  have b := l.below r hR
  push_cast at b
  have num {n : ℝ} (v : (1-2*(1/20))*log ((1-1/20)/(1/20)) ≤ n * info (2/10^27)) :
      33*10^52 < n := cost (by norm_num) (by norm_num) (by norm_num) (by norm_num) v
  refine ⟨P,Q,g,g.adaptive,fun k e ha hb => num ?_,fun e a q n pa pq pn ha hb => num ?_⟩
  · exact b.sample_lower (by norm_num) (by norm_num) e (by norm_num) (by norm_num) ha hb
  · exact b.limit_lower (by norm_num) (by norm_num) e pa pq pn (by norm_num) (by norm_num) ha hb

#print axioms three
#print axioms Close.below
#print axioms Machine.Below.five_percent
end Sharp
end
end Controlled
