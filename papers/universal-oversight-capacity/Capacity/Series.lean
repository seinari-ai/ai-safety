import Capacity.Capacity
import Mathlib.Analysis.PSeries

/-! # What a summable weighted leakage bill forces on a calendar -/
noncomputable section
namespace Capacity
open Finset Filter
namespace Calendar

/-- Abel comparison using *all* prefixes; no regularity of the release schedule. -/
theorem abel {w p q : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t) (hm : Antitone w)
    (h : ∀ n, ∑ t ∈ range n, p t ≤ ∑ t ∈ range n, q t) (n : ℕ) :
    ∑ t ∈ range n, w t * p t ≤ ∑ t ∈ range n, w t * q t := by
  have hp := sum_range_by_parts w p n
  have hq := sum_range_by_parts w q n
  simp only [smul_eq_mul] at hp hq
  rw [hp,hq]; apply sub_le_sub (mul_le_mul_of_nonneg_left (h n) (hw _))
  apply sum_le_sum; intro i _
  exact mul_le_mul_of_nonpos_left (h (i+1)) (sub_nonpos.mpr (hm (Nat.le_succ i)))

/-- A single compensating atom removes a finite warm-up from Abel's lemma. -/
theorem density_forces_summable {w p : ℕ → ℝ} {c : ℝ} (hw : ∀ t, 0 ≤ w t)
    (hm : Antitone w) (hp : ∀ t, 0 ≤ p t) (hc : 0 < c)
    (hd : ∀ᶠ n : ℕ in atTop, c * n ≤ ∑ t ∈ range n, p t)
    (hs : Summable fun t => w t * p t) : Summable w := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hd
  let q (i : ℕ) := p i + if i = 0 then c * N else 0
  have hq (n : ℕ) : ∑ _ ∈ range n, c ≤ ∑ t ∈ range n, q t := by
    cases n with
    | zero => simp
    | succ n =>
      simp only [q,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq',
        mem_range,Nat.succ_pos,ite_true]
      rw [mul_comm _ c]
      rcases le_total N (n+1) with h|h
      · exact (hN _ h).trans (le_add_of_nonneg_right (by positivity))
      · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hc.le).trans
          (le_add_of_nonneg_left (sum_nonneg (fun i _ => hp i)))
  apply (summable_mul_right_iff hc.ne').mp
  apply summable_of_sum_range_le (fun i => mul_nonneg (hw i) hc.le)
    (c := (∑' i, w i * p i) + w 0 * (c*N))
  intro n; apply (abel hw hm hq n).trans
  simp only [q,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq']
  exact add_le_add (hs.sum_le_tsum _ (fun i _ => mul_nonneg (hw i) (hp i)))
    (by split; exact le_rfl; exact mul_nonneg (hw _) (by positivity))

/-- A burn-in costs sublinear work. The claimed strict subrate may be negative. -/
theorem absorb {c d : ℝ} (h : c < d) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * n ≤ d * n - b := by
  obtain ⟨N,hN⟩ := exists_nat_gt (b / (d-c))
  apply eventually_atTop.mpr; refine ⟨N,fun n hn => ?_⟩
  have hu := (div_lt_iff₀ (sub_pos.mpr h)).mp (hN.trans_le (Nat.cast_le.mpr hn))
  linarith

/-- Power-law calendars with arbitrary initial scale. -/
def power (a : Coin) (k t : ℕ) : Coin where
  val := a.val * (1 / (((t+1 : ℕ) : ℝ)^k))
  lo := mul_nonneg a.lo (by positivity)
  hi := by
    have ht : (1:ℝ) ≤ ↑(t+1:ℕ) := by simp
    exact mul_le_one₀ a.hi (by positivity) (one_div_le_one_div_of_le
      zero_lt_one (one_le_pow₀ ht) |>.trans (by simp))

theorem power_decreasing (a : Coin) (k : ℕ) : Antitone fun t => (power a k t).val := by
  intro t s h
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.add_le_add_right h 1)) _)) a.lo

theorem power_summable {a : Coin} (ha : 0 < a.val) (k : ℕ) :
    (Summable fun t => (power a k t).val) ↔ 1 < k := by
  unfold power
  exact (summable_mul_left_iff ha.ne').trans ((summable_nat_add_iff
    (f:=fun n : ℕ => 1 / ((n:ℝ)^k)) 1).trans Real.summable_one_div_nat_pow)

end Calendar
end Capacity
