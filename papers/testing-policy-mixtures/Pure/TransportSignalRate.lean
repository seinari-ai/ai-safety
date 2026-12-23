import Pure.TransportPrice
import Pure.TransportCategorical

/-! Arithmetic of the split-energy signal and its exact categorical cap. -/
namespace TransportGame.Pool
open Real Categorical Controlled
noncomputable section

/-- A signal-to-noise factor r costs at most r² in the horizon, including
both sublinear terms and the linear-in-K term. -/
theorem signal_rate {a d ε T r : ℝ} (ha : 0 < a) (hd : 0 < d) (he : 0 < ε)
    (hr : 1 ≤ r) (cap : r^2 * priceL a d ε ≤ T) :
    r * √(a*T) ≤ signal d ε T := by
  have rp := zero_lt_one.trans_le hr
  unfold priceL goalScale at cap
  rw [mul_max_of_nonneg _ _ (sq_nonneg _),mul_max_of_nonneg _ _ (sq_nonneg _),max_le_iff,max_le_iff] at cap
  obtain ⟨b,g,q⟩ := cap
  have tp : 0 < T := lt_of_lt_of_le (by positivity) b
  have rs : 1 ≤ r^2 := one_le_pow₀ hr
  have lin : r^2*a ≤ T*ε^2 := by rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at b; exact b
  have quad : r*√(a*d) ≤ T*ε^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at q
    exact (mul_le_mul_of_nonneg_right (show r ≤ r^2 by nlinarith) (by positivity)).trans q
  have cub : r^2*a*d^2 ≤ T^3*ε^4 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at g
    have h := pow_le_pow_left₀ (by positivity) g 3
    rw [mul_pow,mul_pow,← rpow_mul_natCast (show 0 ≤ a*d^2 by positivity),← rpow_mul_natCast he.le] at h
    norm_num [show (1/3:ℝ)*3 = 1 by norm_num,show (4/3:ℝ)*3 = 4 by norm_num] at h
    have z : r^2 ≤ (r^2)^3 := le_self_pow₀ rs (by decide)
    linarith only [h,mul_le_mul_of_nonneg_right z (show 0 ≤ a*d^2 by positivity)]
  unfold signal
  refine le_min ?_ (le_min ?_ ?_)
  · rw [le_div_iff₀ hd]; apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right cub tp.le]
  · rw [le_div_iff₀ (sqrt_pos_of_pos hd),sqrt_mul ha.le]; rw [sqrt_mul ha.le] at quad
    linarith only [mul_le_mul_of_nonneg_right quad (sqrt_nonneg T)]
  · apply le_of_sq_le_sq _ (by positivity); rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right lin tp.le]

variable {X G D : Type} [Fintype X] [Nonempty X] [Fintype G] [Nonempty G] [Fintype D] [Nonempty D]

/-- Exact all-confidence bound throughout the range where goals dominate
rows times alphabet size. The existing full-symbol game suffices here. -/
theorem goal_dense {L ε : ℝ} (he : 0 < ε) (le : ε ≤ 1/4) (hl : 8 ≤ L)
    (large : Fintype.card X * Fintype.card D ≤ Fintype.card G) :
    let T := ⌈2048 * priceL (Fintype.card G*L) (Fintype.card D) ε⌉₊
    ∃ e : Experiment (X × Option G) D T, Categorical.Solves (bounded e) ε (exp (-L)) T := by
  have h : (Fintype.card X:ℝ) * Fintype.card D ≤ Fintype.card G := by exact_mod_cast large
  have lp : 0 < L := by linarith
  have sz : Categorical.size X G D ≤ 2 * (Fintype.card G:ℝ) := by unfold Categorical.size; rw [max_le_iff]; constructor <;> linarith
  have hd : exp (-L) ≤ 1/4 := by
    rw [exp_neg,← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp L])
  apply Categorical.sample_upper he (by linarith) (exp_pos _) hd
  rw [exp_neg,one_div,inv_inv,log_exp]
  refine le_trans ?_ (Nat.le_ceil _)
  unfold priceL
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0:ℝ) ≤ 2048))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right sz lp.le]) (sq_nonneg _)

#print axioms signal_rate
#print axioms goal_dense
end
end TransportGame.Pool
