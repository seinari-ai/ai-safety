import Approx.Window
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Exponential accuracy in the square of the interaction order divided by n

Zero the first m positive counts, bound the resulting polynomial by a
binomial coefficient, and damp the larger counts with a geometric window.
-/

noncomputable section
open Finset
namespace ConvexReports.Approx
open Chain

variable {n t m r : ℕ}

def root : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m+1, t => root m t * ((m+1:ℝ) - t) / (m+1:ℝ)

theorem root_zero (m : ℕ) : root m 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [root,ih,Nat.cast_zero,sub_zero,one_mul,div_self (by positivity)]

theorem root_abs (m t : ℕ) : |root m (t+1)| = (t.choose m:ℝ) := by
  induction m with
  | zero => simp [root]
  | succ m ih =>
    rw [root,abs_div,abs_mul,ih,abs_of_pos (show (0:ℝ) < m+1 by positivity),div_eq_iff (by positivity)]
    push_cast
    by_cases hm : m ≤ t
    · have h : (m:ℝ) ≤ t := by exact_mod_cast hm
      rw [abs_of_nonpos (by linarith : (m:ℝ)+1-(t+1) ≤ 0)]
      have he := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_succ_right_eq t m)
      push_cast [hm] at he
      linarith
    simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hm),Nat.choose_eq_zero_of_lt (show t < m+1 by omega)]

/-- A binomial estimate in a form that keeps the zero case in the formula. -/
theorem choose_bound (t m : ℕ) : (t.choose m:ℝ) * (m:ℝ)^m ≤ (3*(t:ℝ))^m := by
  have he : (m:ℝ)^m / (m.factorial:ℝ) ≤ 3^m := by
    refine (Real.pow_div_factorial_le_exp m (by positivity) m).trans ?_
    simpa only [← Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le m
  calc
    _ ≤ ((t:ℝ)^m / m.factorial) * (m:ℝ)^m := mul_le_mul_of_nonneg_right
      (Nat.choose_le_pow_div m t) (by positivity)
    _ = ((m:ℝ)^m / m.factorial) * (t:ℝ)^m := by ring
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right he (by positivity)

def pulse (n m r t : ℕ) : ℝ := root m t * window n m r t ^ m

theorem pulse_small (hn : 0 < n) (hm : 0 < m) (hr : n ≤ 4^r*m)
    (ht : t ≤ n) (ht' : 0 < t) : |pulse n m r t| ≤ (1/2:ℝ)^m := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht'.ne'
  rw [pulse,abs_mul,root_abs,abs_pow]
  by_cases h : u < m
  · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_mul]; positivity
  have he := (window_bound hn hr ht).2.2 (by omega)
  have hb : 3 * (u:ℝ) * |window n m r (u+1)| ≤ 1/2 * m := by
    push_cast at he
    linarith [abs_nonneg (window n m r (u+1))]
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)^m by positivity)
  rw [mul_right_comm (u.choose m:ℝ)]
  refine (mul_le_mul_of_nonneg_right (choose_bound u m) (by positivity)).trans ?_
  rw [← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb _

variable {X : Type*} [DecidableEq X] [Fintype X]

theorem root_degree (s : Finset X) (m : ℕ) : low m (fun y => root m #(s ∩ y)) := by
  induction m with
  | zero => exact low.const _
  | succ m ih =>
    simp only [root,div_eq_inv_mul]
    exact (ih.mul ((low.const _).sub (low.hits s))).scale _

def radiusDegree (m r : ℕ) := (m+(8*2^r)*m)*2

def rejectMiss (m r : ℕ) (s y : Finset X) := -(pulse (Fintype.card X) m r #(s ∩ y))^2

theorem discrete_degree (s : Finset X) (m r : ℕ) : low (radiusDegree m r) (rejectMiss m r s) := by
  unfold rejectMiss pulse radiusDegree
  simpa only [neg_one_mul] using
    (((root_degree s m).mul ((window_degree s (Fintype.card X) m r).pow m)).pow 2).scale (-1)

omit [Fintype X] in
theorem pulse_error (hn : 0 < n) (hm : 0 < m) (hr : n ≤ 4^r*m) (s y : Finset X)
    (ht : #(s ∩ y) ≤ n) :
    0 ≤ missed y s - (-(pulse n m r #(s ∩ y))^2) ∧
      missed y s - (-(pulse n m r #(s ∩ y))^2) ≤ (1/4:ℝ)^m := by
  by_cases hd : Disjoint s y
  · simp [missed,hd,pulse,disjoint_iff_inter_eq_empty.mp hd,window_zero,root_zero]
  have hp : 0 < #(s ∩ y) := card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr hd))
  have he := pulse_small hn hm hr ht hp
  simp only [missed,if_neg hd,zero_sub,neg_neg]
  refine ⟨sq_nonneg _,?_⟩
  have h := pow_le_pow_left₀ (abs_nonneg _) he 2
  rwa [sq_abs,pow_right_comm,show (1/2:ℝ)^2 = 1/4 by norm_num] at h

theorem discrete_error [Nonempty X] (hm : 0 < m) (hr : Fintype.card X ≤ 4^r*m) (s y : Finset X) :
    0 ≤ missed y s - rejectMiss m r s y ∧ missed y s - rejectMiss m r s y ≤ (1/4:ℝ)^m :=
  pulse_error Fintype.card_pos hm hr s y (card_le_univ _)

/-- At budget 4^(-m) choose r least with n ≤ 4^r m; the required interaction
order is at most 34√(nm) for 1 ≤ m ≤ n. -/
theorem discrete [Nonempty X] {ε : ℝ} (hε : 0 ≤ ε) (hm : 0 < m)
    (hr : Fintype.card X ≤ 4^r*m) (he : (1/4:ℝ)^m ≤ ε) :
    dim (MRR X) hε ≤ orders (Fintype.card X) (radiusDegree m r) := by
  refine estimate hε (rejectMiss m r) (fun s => discrete_degree s m r)
    (fun i => reciprocal i * ε) (fun _ => 0) (fun i => mul_nonneg (pos _).le hε)
    (fun _ => le_rfl) (by simp [reciprocal]) (fun s y => ?_)
  obtain ⟨hl,hu⟩ := discrete_error hm hr s y
  constructor
  · rw [← sub_mul]; exact mul_le_mul_of_nonneg_left (hu.trans he) (drop_pos _).le
  · rw [sub_self]; exact mul_nonpos_of_nonneg_of_nonpos (drop_pos _).le
      (sub_nonpos.mpr (sub_nonneg.mp hl))

end ConvexReports.Approx
