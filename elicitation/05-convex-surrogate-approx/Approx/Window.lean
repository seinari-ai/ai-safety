import Approx.MRR

/-!
# Filters at geometric scales

At scale m the filter is one at zero, has absolute value ≤ 1 throughout,
and drops below 1/3 on [m,n]. Combine scales m,4m,16m,... . Four copies
at each scale leave enough slack to absorb a polynomial with m exact zeros.
-/

noncomputable section
open Finset
namespace ConvexReports.Approx

variable {n m t r : ℕ}

theorem wave_bound (r : ℕ) {x y : ℝ} (hy : 1 ≤ y) (hx : |x| ≤ y) :
    1 ≤ wave r y ∧ |wave r x| ≤ wave r y := by
  induction r with
  | zero => exact ⟨hy,hx⟩
  | succ r ih =>
    rw [wave,wave]
    have h := pow_le_pow_left₀ (abs_nonneg _) ih.2 2
    rw [sq_abs] at h
    have h' : 1 ≤ 2 * wave r y ^ 2 - 1 := by nlinarith [ih.1]
    refine ⟨h',abs_le.mpr ⟨?_,?_⟩⟩
    · nlinarith [sq_nonneg (wave r x)]
    · linarith

def shift (n m t : ℕ) : ℝ := 1 + 2/(n:ℝ)*m - 2/(n:ℝ)*t

def tile (n m r t : ℕ) : ℝ := wave r (shift n m t) / wave r (shift n m 0)

theorem shift_zero (n m : ℕ) : 1 ≤ shift n m 0 := by
  simp only [shift,Nat.cast_zero,mul_zero,sub_zero,le_add_iff_nonneg_right]; positivity

theorem shift_lo (hn : 0 < n) (m : ℕ) (ht : t ≤ n) : -1 ≤ shift n m t := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ n by exact_mod_cast ht)
    (show (0:ℝ) ≤ 2/n by positivity)
  rw [div_mul_cancel₀ _ h.ne'] at hh
  unfold shift; linarith [show (0:ℝ) ≤ 2/n*m by positivity]

theorem base_wave (n m r : ℕ) : 1 ≤ wave r (shift n m 0) := by
  have h := shift_zero n m
  exact (wave_bound r h (abs_of_pos (zero_lt_one.trans_le h)).le).1

theorem tile_zero (n m r : ℕ) : tile n m r 0 = 1 :=
  div_self (zero_lt_one.trans_le (base_wave n m r)).ne'

theorem tile_all (hn : 0 < n) (r m : ℕ) (ht : t ≤ n) : |tile n m r t| ≤ 1 := by
  have h := shift_zero n m
  have he : |shift n m t| ≤ shift n m 0 := by
    apply abs_le.mpr
    refine ⟨(neg_le_neg h).trans (shift_lo hn m ht),?_⟩
    simp only [shift,Nat.cast_zero,mul_zero,sub_zero,sub_le_self_iff]
    positivity
  have hp := zero_lt_one.trans_le (base_wave n m r)
  rw [tile,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact (wave_bound _ h he).2

theorem tile_end (hn : 0 < n) (hr : n ≤ 4^r*m) (ht : t ≤ n) (hm : m ≤ t) :
    |tile n m r t| ≤ 1/3 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hb : 3 ≤ wave r (shift n m 0) := by
    simp only [shift,Nat.cast_zero,mul_zero,sub_zero]
    refine le_trans ?_ (outside r)
    have hc : (n:ℝ) ≤ 4^r*m := by exact_mod_cast hr
    rw [div_mul_eq_mul_div,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ hp]
    linarith
  have ha : shift n m t ≤ 1 := by
    unfold shift
    linarith [mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ t by exact_mod_cast hm)
      (show (0:ℝ) ≤ 2/n by positivity)]
  have hv := abs_le.mpr (inside r (shift_lo hn m ht) ha)
  rw [tile,abs_div,abs_of_pos (show 0 < wave r (shift n m 0) by linarith)]
  exact div_le_div₀ (by norm_num) hv (by norm_num) hb

def window (n m : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | r+1, t => (tile n m (r+1) t)^4 * window n (4*m) r t

theorem window_zero (n m r : ℕ) : window n m r 0 = 1 := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih => simp [window,ih,tile_zero]

theorem window_bound (hn : 0 < n) (hr : n ≤ 4^r*m) (ht : t ≤ n) :
    |window n m r t| ≤ 1 ∧ |window n m r t| * t ≤ m ∧
      (m < t → |window n m r t| * t ≤ (m:ℝ)/6) := by
  induction r generalizing m with
  | zero =>
    simp only [pow_zero,one_mul] at hr
    have hle := ht.trans hr
    simp [window,hle,not_lt.mpr hle]
  | succ r ih =>
    obtain ⟨hu,hb,_⟩ := ih (m := 4*m) (by rwa [pow_succ,mul_assoc] at hr)
    rw [window,abs_mul,abs_pow]
    have h₁ := mul_le_one₀ (pow_le_one₀ (n := 4) (abs_nonneg _) (tile_all hn (r+1) m ht))
      (abs_nonneg _) hu
    refine ⟨h₁,?_⟩
    rcases le_or_gt t m with h|h
    · exact ⟨(mul_le_of_le_one_left (by positivity) h₁).trans (by exact_mod_cast h),
        fun hn => (h.not_gt hn).elim⟩
    have hh := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (tile_end hn hr ht h.le) 4)
      hb (by positivity) (by norm_num)
    push_cast at hh
    rw [mul_assoc]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) m],fun _ => by linarith⟩

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem low.pow {k : ℕ} {f : Finset X → ℝ} (hf : low k f) (a : ℕ) :
    low (k*a) (fun y => (f y)^a) := by
  induction a with
  | zero => simp only [pow_zero]; exact low.const _
  | succ a ih => simp only [pow_succ,mul_add,mul_one]; exact ih.mul hf

theorem tile_degree (s : Finset X) (n m r : ℕ) :
    low (2^r) (fun y => tile n m r #(s ∩ y)) := by
  have h : low (2^r) (fun y => wave r (shift n m #(s ∩ y))) := by
    induction r with
    | zero =>
      rw [pow_zero]
      exact (low.const _).sub ((low.hits s).scale _)
    | succ r ih =>
      rw [pow_succ,mul_two]
      simp only [wave,pow_two]
      exact ((ih.mul ih).scale 2).sub (low.const 1)
  simp only [tile,div_eq_inv_mul]
  exact h.scale _

theorem window_degree (s : Finset X) (n m r : ℕ) :
    low (8*2^r) (fun y => window n m r #(s ∩ y)) := by
  induction r generalizing m with
  | zero => exact low.const _
  | succ r ih =>
    rw [show (8:ℕ)*2^(r+1) = 2^(r+1)*4 + 8*2^r by rw [pow_succ]; ring]
    exact ((tile_degree s n m _).pow 4).mul (ih _)

end ConvexReports.Approx
