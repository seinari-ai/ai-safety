import Approx.MissFactor

/-!
# Uniform cost across prefix lengths

A prefix of length j in the band L/8^(p+1) < j ≤ L/8^p uses at most
m+3p integer zeros. At j zeros the approximation is exact. Relative to
the largest prefix, the factor base grows with p but its exponent falls
at least as fast as 2^(-p).
-/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.Local

variable {n L j p q m w b r : ℕ}

theorem band (hj : 0 < j) (hL : j ≤ L) :
    ∃ p : ℕ, 8^p*j ≤ L ∧ L < 8^(p+1)*j := by
  have h := Nat.pow_log_le_self 8 (Nat.div_pos hL hj).ne'
  exact ⟨_,(Nat.le_div_iff_mul_le hj).mp h,(Nat.div_lt_iff_lt_mul hj).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 8) _)⟩

theorem scales (hq : 0 < q) (h : q ≤ j) :
    ∃ r : ℕ, j ≤ 4^r*q ∧ (∀ i, i < r → 4^i*q < j) ∧ 4^r*q ≤ 4*j := by
  have he : ∃ r : ℕ, j ≤ 4^r*q := ⟨j, Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) j).trans (Nat.le_mul_of_pos_right _ hq))⟩
  have hl (i : ℕ) (hi : i < Nat.find he) := lt_of_not_ge (Nat.find_min he hi)
  refine ⟨_,Nat.find_spec he,hl,?_⟩
  cases hh : Nat.find he with
  | zero => simp only [pow_zero,one_mul]; omega
  | succ r =>
    have ha : 4^r*q < j := hl r (by omega)
    rw [pow_succ',mul_assoc]; exact Nat.mul_le_mul_left 4 ha.le

theorem bill_bound (hm : 0 < m) (hw : L*m ≤ w^2) (hp : 8^p*j ≤ L)
    (hq : q ≤ m+3*p) (hr : 4^r*q ≤ 4*j) : 2^p * (2^r*q) ≤ 4*w := by
  have hu : q ≤ 3*m*2^p := calc
    _ ≤ m+3*p := hq
    _ ≤ 3*m*(p+1) := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  calc
    _ = 4^p*(4^r*q)*q := by
      simp only [mul_pow,← pow_right_comm (2:ℕ) 2,show (2:ℕ)^2 = 4 by decide,pow_two q]; ring
    _ ≤ 4^p*(4*j)*(3*m*2^p) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hu
    _ = 12*(8^p*j)*m := by rw [show (8:ℕ)^p = 4^p*2^p by rw [← mul_pow]; norm_num]; ring
    _ ≤ 12*L*m := by gcongr
    _ ≤ _ := by nlinarith

def budget (b w : ℕ) : ℝ := 2^(72*(b+8)*w)

theorem charge (b : ℕ) (h : 2^p * (2^r*q) ≤ 4*w) :
    (base (2^b*8^(p+1)))^(18*2^r*q) ≤ budget b w := by
  have hl : base (2^b*8^(p+1)) ≤ (2:ℝ)^(b+8+3*p) := by
    unfold base; push_cast
    rw [pow_add (2:ℝ) (b+8),pow_add (2:ℝ) b,pow_mul,pow_succ (8:ℝ)]
    norm_num
    linarith [show (0:ℝ) ≤ 2^b * 8^p by positivity]
  have he : b+8+3*p ≤ (b+8)*2^p := by
    exact le_trans (b := (b+8)*(p+1)) (by nlinarith) (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
  apply (pow_le_pow_left₀ (by unfold base; positivity) hl _).trans
  unfold budget; rw [← pow_mul]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  calc
    _ ≤ (b+8)*2^p * (18*2^r*q) := Nat.mul_le_mul_right _ he
    _ = 18*(b+8)*(2^p*(2^r*q)) := by ring
    _ ≤ 18*(b+8)*(4*w) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem priced (hj : 0 < j) (hL : j ≤ L) (hn : n ≤ 2^b*L)
    (hm : 0 < m) (hw : L*m ≤ w^2) :
    ∃ C q r p : ℕ, 0 < C ∧ n ≤ C*j ∧ 0 < q ∧ j ≤ 4^r*q ∧
      (∀ i, i < r → 4^i*q < j) ∧ (base C)^(18*2^r*q) ≤ budget b w ∧
      L < 8^(p+1)*j ∧ (q = j ∨ q = m+3*p) := by
  obtain ⟨p,hp,hl⟩ := band hj hL
  let q := min j (m+3*p)
  have hq : 0 < q := lt_min hj (by omega)
  obtain ⟨r,hr,hs,ha⟩ := scales hq (min_le_left ..)
  refine ⟨2^b*8^(p+1),q,r,p,by positivity,?_,hq,hr,hs,
    charge b (bill_bound hm hw hp (min_le_right ..) ha),hl,?_⟩
  · rw [mul_assoc]; exact hn.trans (Nat.mul_le_mul_left _ hl.le)
  exact min_choice _ _

end ConvexReports.Approx.Local
