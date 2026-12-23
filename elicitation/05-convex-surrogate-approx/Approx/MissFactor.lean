import Approx.Factor
import Approx.APTensor
import Approx.Discrete
import Approx.Entropy

/-!
# Factor cost of a discrete miss filter

Use a local count range j even when the relevance alphabet has n bits.
Each doubling of the wave squares the cost up to a constant. For the
integer zeros, keep the factorial denominator before bounding the product.
-/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.Local
open JL Entropy

variable {X : Type*} [Fintype X] [DecidableEq X] {j m r C : ℕ} {b : ℝ}

def count (s : Small X j) (y : Finset X) := #(s.val ∩ y)

theorem count_factor : Factor (Fintype.card X:ℝ) (fun (s : Small X j) y => (count s y:ℝ)) := by
  have h (s : Finset X) : sq (AP.flag s) ≤ Fintype.card X := by
    rw [show sq (AP.flag s) = dot (AP.flag s) (AP.flag s) by simp [dot,sq,pow_two],
      AP.flag_dot,inter_self]; exact_mod_cast card_le_univ s
  exact ⟨X,inferInstance,fun s => AP.flag s.val,AP.flag,fun s => h _,h,
    fun s y => (AP.flag_dot s.val y).symm⟩

theorem zeros (m : ℕ) : Factor ((Fintype.card X + m).choose m:ℝ)
    (fun (s : Small X j) y => root m (count s y)) := by
  induction m with
  | zero => simp only [root,Nat.choose_zero_right,Nat.cast_one]; exact Factor.const _ zero_le_one
  | succ m ih =>
    have hh := (ih.mul ((Factor.const (m+1:ℝ) (by positivity)).sub count_factor)).scale
      (m+1:ℝ)⁻¹ (by positivity)
    have he : (m+1:ℝ)⁻¹ * (((Fintype.card X+m).choose m:ℝ) * (m+1+Fintype.card X:ℝ)) =
        ((Fintype.card X+(m+1)).choose (m+1):ℝ) := by
      have hz := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.add_one_mul_choose_eq (Fintype.card X+m) m)
      push_cast at hz
      rw [inv_mul_eq_div,div_eq_iff (by positivity),← Nat.add_assoc]
      linarith
    rw [he] at hh
    simpa only [root,div_eq_inv_mul] using hh

/-- Keep the constant 3 outside the wave recursion, so the bound squares
without paying another constant per level. -/
theorem wave_cost {A Y : Type*} {M : A → Y → ℝ} (h : Factor (b/3) M) (hb : 3 ≤ b) (r : ℕ) :
    Factor (b^(2^r)/3) (fun a y => wave r (M a y)) := by
  induction r with
  | zero => simpa [wave] using h
  | succ r ih =>
    refine (((ih.pow 2).scale 2 (by norm_num)).sub (Factor.const 1 zero_le_one)).mono ?_
    rw [Nat.pow_succ 2 r,pow_mul]
    have hu := hb.trans (le_self_pow₀ (by linarith : 1 ≤ b) (by positivity : 2^r ≠ (0:ℕ)))
    nlinarith

def base (C : ℕ) := 24*(C:ℝ)

theorem tile_cost (hj : 0 < j) (hc : 0 < C) (hn : Fintype.card X ≤ C*j) (hm : m ≤ j) (r : ℕ) :
    Factor ((base C)^(2^r)) (fun (s : Small X j) y => tile j m r (count s y)) := by
  have hj' : (0:ℝ) < j := by positivity
  have hc' : (1:ℝ) ≤ C := by exact_mod_cast hc
  have hb : 3 ≤ base C := by unfold base; linarith
  have h : Factor (base C/3) (fun (s : Small X j) y => shift j m (count s y)) := by
    refine ((Factor.const (1 + 2/(j:ℝ)*m) (by positivity)).sub
      (count_factor.scale (2/(j:ℝ)) (by positivity))).mono ?_
    have hl : (2/(j:ℝ))*m ≤ 2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hj']; gcongr
    have hu : (2/(j:ℝ))*Fintype.card X ≤ 2*C := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hj',mul_assoc]; gcongr; exact_mod_cast hn
    unfold base; linarith
  have hp := base_wave j m r
  simp only [tile,div_eq_inv_mul]
  refine ((wave_cost h hb r).scale _ (inv_nonneg.mpr (by linarith))).mono ?_
  have hw : 0 ≤ (base C)^(2^r) := pow_nonneg (by linarith) _
  exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hp)).trans (by linarith)

theorem bank (hj : 0 < j) (hc : 0 < C) (hn : Fintype.card X ≤ C*j)
    (hs : ∀ i, i < r → 4^i*m < j) : Factor ((base C)^(8*2^r))
    (fun (s : Small X j) y => window j m r (count s y)) := by
  induction r generalizing m with
  | zero =>
    simp only [window]
    refine (Factor.const 1 zero_le_one).mono (one_le_pow₀ ?_)
    unfold base; linarith [show (1:ℝ) ≤ C by exact_mod_cast hc]
  | succ r ih =>
    have hm : m ≤ j := by simpa using (hs 0 (by omega)).le
    have hh := ih (m := 4*m) (fun i hi => by simpa only [pow_succ,mul_assoc] using hs (i+1) (by omega))
    rw [show (8:ℕ)*2^(r+1) = 2^(r+1)*4+8*2^r by rw [pow_succ]; ring,pow_add,pow_mul]
    exact ((tile_cost hj hc hn hm (r+1)).pow 4).mul hh

theorem zeros_bound (hm : 0 < m) (hc : 0 < C) {n : ℕ}
    (hn : n ≤ C*j) (hr : j ≤ 4^r*m) :
    ((n+m).choose m:ℝ) ≤ (base C)^(2^r*m) := by
  have hp : n+m ≤ (C*4^r+1)*m := by
    rw [add_mul,one_mul,mul_assoc]; exact Nat.add_le_add_right (hn.trans (Nat.mul_le_mul_left C hr)) _
  have he : 3*((n:ℝ)+m) ≤ (base C)^(2^r)*m := by
    have ha : 3*(C*4^r+1) ≤ (24*C)^(2^r) := by
      have hb : 1 ≤ C*4^r := by exact Nat.succ_le_of_lt (by positivity)
      calc
        _ ≤ 6*C*4^r := by nlinarith
        _ ≤ (6*C)^(2^r)*4^(2^r) := Nat.mul_le_mul (Nat.le_self_pow (by positivity) _)
          (Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le)
        _ = _ := by rw [← mul_pow]; congr 1; ring
    have hx : 3*(n+m) ≤ (24*C)^(2^r)*m := by
      apply (Nat.mul_le_mul_left 3 hp).trans; rw [← mul_assoc]; exact Nat.mul_le_mul_right m ha
    unfold base; exact_mod_cast hx
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)^m by positivity)
  rw [pow_mul,← mul_pow]
  refine (choose_bound _ _).trans ?_
  push_cast; exact pow_le_pow_left₀ (by positivity) he _

def mask (j m r : ℕ) (s : Small X j) (y : Finset X) := -(pulse j m r (count s y))^2

theorem mask_cost (hj : 0 < j) (hc : 0 < C) (hn : Fintype.card X ≤ C*j)
    (hm : 0 < m) (hr : j ≤ 4^r*m) (hs : ∀ i, i < r → 4^i*m < j) :
    Factor ((base C)^(18*2^r*m)) (mask (X := X) j m r) := by
  have he := (zeros (X := X) (j := j) m).mono (zeros_bound hm hc hn hr)
  have hh := ((he.mul ((bank hj hc hn hs).pow m)).pow 2).neg
  rwa [← pow_mul,← pow_add,← pow_mul,show (2^r*m+8*2^r*m)*2 = 18*2^r*m by ring] at hh

end ConvexReports.Approx.Local
