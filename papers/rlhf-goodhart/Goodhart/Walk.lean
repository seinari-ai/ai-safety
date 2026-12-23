import Goodhart.BestOf

/-! A finite-sample method-of-types argument for noisy comparisons. Split the sample into
halves and reverse the test on the second half. Matching vote margins contribute their entire
geometric mean to the testing error, including arbitrary placements of erasures. -/

noncomputable section
namespace Goodhart
open Finset Real

abbrev Word (n : ℕ) := Fin n → Reply

namespace Walk
variable {n : ℕ} (c σ : Rate)

def likelihood (t : Bool) (w : Word n) := ∏ i, (signal c σ).law t (w i)

lemma nonneg (t : Bool) (w : Word n) : 0 ≤ likelihood c σ t w :=
  prod_nonneg fun _ _ => ((signal c σ).prob t).1 _

lemma sum_cons (f : Word (n+1) → ℝ) :
    ∑ w, f w = ∑ y, ∑ w : Word n, f (Fin.cons y w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Reply)), Fintype.sum_prod_type]
  rfl

lemma likelihood_cons (t : Bool) (y : Reply) (w : Word n) :
    likelihood c σ t (Fin.cons y w) = (signal c σ).law t y * likelihood c σ t w := by
  simp [likelihood, Fin.prod_univ_succ]

lemma mass (t : Bool) (n : ℕ) : (∑ w : Word n, likelihood c σ t w) = 1 := by
  induction n with
  | zero => simp [likelihood]
  | succ n ih =>
    rw [sum_cons]
    simp only [likelihood_cons, ← mul_sum, ih, mul_one, ((signal c σ).prob t).2]

/-- Exact finite sum of terminal values. The same transcript may be used for any terminal menu. -/
theorem expand (F : Menu Bool) (n m : ℕ) (x y : ℝ) :
    V F c σ (m+n) x y = ∑ w : Word n,
      V F c σ m (x * likelihood c σ true w) (y * likelihood c σ false w) := by
  induction n generalizing x y with
  | zero => simp [likelihood]
  | succ n ih =>
    rw [Nat.add_succ, V, Channel.passive_succ, sum_cons]
    apply sum_congr rfl
    intro a _
    rw [← vec_eta ((signal c σ).update (vec x y) a)]
    change V F c σ (m+n) (x * (signal c σ).law true a) (y * (signal c σ).law false a) = _
    simp only [ih, likelihood_cons, mul_assoc]

/-- Weighted binary Bayes error. -/
def risk (n : ℕ) (x y : ℝ) := x + y - V guess c σ n x y

lemma split_risk (n m : ℕ) (x y : ℝ) :
    risk c σ (m+n) x y = ∑ w : Word n,
      risk c σ m (x * likelihood c σ true w) (y * likelihood c σ false w) := by
  simp only [risk, expand c σ guess n m x y, sum_sub_distrib, sum_add_distrib, ← mul_sum, mass, mul_one]

lemma zero (x y : ℝ) : risk c σ 0 x y = min x y := by
  rw [risk, V_zero, guess_value, ← min_add_max x y, add_sub_cancel_right]

lemma swap (n : ℕ) (x y : ℝ) : risk c σ n x y = risk c σ n y x := by
  have h (k : ℕ) (u v : ℝ) : V guess c σ k u v = V guess c σ k v u := by
    induction k generalizing u v with
    | zero => rw [V_zero,V_zero,guess_value,guess_value,max_comm]
    | succ k ih =>
      rw [V_step,V_step,ih u v,ih ((1-σ.val)*u) (σ.val*v),ih (σ.val*u) ((1-σ.val)*v)]
      ring
  rw [risk, risk, h n x, add_comm x]

lemma sum_min (n : ℕ) (x y : ℝ) : risk c σ n x y =
    ∑ w : Word n, min (x * likelihood c σ true w) (y * likelihood c σ false w) := by
  simpa only [Nat.zero_add, zero] using split_risk c σ n 0 x y

lemma error_eq (n : ℕ) : 1 - accuracy c σ n = (1/2) * risk c σ n 1 1 := by
  unfold accuracy optimum risk
  have h := V_scale guess c σ n 1 1 (by norm_num : (0:ℝ) ≤ 1/2)
  rw [mul_one] at h
  rw [h]; ring

def root (w : Word n) := √(likelihood c σ true w * likelihood c σ false w)

def affinity := 1-c.val + 2*c.val*√(σ.val * (1-σ.val))

lemma root_cons (y : Reply) (w : Word n) : root c σ (Fin.cons y w) =
    √((signal c σ).law true y * (signal c σ).law false y) * root c σ w := by
  rw [root, root, likelihood_cons, likelihood_cons, mul_mul_mul_comm,
    sqrt_mul (mul_nonneg (((signal c σ).prob _).1 _) (((signal c σ).prob _).1 _))]

lemma affinity_one :
    (∑ y, √((signal c σ).law true y * (signal c σ).law false y)) = affinity c σ := by
  have hm := sub_nonneg.mpr c.property.2
  have h (u v : ℝ) : √(c.val * u * (c.val * v)) = c.val * √(u*v) := by
    rw [mul_mul_mul_comm, sqrt_mul (mul_nonneg c.property.1 c.property.1), sqrt_mul_self c.property.1]
  simp only [Fintype.sum_option, Fintype.sum_bool, signal, tri, vec_true, vec_false,
    sqrt_mul_self hm, h, mul_comm (1-σ.val) σ.val, affinity]
  ring

lemma root_mass (n : ℕ) : (∑ w : Word n, root c σ w) = affinity c σ ^ n := by
  induction n with
  | zero => simp [root,likelihood]
  | succ n ih =>
    rw [sum_cons]
    simp only [root_cons, ← mul_sum, ih, ← sum_mul, affinity_one, pow_succ']

lemma upper (n : ℕ) : risk c σ n 1 1 ≤ affinity c σ ^ n := by
  rw [sum_min, ← root_mass]
  apply sum_le_sum
  intro w _
  have hx := nonneg c σ true w
  have hy := nonneg c σ false w
  rw [one_mul,one_mul,root,le_sqrt (le_min hx hy) (mul_nonneg hx hy), sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hx hy) hx

/-- Vote margin plus n. -/
def points : Reply → ℕ
  | none => 1
  | some true => 2
  | some false => 0

def total (w : Word n) := ∑ i, points (w i)

lemma total_bound (w : Word n) : total w < 2*n+1 := by
  have h : total w ≤ ∑ _i : Fin n, 2 := by
    apply sum_le_sum
    intro i _; rcases w i with (_|(_|_)) <;> decide
  simpa [Nat.mul_comm] using Nat.lt_succ_of_le h

lemma ratio (hs : 0 < σ.val) (w : Word n) :
    let t := (1-σ.val)/σ.val
    likelihood c σ true w * t^n = likelihood c σ false w * t^(total w) := by
  intro t
  have hu (a : Reply) : (signal c σ).law true a * t = (signal c σ).law false a * t^(points a) := by
    rcases a with (_|(_|_)) <;> simp only [points,signal,tri,vec_true,vec_false,t] <;> field_simp
  have h := prod_congr (s₁ := univ) rfl fun i _ => hu (w i)
  simpa [prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, likelihood, total] using h

lemma match_eq (hs : 0 < σ.val) (ht : σ.val < 1) (w v : Word n) (he : total w = total v) :
    min (likelihood c σ false w * likelihood c σ true v)
      (likelihood c σ true w * likelihood c σ false v) = root c σ w * root c σ v := by
  have hw := ratio c σ hs w
  have hv := ratio c σ hs v
  dsimp only at hw hv
  rw [he] at hw
  have h : likelihood c σ false w * likelihood c σ true v =
      likelihood c σ true w * likelihood c σ false v := by
    apply mul_right_cancel₀ (pow_pos (div_pos (sub_pos.mpr ht) hs) n).ne'
    rw [mul_assoc, hv, mul_comm (likelihood c σ true w), mul_assoc _ (likelihood c σ true w), hw]
    ring
  have hp := mul_nonneg (nonneg c σ true w) (nonneg c σ false w)
  rw [h, min_self, root, root, ← sqrt_mul hp]
  rw [mul_comm (likelihood c σ true v) (likelihood c σ false v),
    mul_mul_mul_comm (likelihood c σ true w) (likelihood c σ false w), h,
    sqrt_mul_self (mul_nonneg (nonneg c σ true w) (nonneg c σ false v))]

/-- An exact lower certificate at even sample counts, from matching vote margins. -/
theorem even_lower (hs : 0 < σ.val) (ht : σ.val < 1) (n : ℕ) :
    affinity c σ ^ (2*n) ≤ (2*(n:ℝ)+1) * risk c σ (2*n) 1 1 := by
  let H := range (2*n+1)
  let W := (univ : Finset (Word n))
  let B := fun i => ∑ w ∈ W with total w = i, root c σ w
  have fib : ∀ w ∈ W, total w ∈ H := fun w _ => mem_range.mpr (total_bound w)
  have hb : ∑ i ∈ H, B i = affinity c σ ^ n :=
    (sum_fiberwise_of_maps_to fib _).trans (root_mass c σ n)
  have hcs := sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℝ)) B
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, H, card_range, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat,Nat.cast_one] at hcs
  rw [mul_comm 2 n, pow_mul, ← hb, mul_comm n 2] -- use the same halves at both ends
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  conv_rhs => rw [two_mul n, split_risk]
  let f := fun w : Word n => risk c σ n (1 * likelihood c σ true w) (1 * likelihood c σ false w)
  change (∑ i ∈ H, B i ^ 2) ≤ ∑ w ∈ W, f w
  rw [← sum_fiberwise_of_maps_to fib f]
  apply sum_le_sum
  intro i _
  rw [sq, show B i = ∑ w ∈ W with total w = i, root c σ w from rfl, sum_mul]
  apply sum_le_sum
  intro w hw
  rw [mul_sum, show f w = risk c σ n (likelihood c σ false w) (likelihood c σ true w) by
    simp only [f, one_mul]; exact swap _ _ _ _ _, sum_min]
  apply le_trans (le_of_eq _) (sum_le_sum_of_subset_of_nonneg (filter_subset (total · = i) W) ?_)
  · exact sum_congr rfl fun v hv => (match_eq c σ hs ht w v
      ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm)).symm
  · intro v _ _
    exact le_min (mul_nonneg (nonneg _ _ _ _) (nonneg _ _ _ _)) (mul_nonneg (nonneg _ _ _ _) (nonneg _ _ _ _))

end Walk
end Goodhart
