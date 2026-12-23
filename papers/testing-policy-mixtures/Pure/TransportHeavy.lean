import Pure.TransportCrossingPrefix
import Pure.TransportLight

/-! Heavy bins cost a single signed VC estimate. The final exposure may
inspect all retained slot clocks as well as all reference counts. -/
namespace TransportGame.Pool.Crossing
open Finset Real Threshold
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] {n k : ℕ}
  {p s T t : ℝ} {q : D → Fin k → ℝ} {V : D → ℕ}

def charge (p : ℝ) (V : D → ℕ) (A : D → U → ℕ → ℝ) (x : D → U) (N : D → ℕ) :=
  ∑ i, if p*V i ≤ 1 then 0 else clockArea (N i) (V i) p - A i (x i) (N i)

def arr (p : ℝ) (V : D → ℕ) (i : D) (x : Sample n k) := realized p (V i) x

theorem heavy_mgf {η : ℝ} (hη : |η| ≤ 1) (hp : p ∈ Set.Icc (0:ℝ) 1) (hv : ∀ i j, q i j ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i, Slots.rate (q i) = p*V i+1/2) (hs : 0 ≤ s) (budget : ∑ i, p*V i ≤ T)
    (ht : 0 ≤ t) (hu : t ≤ 1/16) (P : G → D → ℝ) (m : (D → Sample n k) → G → ℝ)
    (unbiased : ∀ i x, avg (law p (q i) n) (fun u => realized p (V i) u (slot s P (m x) i)) =
      clockArea (slot s P (m x) i) (V i) p) :
    avg (joint (fun i => law p (q i) n)) (fun x => exp (t*(η*charge p V (arr p V) x (slot s P (m x)) -
      4920*√(Fintype.card G+2:ℝ)*√T))) ≤ exp (64*T*t^2) := by
  let Q := fun i => law p (q i) n
  let W := fun i g => P g i
  let F (i : D) (x : Sample n k) (u : ℝ) := if p*V i ≤ 1 then 0 else -realized p (V i) x ⌊s*u⌋₊
  let b := fun i (x y : Sample n k) => if p*V i ≤ 1 then 0 else 2*(completed p x-completed p y)
  let r := fun i (x y : Sample n k) => |b i x y|
  let C := fun i => 64*(p*V i)*t^2
  have vp (i : D) : Q i ∈ stdSimplex ℝ _ := law_mem hp (hv i)
  have pp := hp.1
  have prof (i : D) : Profile (F i) (b i) := by
    by_cases h : p*V i ≤ 1
    · simp only [F,b,h,if_true]; intro x y; exact ⟨0,fun _ => 0,monotone_const,fun _ => ⟨le_rfl,zero_le_one⟩,by simp⟩
    · simp only [F,b,h,if_false,realized]
      exact hinge_profile (completed p) (fun u => p*⌊s*u⌋₊) (fun _ _ l => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_left l hs))) pp) _
  have bd (i : D) (x y : Sample n k) (u : ℝ) : |F i x u-F i y u| ≤ r i x y := by
    unfold F r b; split
    · simp
    · rw [neg_sub_neg,abs_sub_comm,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; exact across ..
  have mom (i : D) : avg (Q i) (fun x => avg (Q i) (fun y => cosh (t*r i x y))) ≤ exp (C i) := by
    by_cases h : p*V i ≤ 1
    · simp only [r,b,h,if_true,abs_zero,mul_zero,cosh_zero,avg_const (vp i)]; exact one_le_exp_iff.mpr (by unfold C; positivity)
    · simp only [r,b,h,if_false,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),← mul_assoc]
      refine (clock_even hp (hv i) (show |t*2| ≤ 1/8 by rw [abs_of_nonneg (by positivity)]; linarith)).trans ?_
      rw [exp_le_exp,hr]; unfold C; nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h) (sq_nonneg t),sq_nonneg t]
  have size : diameter Q b ≤ 144*T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left budget (show (0:ℝ) ≤ 144 by norm_num))
    rw [diameter,mul_sum]; refine sum_le_sum fun i _ => ?_
    by_cases h : p*V i ≤ 1
    · simp only [b,h,if_true,zero_pow (by decide : 2 ≠ 0),avg_const (vp i)]; positivity
    · simp only [b,h,if_false,mul_pow,avg_scale]; unfold Q
      have a := clock_variance (n:=n) hp (hv i); rw [hr] at a; linarith
  have e (x : D → Sample n k) : centered Q W F x (m x) = charge p V (arr p V) x (slot s P (m x)) := by
    unfold centered charge; apply sum_congr rfl; intro i _; unfold F; split
    · rw [avg_const (vp i),sub_zero]
    · have a : avg (Q i) (fun y => -realized p (V i) y (slot s P (m x) i)) = -clockArea (slot s P (m x) i) (V i) p := by
        rw [← unbiased i x]; simp [Q,avg]
      change -realized p (V i) (x i) (slot s P (m x) i) - avg (Q i) (fun y => -realized p (V i) y (slot s P (m x) i)) = _
      rw [a]; unfold arr; ring
  let H := fun i x u => η*F i x u
  let B := fun i x y => η*b i x y
  have prof' (i : D) : Profile (H i) (B i) := by
    intro x y
    obtain ⟨a,g,l,h,d⟩ := prof i x y
    exact ⟨η*a,g,l,h,fun u => by unfold H B; rw [← mul_sub,d]; ring⟩
  have bd' (i : D) (x y : Sample n k) (u : ℝ) : |H i x u-H i y u| ≤ r i x y := by
    unfold H; rw [← mul_sub,abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hη).trans (bd i x y u)
  have scale : diameter Q B ≤ diameter Q b := by
    apply sum_le_sum; intro i _; apply avg_le (vp i); intro x; apply avg_le (vp i); intro y
    unfold B; rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [sq_abs η,abs_nonneg η])
  have eq (x : D → Sample n k) : centered Q W H x (m x) = η * centered Q W F x (m x) := by
    simp only [H,centered,avg_scale,mul_sum,mul_sub]
  refine le_trans ?_ ((selected vp W H B r prof' bd' t ht C mom m).trans ?_)
  · apply avg_le (joint_mem vp); intro x; rw [eq,e,exp_le_exp]; apply mul_le_mul_of_nonneg_left _ ht; apply sub_le_sub_left
    have u := sqrt_le_sqrt (scale.trans size); rw [sqrt_mul (by norm_num),show √(144:ℝ) = 12 by rw [sqrt_eq_iff_eq_sq] <;> norm_num] at u
    linarith only [mul_le_mul_of_nonneg_left u (sqrt_nonneg (Fintype.card G+2:ℝ))]
  · simp only [C,← sum_mul,← mul_sum,exp_le_exp]; gcongr; rwa [mul_sum]

#print axioms heavy_mgf
end
end TransportGame.Pool.Crossing
