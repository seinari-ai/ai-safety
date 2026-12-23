import Pure.TransportSlots

/-! A sign-blind deletion uses one increasing response per symbol.
The affine argument is chosen after observing every discarded slot. -/
namespace TransportGame.Pool.Slots
open Finset Real Crossing Threshold
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] {n : ℕ}
  {p : D → Fin n → ℝ}

def field (p : D → Fin n → ℝ) := joint (fun i => mass (p i))

def totalRate (p : D → Fin n → ℝ) := ∑ i, rate (p i)

def charge (p : D → Fin n → ℝ) (V : D → G → ℝ) (g : D → ℝ → ℝ) (m : (D → Word n) → G → ℝ)
    (x : D → Word n) := ∑ i, (2*rate (p i)-2*count (x i))*g i (atTime V (m x) i)

variable (v : ∀ i j, p i j ∈ Set.Icc (0:ℝ) 1)
include v

theorem field_mem : field p ∈ stdSimplex ℝ _ := joint_mem fun i => valid_mass (v i)

theorem multiplier (V : D → G → ℝ) (g : D → ℝ → ℝ) (m : (D → Word n) → G → ℝ)
    (inc : ∀ i, Monotone (g i)) (unit : ∀ i z, |g i z| ≤ 1) {t : ℝ} (tp : 0 ≤ t) (tu : t ≤ 1/2) :
    avg (field p) (fun x => exp (t * (charge p V g m x -
      3280 * √(Fintype.card G + 2:ℝ) * √(totalRate p)))) ≤ exp (8*totalRate p*t^2) := by
  let F (i : D) (x : Word n) (z : ℝ) := -2*count x*g i z
  let b := fun (_ : D) (x y : Word n) => -4*(count x-count y)
  let r := fun (_ : D) (x y : Word n) => 2*|count x-count y|
  let P := fun i => mass (p i)
  have prof (i : D) : Profile (F i) (b i) := by
    intro x y
    refine ⟨2*(count x-count y),fun z => (g i z+1)/2,fun z w h => ?_,fun z => ?_,fun z => ?_⟩
    · dsimp; linarith only [inc i h]
    · have a := abs_le.mp (unit i z); constructor <;> dsimp <;> linarith
    · unfold F b; ring
  have bd (i : D) (x y : Word n) (z : ℝ) : |F i x z-F i y z| ≤ r i x y := by
    rw [show F i x z-F i y z = -2*(count x-count y)*g i z by unfold F; ring,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_right (by positivity) (unit i z)
  let C := fun i => 8*rate (p i)*t^2
  have mom (i : D) : avg (P i) (fun x => avg (P i) (fun y => cosh (t*r i x y))) ≤ exp (C i) := by
    simp only [r,← mul_assoc]
    have h := cosh_mgf (v i) (show |t*2| ≤ 1 by rw [abs_of_nonneg (by positivity)]; linarith)
    convert h using 2; unfold C; ring
  have h := selected (fun i => valid_mass (v i)) V F b r prof bd t tp C mom m
  have c : ∑ i, C i = 8*totalRate p*t^2 := by simp only [C,totalRate,← sum_mul,← mul_sum]
  have d : diameter P b ≤ 64 * totalRate p := by
    unfold diameter totalRate; rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    simp only [b,mul_pow,avg_scale]; unfold P; linarith only [copies (v i)]
  have e (x : D → Word n) : centered P V F x (m x) = charge p V g m x := by
    unfold centered charge; refine sum_congr rfl fun i _ => ?_
    have a (z : ℝ) : avg (P i) (fun y => F i y z) = -2*rate (p i)*g i z := by
      rw [← intensity (v i)]; simp only [P,F,avg,mul_sum,sum_mul]; exact sum_congr rfl fun y _ => by ring
    rw [a]; unfold F; ring
  rw [c] at h
  refine le_trans ?_ h; apply avg_le (field_mem v); intro x
  change exp _ ≤ exp (t * (centered P V F x (m x) - 410*√(Fintype.card G+2:ℝ)*√(diameter P b)))
  rw [e,exp_le_exp]; apply mul_le_mul_of_nonneg_left _ tp; apply sub_le_sub_left
  have u := sqrt_le_sqrt d
  rw [sqrt_mul (by norm_num),show √(64:ℝ) = 8 by rw [sqrt_eq_iff_eq_sq] <;> norm_num] at u
  linarith only [mul_le_mul_of_nonneg_left u (sqrt_nonneg (Fintype.card G+2:ℝ))]

#print axioms multiplier
end
end TransportGame.Pool.Slots
