import Pure.TransportMultiplier

/-! Integrate the selected multiplier loss over remaining ticks. All
terms may be dependent. We integrate the expected positive part above
the confidence envelope; the reciprocal-root weights telescope. -/
namespace TransportGame.Pool.Slots
open Finset Real
open scoped Classical
noncomputable section
variable {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {M z C : ℝ}

theorem root_sum (H : ℕ) : ∑ j ∈ range H, 1/√((j:ℝ)+1) ≤ 2*√H := by
  induction H with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have a : 0 < √((j:ℝ)+1) := by positivity
    have e := sq_sqrt (show 0 ≤ (j:ℝ)+1 by positivity)
    have h := sq_sqrt (Nat.cast_nonneg j : (0:ℝ) ≤ j)
    have k : 1/√((j:ℝ)+1) ≤ 2*(√((j:ℝ)+1)-√j) := by
      rw [div_le_iff₀ a]; nlinarith only [e,h,sq_nonneg (√((j:ℝ)+1)-√j)]
    linarith

def excess (C z u a : ℝ) := max 0 (a - (C + 6*√z)*√u)

def tilt (z u : ℝ) := √z/(2*√u)

theorem excess_bound {u : ℝ} (hz : 1 ≤ z) (hu : z ≤ u) (a : ℝ) :
    excess C z u a ≤ 2*√u * (exp (-(3*z)) * exp (tilt z u * (a-C*√u))) := by
  have zp : 0 < z := by linarith
  have up : 0 < u := by linarith
  have sp : 0 < √u := by positivity
  apply max_le (by positivity)
  by_cases h : a-(C+6*√z)*√u ≤ 0
  · exact h.trans (by positivity)
  rw [← exp_add]
  have e : -(3*z)+tilt z u*(a-C*√u) = √z/(2*√u)*(a-(C+6*√z)*√u) := by
    unfold tilt; field_simp; nlinarith only [congrArg (fun b : ℝ => b*√u) (sq_sqrt zp.le)]
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (show 0 ≤ 2*√u by positivity))
  have q : 1 ≤ √z := by simpa using sqrt_le_sqrt hz
  rw [mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ (by positivity : 2*√u ≠ 0)]
  linarith only [sp,mul_le_mul_of_nonneg_right q (le_of_not_ge h)]

def early (M z : ℝ) (f : ℕ → Ω → ℝ) (H : ℕ) (x : Ω) :=
  ∑ j ∈ range H, if z ≤ ((j:ℝ)+1)/M then f j x / (j+1:ℝ) else 0

def mark (s : Ω → Prop) (x : Ω) : ℝ := if s x then 1 else 0

theorem integrated (hw : w ∈ stdSimplex ℝ Ω) (H : ℕ) (hp : 0 < H) (mp : 0 < M)
    (hz : 1 ≤ z) (cp : 0 ≤ C) (s : Ω → Prop) (f : ℕ → Ω → ℝ)
    (mom : ∀ j < H, let u := ((j:ℝ)+1)/M; z ≤ u →
      avg w (fun x => mark s x * exp (tilt z u * (f j x-C*√u))) ≤ exp (2*z)) :
    avg w (mark (fun x => s x ∧ 2*√(H/M)*(C+6*√z+2) ≤ early M z f H x)) ≤ exp (-z) := by
  let u (j : ℕ) := ((j:ℝ)+1)/M
  let W (j : ℕ) := √(u j)/(j+1:ℝ)
  have ws : ∑ j ∈ range H, W j ≤ 2*√(H/M) := by
    have e (j : ℕ) : W j = (1/√((j:ℝ)+1))/√M := by
      unfold W u; rw [sqrt_div (by positivity)]; field_simp; rw [sq_sqrt (by positivity)]
    simp_rw [e]; rw [← sum_div,sqrt_div (by positivity),← mul_div_assoc]; exact div_le_div_of_nonneg_right (root_sum H) (by positivity)
  let E (j : ℕ) (x : Ω) := if z ≤ u j then mark s x * excess C z (u j) (f j x)/(j+1:ℝ) else 0
  have ep (j : ℕ) (x : Ω) : 0 ≤ E j x := by unfold E mark excess; split_ifs <;> positivity
  have localBound (j : ℕ) (hj : j ∈ range H) : avg w (E j) ≤ 2*W j*exp (-z) := by
    have wp : 0 ≤ W j := by unfold W; positivity
    by_cases h : z ≤ u j
    · let A := fun x => mark s x * exp (tilt z (u j)*(f j x-C*√(u j)))
      have b := mom j (mem_range.mp hj) h
      have step (x : Ω) : E j x ≤ 2*W j*exp (-(3*z))*A x := by
        unfold E A W; rw [if_pos h]; by_cases hx : s x
        · simp only [mark,if_pos hx,one_mul]
          refine (div_le_div_of_nonneg_right (excess_bound (C:=C) hz h (f j x)) (by positivity : (0:ℝ) ≤ j+1)).trans_eq ?_; ring
        · simp [mark,hx]
      refine (avg_le hw step).trans ?_; rw [avg_scale]
      refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*W j*exp (-(3*z)))).trans_eq ?_
      rw [mul_assoc (2*W j),← exp_add]; ring_nf
    · simp only [E,if_neg h,avg_const hw]; positivity
  let R := 2*√(H/M)
  have rp : 0 < R := by unfold R; positivity
  let bad := fun x => s x ∧ R*(C+6*√z+2) ≤ early M z f H x
  have point (x : Ω) : 2*R*mark bad x ≤ ∑ j ∈ range H, E j x := by
    by_cases q : bad x
    · rw [mark,if_pos q,mul_one]
      have h (j : ℕ) : (if z ≤ u j then f j x/(j+1:ℝ) else 0) ≤ (C+6*√z)*W j + E j x := by
        unfold E W; split
        · rw [mark,if_pos q.1,one_mul,← mul_div_assoc,← add_div]
          apply div_le_div_of_nonneg_right _ (by positivity); unfold excess; linarith only [le_max_right (0:ℝ) (f j x-(C+6*√z)*√(u j))]
        · positivity
      have a := sum_le_sum (s:=range H) (fun j _ => h j)
      rw [sum_add_distrib,← mul_sum] at a
      change early M z f H x ≤ _ at a
      change ∑ j ∈ range H, W j ≤ R at ws
      linarith only [a,q.2,mul_le_mul_of_nonneg_left ws (show 0 ≤ C+6*√z by positivity)]
    · rw [mark,if_neg q,mul_zero]; exact sum_nonneg fun j _ => ep j x
  have a := avg_le hw point; rw [avg_scale] at a
  have b : avg w (fun x => ∑ j ∈ range H, E j x) = ∑ j ∈ range H, avg w (E j) := by
    simp only [avg,mul_sum]; rw [sum_comm]
  rw [b] at a
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*R)
  refine (a.trans (sum_le_sum localBound)).trans ?_; rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ws (by norm_num)) (exp_pos _).le

#print axioms integrated
end
end TransportGame.Pool.Slots
