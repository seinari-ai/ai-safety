import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
# MAIS-O90 (Problem 7.3): Trajectory and margin lemmas


The finite-width results cover a single-neuron update, positive-orthant invariance,
residual divergence along network iterates, and the Gaussian orthant probability.
The note assembles the random trajectory limit.

The kernel results cover margin duality, scalar separator inequalities, the algebraic
second-derivative bracket, three endpoint bounds, and the Hilbert-space optimizer
and probe implications. The note supplies the kernel expansion, lift, differentiation,
identification of the witness norms, and the fixed-kernel flow argument.
-/

noncomputable section
open scoped BigOperators RealInnerProductSpace NNReal
open Real Finset MeasureTheory ProbabilityTheory

namespace MAISO90

/-! ### Part I: Finite-Width Zero-Diversity NTK Limit -/

/-- Dot product in `ℝ^3` represented as `Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Training input `x_p = (1, p, L)` at `ε = 0`. -/
def trainX (L p : ℕ) : Fin 3 → ℝ :=
  fun i => match i with | 0 => 1 | 1 => (p : ℝ) | 2 => (L : ℝ)

/-- Mid-line probe input `x* = (1, p*, 0)` where `p* = (L + 1) / 2 = ⌈L/2⌉`. -/
def probeX (L : ℕ) : Fin 3 → ℝ :=
  fun i => match i with | 0 => 1 | 1 => (((L + 1) / 2 : ℕ) : ℝ) | 2 => 0

lemma trainX_dot_probeX_ge_one (L p : ℕ) : 1 ≤ dot3 (trainX L p) (probeX L) := by
  unfold dot3 trainX probeX
  dsimp only
  have h1 : (0 : ℝ) ≤ (p : ℝ) * (((L + 1) / 2 : ℕ) : ℝ) := by positivity
  linarith

/-- Linearity of `dot3` with respect to a weighted sum update. -/
lemma dot3_add_sum {ι : Type*} (s : Finset ι) (u v : Fin 3 → ℝ) (c : ℝ)
    (w : ι → ℝ) (x : ι → Fin 3 → ℝ) :
    dot3 (fun i => u i + c * ∑ p ∈ s, w p * x p i) v =
    dot3 u v + c * ∑ p ∈ s, w p * dot3 (x p) v := by
  unfold dot3
  have hstep : ∀ a b d e f g : ℝ,
      (a + b) + (d + e) + (f + g) = (a + d + f) + (b + e + g) := fun _ _ _ _ _ _ => by ring
  simp only [add_mul]
  rw [hstep]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- ReLU activation `φ(z) = max 0 z` and backprop derivative `φ'(z) = 1_{z > 0}` (`φ'(0) = 0`). -/
def relu (z : ℝ) : ℝ := max 0 z
def reluDeriv (z : ℝ) : ℝ := if 0 < z then 1 else 0

/-- Single-neuron NTK discrete GD update given nonnegative per-example residuals `r : Fin L → ℝ`. -/
def neuronStep (L m : ℕ) (η : ℝ) (r : Fin L → ℝ) (a : ℝ) (u : Fin 3 → ℝ) :
    ℝ × (Fin 3 → ℝ) :=
  let s := η / Real.sqrt (m : ℝ)
  let a' := a + s * ∑ p : Fin L, r p * relu (dot3 u (trainX L p.1))
  let u' := fun i : Fin 3 =>
    u i + s * a * ∑ p : Fin L, r p * reluDeriv (dot3 u (trainX L p.1)) * trainX L p.1 i
  (a', u')

/-- Theorem 1: Every per-neuron probe contribution `a * φ(u · x*)` is nondecreasing under
    one step of full-batch discrete GD at `ε = 0`, for EVERY `L ≥ 1, m ≥ 1, η > 0`. -/
theorem ntk_probe_contrib_nondecreasing (L m : ℕ) (η : ℝ) (hη : 0 < η)
    (r : Fin L → ℝ) (hr : ∀ p, 0 ≤ r p) (a : ℝ) (u : Fin 3 → ℝ) :
    let (a', u') := neuronStep L m η r a u
    a * relu (dot3 u (probeX L)) ≤ a' * relu (dot3 u' (probeX L)) := by
  dsimp only [neuronStep]
  set s := η / Real.sqrt (m : ℝ)
  have hs : 0 ≤ s := div_nonneg (le_of_lt hη) (Real.sqrt_nonneg _)
  set da := s * ∑ p : Fin L, r p * relu (dot3 u (trainX L p.1))
  have hda : 0 ≤ da := by
    apply mul_nonneg hs
    apply Finset.sum_nonneg
    intro p _
    exact mul_nonneg (hr p) (le_max_left 0 _)
  set g := s * ∑ p : Fin L, r p * reluDeriv (dot3 u (trainX L p.1)) * dot3 (trainX L p.1) (probeX L)
  have hg : 0 ≤ g := by
    apply mul_nonneg hs
    apply Finset.sum_nonneg
    intro p _
    have hd : 0 ≤ reluDeriv (dot3 u (trainX L p.1)) := by
      unfold reluDeriv; split_ifs <;> norm_num
    have hdot : 0 ≤ dot3 (trainX L p.1) (probeX L) := by
      linarith [trainX_dot_probeX_ge_one L p.1]
    exact mul_nonneg (mul_nonneg (hr p) hd) hdot
  have hdot_step :
      dot3 (fun i => u i + s * a * ∑ p : Fin L, r p * reluDeriv (dot3 u (trainX L p.1)) * trainX L p.1 i)
        (probeX L) = dot3 u (probeX L) + a * g := by
    rw [dot3_add_sum Finset.univ u (probeX L) (s * a)
      (fun p => r p * reluDeriv (dot3 u (trainX L p.1))) (fun p => trainX L p.1)]
    dsimp only [g]
    ring
  rw [hdot_step]
  set z := dot3 u (probeX L)
  by_cases ha : 0 ≤ a
  · have ha' : a ≤ a + da := by linarith
    have hz : z ≤ z + a * g := by nlinarith
    have hrelu : relu z ≤ relu (z + a * g) := max_le_max_left 0 hz
    have hrelu0 : 0 ≤ relu z := le_max_left 0 z
    nlinarith
  · push Not at ha
    have hz : z + a * g ≤ z := by nlinarith
    have hrelu : relu (z + a * g) ≤ relu z := max_le_max_left 0 hz
    have hrelu0 : 0 ≤ relu (z + a * g) := le_max_left 0 _
    have hrelu1 : 0 ≤ relu z := le_max_left 0 _
    by_cases ha' : 0 ≤ a + da
    · have h1 : a * relu z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) hrelu1
      have h2 : 0 ≤ (a + da) * relu (z + a * g) := mul_nonneg ha' hrelu0
      linarith
    · push Not at ha'
      have h1 : a * relu z ≤ a * relu (z + a * g) :=
        mul_le_mul_of_nonpos_left hrelu (le_of_lt ha)
      have h2 : a * relu (z + a * g) ≤ (a + da) * relu (z + a * g) :=
        mul_le_mul_of_nonneg_right (by linarith) hrelu0
      linarith

/-- Positive orthant predicate for a single neuron `(a, u)`. -/
def inPosOrthant (a : ℝ) (u : Fin 3 → ℝ) : Prop :=
  0 < a ∧ 0 < u 0 ∧ 0 < u 1 ∧ 0 < u 2

/-- Theorem 2: Positive orthant invariance and linear probe-preactivation growth in `R = ∑ r_p`. -/
theorem ntk_positive_orthant_invariant (L m : ℕ) (η : ℝ) (hη : 0 < η)
    (r : Fin L → ℝ) (hr : ∀ p, 0 ≤ r p) (a : ℝ) (u : Fin 3 → ℝ) (hpos : inPosOrthant a u) :
    let (a', u') := neuronStep L m η r a u
    inPosOrthant a' u' ∧ a ≤ a' ∧
    dot3 u (probeX L) + (η / Real.sqrt (m : ℝ)) * a * (∑ p : Fin L, r p) ≤ dot3 u' (probeX L) := by
  rcases hpos with ⟨ha, hu0, hu1, hu2⟩
  dsimp only [neuronStep]
  set s := η / Real.sqrt (m : ℝ)
  have hs : 0 ≤ s := div_nonneg (le_of_lt hη) (Real.sqrt_nonneg _)
  have hact : ∀ p : Fin L, 0 < dot3 u (trainX L p.1) := by
    intro p
    unfold dot3 trainX
    dsimp only
    have hp : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
    have hL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hderiv : ∀ p : Fin L, reluDeriv (dot3 u (trainX L p.1)) = 1 := by
    intro p; unfold reluDeriv; exact if_pos (hact p)
  have ha_le : a ≤ a + s * ∑ p : Fin L, r p * relu (dot3 u (trainX L p.1)) := by
    have : 0 ≤ s * ∑ p : Fin L, r p * relu (dot3 u (trainX L p.1)) :=
      mul_nonneg hs (Finset.sum_nonneg fun p _ => mul_nonneg (hr p) (le_max_left 0 _))
    linarith
  have hu_le : ∀ i : Fin 3,
      u i ≤ u i + s * a * ∑ p : Fin L, r p * reluDeriv (dot3 u (trainX L p.1)) * trainX L p.1 i := by
    intro i
    have htr : ∀ p : Fin L, 0 ≤ trainX L p.1 i := by
      intro p
      fin_cases i <;> simp [trainX]
    have : 0 ≤ s * a * ∑ p : Fin L, r p * reluDeriv (dot3 u (trainX L p.1)) * trainX L p.1 i := by
      apply mul_nonneg (mul_nonneg hs (le_of_lt ha))
      apply Finset.sum_nonneg
      intro p _
      rw [hderiv p, mul_one]
      exact mul_nonneg (hr p) (htr p)
    linarith
  refine ⟨⟨by linarith, by linarith [hu_le 0], by linarith [hu_le 1], by linarith [hu_le 2]⟩, ha_le, ?_⟩
  have hdot_step :
      dot3 (fun i => u i + s * a * ∑ p : Fin L, r p * reluDeriv (dot3 u (trainX L p.1)) * trainX L p.1 i)
        (probeX L) =
      dot3 u (probeX L) + s * a * ∑ p : Fin L, r p * dot3 (trainX L p.1) (probeX L) := by
    rw [dot3_add_sum Finset.univ u (probeX L) (s * a)
      (fun p => r p * reluDeriv (dot3 u (trainX L p.1))) (fun p => trainX L p.1)]
    simp only [hderiv, mul_one]
  rw [hdot_step]
  have hsum : ∑ p : Fin L, r p ≤ ∑ p : Fin L, r p * dot3 (trainX L p.1) (probeX L) := by
    apply Finset.sum_le_sum
    intro p _
    have h1 := trainX_dot_probeX_ge_one L p.1
    nlinarith [hr p]
  have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg hs (le_of_lt ha))
  linarith

/-- Full NTK network state: `m` neurons `(a_j, u_j)`. -/
abbrev NetState (m : ℕ) := Fin m → ℝ × (Fin 3 → ℝ)

/-- Network output `f_θ(x) = m^{-1/2} ∑_j a_j φ(u_j · x)`. -/
def netEval (m : ℕ) (θ : NetState m) (x : Fin 3 → ℝ) : ℝ :=
  (1 / Real.sqrt (m : ℝ)) * ∑ j : Fin m, (θ j).1 * relu (dot3 (θ j).2 x)

/-- Per-example logistic residual `r_p(θ) = (1/L) * (1 + exp(f_θ(x_p)))^{-1}` and sum `R(θ)`. -/
def residP (L m : ℕ) (θ : NetState m) (p : Fin L) : ℝ :=
  (1 / (L : ℝ)) * (1 + Real.exp (netEval m θ (trainX L p.1)))⁻¹

def totalResid (L m : ℕ) (θ : NetState m) : ℝ :=
  ∑ p : Fin L, residP L m θ p

/-- One full-batch discrete GD step on the NTK network at `ε = 0`. -/
def netStep (L m : ℕ) (η : ℝ) (θ : NetState m) : NetState m :=
  fun j => neuronStep L m η (residP L m θ) (θ j).1 (θ j).2

/-- Theorem 3: On EVERY full-batch NTK discrete GD trajectory from ANY finite initialization
    `θ₀` and ANY `η > 0`, the cumulative residual series `∑_{k=0}^∞ R(θ_k)` diverges. -/
theorem ntk_residual_sum_diverges (L m : ℕ) (hL : 1 ≤ L) (hm : 1 ≤ m) (η : ℝ) (hη : 0 < η)
    (θ₀ : NetState m) :
    ∀ S : ℝ, ∃ k : ℕ, S < ∑ t ∈ range k, totalResid L m ((netStep L m η)^[t] θ₀) := by
  intro S
  by_contra h
  push Not at h
  -- Define the per-step trajectory `θ t` and `R t`.
  let θ : ℕ → NetState m := fun t => (netStep L m η)^[t] θ₀
  let R : ℕ → ℝ := fun t => totalResid L m (θ t)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsqrtm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  have hr_nonneg : ∀ t p, 0 ≤ residP L m (θ t) p := by
    intro t p; unfold residP; positivity
  have hR_nonneg : ∀ t, 0 ≤ R t := fun t => Finset.sum_nonneg fun p _ => hr_nonneg t p
  -- Max parameter norm of neuron `j` at step `t`: `M j t = |a| + |u_0| + |u_1| + |u_2|`.
  let M : Fin m → ℕ → ℝ := fun j t =>
    |(θ t j).1| + |(θ t j).2 0| + |(θ t j).2 1| + |(θ t j).2 2|
  have hM_nonneg : ∀ j t, 0 ≤ M j t := fun j t => by
    dsimp only [M]; positivity
  set C := (η / Real.sqrt (m : ℝ)) * (3 * (L : ℝ) + 1)
  have hC : 0 ≤ C := by positivity
  -- Single-step multiplicative growth bound: `M j (t + 1) ≤ (1 + C * R t) * M j t`.
  have hM_step : ∀ j t, M j (t + 1) ≤ (1 + C * R t) * M j t := by
    intro j t
    have hθ_succ : θ (t + 1) = netStep L m η (θ t) := Function.iterate_succ_apply' _ t θ₀
    dsimp only [M]
    rw [hθ_succ]
    dsimp only [netStep, neuronStep]
    set a := (θ t j).1
    set u := (θ t j).2
    set r := residP L m (θ t)
    set s := η / Real.sqrt (m : ℝ)
    have hs : 0 ≤ s := div_nonneg (le_of_lt hη) (le_of_lt hsqrtm)
    -- Bound `|a'| ≤ |a| + s * (L + 1) * R t * (|u0| + |u1| + |u2|)`
    have hda_bd : |s * ∑ p : Fin L, r p * relu (dot3 u (trainX L p.1))| ≤
        s * ((L : ℝ) + 1) * R t * (|u 0| + |u 1| + |u 2|) := by
      rw [abs_mul, abs_of_nonneg hs]
      have hsum_le : |∑ p : Fin L, r p * relu (dot3 u (trainX L p.1))| ≤
          ∑ p : Fin L, r p * (((L : ℝ) + 1) * (|u 0| + |u 1| + |u 2|)) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
        rw [abs_mul, abs_of_nonneg (hr_nonneg t p), abs_of_nonneg (le_max_left 0 _)]
        apply mul_le_mul_of_nonneg_left _ (hr_nonneg t p)
        have hdot_le : dot3 u (trainX L p.1) ≤ ((L : ℝ) + 1) * (|u 0| + |u 1| + |u 2|) := by
          unfold dot3 trainX
          dsimp only
          have hpL : (p.1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt p.2
          have h0 : u 0 * 1 ≤ |u 0| := by linarith [le_abs_self (u 0)]
          have h1 : u 1 * (p.1 : ℝ) ≤ |u 1| * (L : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left hpL (abs_nonneg _))
          have h2 : u 2 * (L : ℝ) ≤ |u 2| * (L : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (le_of_lt hLpos)
          nlinarith [abs_nonneg (u 0), abs_nonneg (u 1), abs_nonneg (u 2)]
        exact max_le (by positivity) hdot_le
      rw [← Finset.sum_mul] at hsum_le
      have hRt : ∑ p : Fin L, r p = R t := rfl
      rw [hRt] at hsum_le
      have : s * (R t * (((L : ℝ) + 1) * (|u 0| + |u 1| + |u 2|))) =
          s * ((L : ℝ) + 1) * R t * (|u 0| + |u 1| + |u 2|) := by ring
      linarith [mul_le_mul_of_nonneg_left hsum_le hs]
    -- Bound each `|Δ u_i|` for `i = 0, 1, 2`
    have hdu_bd : ∀ i : Fin 3,
        |s * a * ∑ p : Fin L, r p * reluDeriv (dot3 u (trainX L p.1)) * trainX L p.1 i| ≤
        s * (if i = 0 then (1 : ℝ) else (L : ℝ)) * R t * |a| := by
      intro i
      rw [abs_mul, abs_mul, abs_of_nonneg hs]
      have hsum_le : |∑ p : Fin L, r p * reluDeriv (dot3 u (trainX L p.1)) * trainX L p.1 i| ≤
          ∑ p : Fin L, r p * (if i = 0 then (1 : ℝ) else (L : ℝ)) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hr_nonneg t p)]
        have hd_le : |reluDeriv (dot3 u (trainX L p.1))| ≤ 1 := by
          unfold reluDeriv; split_ifs <;> norm_num
        have hx_le : |trainX L p.1 i| ≤ (if i = 0 then (1 : ℝ) else (L : ℝ)) := by
          fin_cases i
          · simp [trainX]
          · change |(p.1 : ℝ)| ≤ (L : ℝ)
            rw [abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast le_of_lt p.2
          · change |(L : ℝ)| ≤ (L : ℝ)
            rw [abs_of_nonneg (le_of_lt hLpos)]
        have hmul : |reluDeriv (dot3 u (trainX L p.1))| * |trainX L p.1 i| ≤
            1 * (if i = 0 then (1 : ℝ) else (L : ℝ)) :=
          mul_le_mul hd_le hx_le (abs_nonneg _) zero_le_one
        rw [one_mul] at hmul
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hmul (hr_nonneg t p)
      rw [← Finset.sum_mul] at hsum_le
      have hRt : ∑ p : Fin L, r p = R t := rfl
      rw [hRt] at hsum_le
      have hstep := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hs (abs_nonneg a))
      have heq : s * |a| * (R t * (if i = 0 then (1 : ℝ) else (L : ℝ))) =
          s * (if i = 0 then (1 : ℝ) else (L : ℝ)) * R t * |a| := by ring
      linarith
    have ha_tri := abs_add_le a (s * ∑ p : Fin L, r p * relu (dot3 u (trainX L p.1)))
    have hu0_tri := abs_add_le (u 0) (s * a * ∑ p : Fin L, r p * reluDeriv (dot3 u (trainX L p.1)) * trainX L p.1 0)
    have hu1_tri := abs_add_le (u 1) (s * a * ∑ p : Fin L, r p * reluDeriv (dot3 u (trainX L p.1)) * trainX L p.1 1)
    have hu2_tri := abs_add_le (u 2) (s * a * ∑ p : Fin L, r p * reluDeriv (dot3 u (trainX L p.1)) * trainX L p.1 2)
    have hdu0 := hdu_bd 0; simp only [↓reduceIte] at hdu0
    have hdu1 := hdu_bd 1; simp only [Fin.reduceEq, ↓reduceIte] at hdu1
    have hdu2 := hdu_bd 2; simp only [Fin.reduceEq, ↓reduceIte] at hdu2
    have hR0 := hR_nonneg t
    have hCeq : C = s * (3 * (L : ℝ) + 1) := rfl
    rw [hCeq]
    have hsum_ineq :
        |(a + s * ∑ p : Fin L, r p * relu (dot3 u (trainX L p.1)))| +
        |u 0 + s * a * ∑ p : Fin L, r p * reluDeriv (dot3 u (trainX L p.1)) * trainX L p.1 0| +
        |u 1 + s * a * ∑ p : Fin L, r p * reluDeriv (dot3 u (trainX L p.1)) * trainX L p.1 1| +
        |u 2 + s * a * ∑ p : Fin L, r p * reluDeriv (dot3 u (trainX L p.1)) * trainX L p.1 2| ≤
        (|a| + |u 0| + |u 1| + |u 2|) +
        s * ((L : ℝ) + 1) * R t * (|u 0| + |u 1| + |u 2|) +
        s * (2 * (L : ℝ) + 1) * R t * |a| := by
      linarith
    have hgrow :
        s * ((L : ℝ) + 1) * R t * (|u 0| + |u 1| + |u 2|) +
        s * (2 * (L : ℝ) + 1) * R t * |a| ≤
        s * (3 * (L : ℝ) + 1) * R t * (|a| + |u 0| + |u 1| + |u 2|) := by
      have hdiff :
          s * (3 * (L : ℝ) + 1) * R t * (|a| + |u 0| + |u 1| + |u 2|) -
          (s * ((L : ℝ) + 1) * R t * (|u 0| + |u 1| + |u 2|) + s * (2 * (L : ℝ) + 1) * R t * |a|) =
          s * R t * ((L : ℝ) * |a| + (2 * (L : ℝ)) * (|u 0| + |u 1| + |u 2|)) := by ring
      have hnn : 0 ≤ s * R t * ((L : ℝ) * |a| + (2 * (L : ℝ)) * (|u 0| + |u 1| + |u 2|)) := by
        positivity
      linarith
    have hexp :
        (|a| + |u 0| + |u 1| + |u 2|) + s * (3 * (L : ℝ) + 1) * R t * (|a| + |u 0| + |u 1| + |u 2|) =
        (1 + s * (3 * (L : ℝ) + 1) * R t) * (|a| + |u 0| + |u 1| + |u 2|) := by ring
    linarith
  -- By induction, `M j t ≤ Real.exp (C * ∑_{i < t} R i) * M j 0 ≤ Real.exp (C * max S 0) * M j 0`.
  have hM_bound : ∀ j t, M j t ≤ Real.exp (C * max S 0) * M j 0 := by
    intro j t
    have hind : ∀ k, M j k ≤ Real.exp (C * ∑ i ∈ range k, R i) * M j 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hsum_succ : ∑ i ∈ range (k + 1), R i = (∑ i ∈ range k, R i) + R k :=
          Finset.sum_range_succ R k
        rw [hsum_succ, mul_add C, Real.exp_add]
        have h1 : 1 + C * R k ≤ Real.exp (C * R k) := by linarith [Real.add_one_le_exp (C * R k)]
        calc M j (k + 1) ≤ (1 + C * R k) * M j k := hM_step j k
          _ ≤ Real.exp (C * R k) * (Real.exp (C * ∑ i ∈ range k, R i) * M j 0) :=
            mul_le_mul h1 ih (hM_nonneg j k) (le_of_lt (Real.exp_pos _))
          _ = Real.exp (C * ∑ i ∈ range k, R i) * Real.exp (C * R k) * M j 0 := by ring
    refine le_trans (hind t) ?_
    apply mul_le_mul_of_nonneg_right _ (hM_nonneg j 0)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (le_trans (h t) (le_max_left S 0)) hC
  -- Hence `netEval m (θ t) (trainX L p)` is uniformly bounded by `K₀` for all `t, p`.
  set B := Real.exp (C * max S 0)
  set K₀ := (1 / Real.sqrt (m : ℝ)) * (((L : ℝ) + 1) * ∑ j : Fin m, (B * M j 0) ^ 2)
  have hK₀ : ∀ t (p : Fin L), netEval m (θ t) (trainX L p.1) ≤ K₀ := by
    intro t p
    unfold netEval
    have hsum : ∑ j : Fin m, (θ t j).1 * relu (dot3 (θ t j).2 (trainX L p.1)) ≤
        ((L : ℝ) + 1) * ∑ j : Fin m, (B * M j 0) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hMj := hM_bound j t
      have ha_le : (θ t j).1 ≤ B * M j 0 := by
        have : (θ t j).1 ≤ |(θ t j).1| := le_abs_self _
        have : |(θ t j).1| ≤ M j t := by dsimp only [M]; linarith [abs_nonneg ((θ t j).2 0), abs_nonneg ((θ t j).2 1), abs_nonneg ((θ t j).2 2)]
        linarith
      have hrelu_le : relu (dot3 (θ t j).2 (trainX L p.1)) ≤ ((L : ℝ) + 1) * (B * M j 0) := by
        have hdot : dot3 (θ t j).2 (trainX L p.1) ≤ ((L : ℝ) + 1) * M j t := by
          unfold dot3 trainX
          dsimp only
          have hpL : (p.1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt p.2
          have h0 : (θ t j).2 0 * 1 ≤ |(θ t j).2 0| := by linarith [le_abs_self ((θ t j).2 0)]
          have h1 : (θ t j).2 1 * (p.1 : ℝ) ≤ |(θ t j).2 1| * (L : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left hpL (abs_nonneg _))
          have h2 : (θ t j).2 2 * (L : ℝ) ≤ |(θ t j).2 2| * (L : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (le_of_lt hLpos)
          dsimp only [M]
          nlinarith [abs_nonneg ((θ t j).1), abs_nonneg ((θ t j).2 0), abs_nonneg ((θ t j).2 1), abs_nonneg ((θ t j).2 2)]
        have hpos_rhs : 0 ≤ ((L : ℝ) + 1) * (B * M j 0) := by
          have : 0 ≤ B := le_of_lt (Real.exp_pos _)
          have : 0 ≤ M j 0 := hM_nonneg j 0
          positivity
        exact max_le hpos_rhs (by nlinarith)
      have hrel0 : 0 ≤ relu (dot3 (θ t j).2 (trainX L p.1)) := le_max_left 0 _
      have hBM0 : 0 ≤ B * M j 0 := mul_nonneg (le_of_lt (Real.exp_pos _)) (hM_nonneg j 0)
      nlinarith
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  -- Therefore `R t ≥ (1 + exp K₀)⁻¹ > 0` for EVERY `t`, contradicting `∑_{t < k} R t ≤ S`.
  set c₀ := (1 + Real.exp K₀)⁻¹
  have hc₀ : 0 < c₀ := by positivity
  have hR_ge : ∀ t, c₀ ≤ R t := by
    intro t
    dsimp only [R, totalResid, residP]
    have hle : ∀ p : Fin L, (1 / (L : ℝ)) * c₀ ≤
        (1 / (L : ℝ)) * (1 + Real.exp (netEval m (θ t) (trainX L p.1)))⁻¹ := by
      intro p
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr (hK₀ t p)])
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hle p)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have heq : (L : ℝ) * (1 / (L : ℝ) * c₀) = c₀ := by field_simp [ne_of_gt hLpos]
    linarith
  -- Choose `k` large enough that `S < k * c₀`.
  obtain ⟨k, hk⟩ := exists_nat_gt (S / c₀)
  have hSk : S < (k : ℝ) * c₀ := (div_lt_iff₀ hc₀).mp hk
  have hsum_ge : (k : ℝ) * c₀ ≤ ∑ t ∈ range k, R t := by
    have := Finset.sum_le_sum (s := range k) (fun t _ => hR_ge t)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact this
  linarith [h k]

/-- Helper: under standard Gaussian `N(0, 1)`, `P(Z > 0) = 1/2`. -/
lemma gaussianReal_Ioi_zero :
    gaussianReal 0 1 (Set.Ioi (0 : ℝ)) = 1 / 2 := by
  have hmap : Measure.map (fun x : ℝ => -x) (gaussianReal 0 1) = gaussianReal 0 1 := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (-1)
    have hfn : (fun x : ℝ => (-1 : ℝ) * x) = (fun x : ℝ => -x) := by ext x; ring
    rw [hfn] at h
    simpa using h
  have hneg : gaussianReal 0 1 (Set.Iio (0 : ℝ)) = gaussianReal 0 1 (Set.Ioi (0 : ℝ)) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x; simp
    rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Ioi, hmap]
  have hzero : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton 0)]
    simp
  have huniv : gaussianReal 0 1 Set.univ = 1 := measure_univ
  have hpart : (Set.univ : Set ℝ) = Set.Iio 0 ∪ ({0} ∪ Set.Ioi 0) := by
    ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, true_iff]
    exact lt_trichotomy x 0
  have hd1 : Disjoint (Set.Iio (0 : ℝ)) ({0} ∪ Set.Ioi 0) := by
    rw [Set.disjoint_left]
    rintro x hx (rfl | hx2)
    · exact lt_irrefl (0 : ℝ) (Set.mem_Iio.mp hx)
    · exact not_lt_of_gt (Set.mem_Iio.mp hx) (Set.mem_Ioi.mp hx2)
  have hd2 : Disjoint ({0} : Set ℝ) (Set.Ioi 0) := by
    rw [Set.disjoint_left]
    rintro x rfl hx
    exact lt_irrefl (0 : ℝ) (Set.mem_Ioi.mp hx)
  rw [hpart, measure_union hd1 ((measurableSet_singleton 0).union measurableSet_Ioi),
      measure_union hd2 measurableSet_Ioi, hzero, zero_add, hneg] at huniv
  -- `2 * p = 1` in `ENNReal`
  set p := gaussianReal 0 1 (Set.Ioi (0 : ℝ))
  have h2p : (2 : ENNReal) * p = 1 := by rw [two_mul]; exact huniv
  calc p = (2 : ENNReal)⁻¹ * ((2 : ENNReal) * p) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ENNReal)⁻¹ * 1 := by rw [h2p]
    _ = 1 / 2 := by rw [mul_one, one_div]

/-- Theorem 4: Under i.i.d. standard Gaussian initialization of `m` neurons in `ℝ^4`,
    the event that at least one neuron lies in the positive orthant `(0, ∞)^4` has
    exact probability `1 - (15 / 16)^m`. -/
theorem ntk_positive_orthant_prob (m : ℕ) :
    let μ : Measure (Fin m → Fin 4 → ℝ) :=
      Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin 4 => gaussianReal 0 1))
    μ.real {w | ∃ j : Fin m, ∀ i : Fin 4, 0 < w j i} = 1 - (15 / 16 : ℝ) ^ m := by
  intro μ
  set ν4 : Measure (Fin 4 → ℝ) := Measure.pi (fun _ : Fin 4 => gaussianReal 0 1)
  set E4 : Set (Fin 4 → ℝ) := Set.univ.pi (fun _ : Fin 4 => Set.Ioi (0 : ℝ))
  have hE4_meas : MeasurableSet E4 :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)
  have hE4_val : ν4 E4 = 1 / 16 := by
    dsimp only [ν4, E4]
    rw [Measure.pi_pi]
    simp only [gaussianReal_Ioi_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : ((1 / 2 : ENNReal)) ^ 4 = 1 / 16 := by
      rw [one_div, one_div, ← ENNReal.inv_pow]
      norm_num
    exact hpow
  have hE4c_val : ν4 E4ᶜ = 15 / 16 := by
    rw [measure_compl hE4_meas (measure_ne_top ν4 _), measure_univ, hE4_val]
    have hadd : (15 / 16 : ENNReal) + 1 / 16 = 1 := by
      rw [← ENNReal.add_div]
      have : (15 : ENNReal) + 1 = 16 := by norm_num
      rw [this, ENNReal.div_self (by norm_num) (by norm_num)]
    have hfin : (1 / 16 : ENNReal) ≠ ⊤ := by simp
    exact (ENNReal.eq_sub_of_add_eq hfin hadd).symm
  -- Complement of `{w | ∃ j, w j ∈ E4}` is `Set.univ.pi (fun _ => E4ᶜ)`.
  have hcomp : ({w : Fin m → Fin 4 → ℝ | ∃ j : Fin m, ∀ i : Fin 4, 0 < w j i})ᶜ =
      Set.univ.pi (fun _ : Fin m => E4ᶜ) := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, Set.mem_univ_pi, E4,
      Set.mem_Ioi]
  have hmeas_comp : MeasurableSet (Set.univ.pi (fun _ : Fin m => E4ᶜ)) :=
    MeasurableSet.univ_pi (fun _ => hE4_meas.compl)
  have hmeas : MeasurableSet {w : Fin m → Fin 4 → ℝ | ∃ j : Fin m, ∀ i : Fin 4, 0 < w j i} := by
    rw [← compl_compl {w : Fin m → Fin 4 → ℝ | ∃ j : Fin m, ∀ i : Fin 4, 0 < w j i}, hcomp]
    exact hmeas_comp.compl
  have hcomp_val : μ (Set.univ.pi (fun _ : Fin m => E4ᶜ)) = (15 / 16 : ENNReal) ^ m := by
    dsimp only [μ]
    rw [Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact congrArg (· ^ m) hE4c_val
  have hμ_val : μ {w | ∃ j : Fin m, ∀ i : Fin 4, 0 < w j i} = 1 - (15 / 16 : ENNReal) ^ m := by
    have h1 := measure_compl hmeas (measure_ne_top μ _)
    rw [measure_univ, hcomp, hcomp_val] at h1
    have hle : (15 / 16 : ENNReal) ^ m ≤ 1 := by
      have : (15 / 16 : ENNReal) ≤ 1 := by
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num), one_mul]
        norm_num
      exact le_trans (pow_le_pow_left' this m) (by simp)
    have hfin : (15 / 16 : ENNReal) ^ m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have hsum : μ {w | ∃ j : Fin m, ∀ i : Fin 4, 0 < w j i} + (15 / 16 : ENNReal) ^ m = 1 := by
      rw [h1, add_comm, tsub_add_cancel_of_le (prob_le_one)]
    exact (ENNReal.eq_sub_of_add_eq hfin hsum)
  rw [Measure.real, hμ_val]
  have hle : (15 / 16 : ENNReal) ^ m ≤ 1 := by
    have : (15 / 16 : ENNReal) ≤ 1 := by
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num), one_mul]; norm_num
    exact le_trans (pow_le_pow_left' this m) (by simp)
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_pow]
  norm_num

/-! ### Part II: Positive-Diversity NTK Kernel SVM for ALL `L ≥ 4` and ALL `ε ∈ (0, 1]` -/

/-- Theorem 5 (Dual Sign Criterion): In any real inner-product space `E`, if `‖w_star‖ ≤ R`
    and `1 ≤ ⟪w_star, V i⟫` for all `i`, then for any nonnegative `a` and `b > 0`,
    `b * ⟪w_star, z⟫ ≤ R * ‖∑ i, a i • V i + b • z‖ - ∑ i, a i`. -/
theorem dual_sign_criterion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι]
    (w_star z : E) (V : ι → E) (a : ι → ℝ) (b R : ℝ)
    (hw_norm : ‖w_star‖ ≤ R) (hfeas : ∀ i, 1 ≤ ⟪w_star, V i⟫)
    (ha : ∀ i, 0 ≤ a i) :
    b * ⟪w_star, z⟫ ≤ R * ‖(∑ i, a i • V i) + b • z‖ - ∑ i, a i := by
  set U := (∑ i, a i • V i) + b • z
  have hcs : ⟪w_star, U⟫ ≤ ‖w_star‖ * ‖U‖ := real_inner_le_norm w_star U
  have hR : ‖w_star‖ * ‖U‖ ≤ R * ‖U‖ := mul_le_mul_of_nonneg_right hw_norm (norm_nonneg U)
  have hexp : ⟪w_star, U⟫ = (∑ i, a i * ⟪w_star, V i⟫) + b * ⟪w_star, z⟫ := by
    dsimp only [U]
    rw [inner_add_right, inner_sum, inner_smul_right]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_right]
  have hsum : ∑ i, a i ≤ ∑ i, a i * ⟪w_star, V i⟫ := by
    apply Finset.sum_le_sum
    intro i _
    have := hfeas i
    nlinarith [ha i]
  linarith

/-- Theorem 6: Scalar separator margin comparisons and the upper bound on lift cost. -/
theorem separator_margin_and_norm :
    -- (a) If `|c - p| ≥ 2`, the linear term `(3/5) * |c - p|` alone clears unit margin.
    (∀ p c : ℤ, 2 ≤ |c - p| → (1 : ℝ) ≤ (3 / 5 : ℝ) * (|c - p| : ℝ)) ∧
    -- (b) If `|c - p| = 1` and `p + c ≥ 3`, then `(p + c + 1/2)^2 ≥ 2*(1 + p^2 + c^2)`,
    --     so the linear + quadratic blocks clear unit margin.
    (∀ p c : ℤ, |c - p| = 1 → 3 ≤ p + c →
      2 * (1 + (p : ℝ) ^ 2 + (c : ℝ) ^ 2) ≤ ((p : ℝ) + (c : ℝ) + 1 / 2) ^ 2) ∧
    -- (c) At `A = (1, 0, 1)`, the three blocks sum to exact unit margin `1`.
    ((3 / 5 : ℝ) + (2 / 5 : ℝ) * ((0 + 1 + 1 / 2 : ℝ) / (Real.sqrt 2 * Real.sqrt 2)) + 1 / 10 = 1) ∧
    -- (d) `δ = 5/6 - (4√3 + 9)/(8π) > 19/100` and `R^2 = 36/25 + 6π/25 + 1/(50δ) < 23/10`.
    (let δ := (5 / 6 : ℝ) - (4 * Real.sqrt 3 + 9) / (8 * Real.pi)
     (19 / 100 : ℝ) < δ ∧ (36 / 25 : ℝ) + 6 * Real.pi / 25 + 1 / (50 * δ) < 23 / 10) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p c h
    have : (2 : ℝ) ≤ (|c - p| : ℝ) := by exact_mod_cast h
    linarith
  · intro p c hdiff hsum
    have hdiff_sq : ((c : ℝ) - (p : ℝ)) ^ 2 = 1 := by
      have : (c - p) ^ 2 = 1 := by rw [← sq_abs, hdiff]; norm_num
      exact_mod_cast this
    have hsum_r : (3 : ℝ) ≤ (p : ℝ) + (c : ℝ) := by exact_mod_cast hsum
    -- `2(1 + p^2 + c^2) = 2 + (p+c)^2 + (c-p)^2 = (p+c)^2 + 3 ≤ (p+c)^2 + (p+c) + 1/4 = (p+c+1/2)^2`
    nlinarith
  · have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [h2]; norm_num
  · dsimp only
    have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
    have hs3_hi : Real.sqrt 3 < (17321 / 10000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hδ : (19 / 100 : ℝ) < (5 / 6 : ℝ) - (4 * Real.sqrt 3 + 9) / (8 * Real.pi) := by
      have h1 : (4 * Real.sqrt 3 + 9) / (8 * Real.pi) <
          (4 * (17321 / 10000 : ℝ) + 9) / (8 * (3.141592 : ℝ)) := by
        apply div_lt_div₀ (by linarith [Real.sqrt_nonneg 3]) (by linarith) (by positivity) (by linarith)
      linarith
    refine ⟨hδ, ?_⟩
    have hinv : 1 / (50 * ((5 / 6 : ℝ) - (4 * Real.sqrt 3 + 9) / (8 * Real.pi))) <
        1 / (50 * (19 / 100 : ℝ)) := by
      apply div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    linarith

/-- Theorem 7: Exact convexity bracket on `t ∈ [0, 1/2]` for `D''(t) = 8 + 4(h_A'' + h_B'' - 2 h_C'')`.
    Proves `s_A(t) ≤ 1/2`, `s_B(t) ≤ 1/2`, `2/3 ≤ s_C(t) ≤ 5/6`, `v_C(t)^2 = 5/6 - s_C(t)`,
    `h_C''(t) ≤ 3/(2π)`, and `8 - 12/π > 0`. -/
theorem ray_second_deriv_positive (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    let r := Real.sqrt (1 + t ^ 2)
    let sA := t ^ 2 / (2 * (1 + t ^ 2))
    let sB := (t + 1) ^ 2 / (6 * (1 + t ^ 2))
    let sC := (t + 2) ^ 2 / (6 * (1 + t ^ 2))
    let vC2 := (1 - 2 * t) ^ 2 / (6 * (1 + t ^ 2))
    sA ≤ 1 / 2 ∧ sB ≤ 1 / 2 ∧
    (2 / 3 ≤ sC ∧ sC ≤ 5 / 6 ∧ vC2 = 5 / 6 - sC) ∧
    (Real.sqrt 6 / (2 * Real.pi * r ^ 3 * Real.sqrt (1 - sC)) *
      (1 - 2 * sC + (3 - 2 * sC) * vC2 / (1 - sC)) ≤ 3 / (2 * Real.pi)) ∧
    0 < 8 - 12 / Real.pi := by
  have hr2 : 0 < 1 + t ^ 2 := by nlinarith
  have hr_ge1 : 1 ≤ Real.sqrt (1 + t ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  have hsA : t ^ 2 / (2 * (1 + t ^ 2)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hsB : (t + 1) ^ 2 / (6 * (1 + t ^ 2)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hsC_lo : 2 / 3 ≤ (t + 2) ^ 2 / (6 * (1 + t ^ 2)) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hsC_hi : (t + 2) ^ 2 / (6 * (1 + t ^ 2)) ≤ 5 / 6 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hvC2 : (1 - 2 * t) ^ 2 / (6 * (1 + t ^ 2)) = 5 / 6 - (t + 2) ^ 2 / (6 * (1 + t ^ 2)) := by
    field_simp [ne_of_gt hr2]; ring
  have h1msC : 1 / 6 ≤ 1 - (t + 2) ^ 2 / (6 * (1 + t ^ 2)) := by linarith
  have h1msC_pos : 0 < 1 - (t + 2) ^ 2 / (6 * (1 + t ^ 2)) := by linarith
  set sC := (t + 2) ^ 2 / (6 * (1 + t ^ 2))
  set vC2 := (1 - 2 * t) ^ 2 / (6 * (1 + t ^ 2))
  have hfrac : vC2 / (1 - sC) ≤ 1 / 2 := by
    rw [hvC2, div_le_iff₀ h1msC_pos]; linarith
  have hbrack : 1 - 2 * sC + (3 - 2 * sC) * (vC2 / (1 - sC)) ≤ 1 / 2 := by
    have h3m2 : 0 ≤ 3 - 2 * sC := by linarith
    have hmul : (3 - 2 * sC) * (vC2 / (1 - sC)) ≤ (3 - 2 * sC) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hfrac h3m2
    linarith
  have hbrack' : 1 - 2 * sC + (3 - 2 * sC) * vC2 / (1 - sC) ≤ 1 / 2 := by
    simpa [mul_div_assoc] using hbrack
  have hsqrt_lo : 1 / Real.sqrt 6 ≤ Real.sqrt (1 - sC) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_mul (by linarith)]
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hcoef : Real.sqrt 6 / (2 * Real.pi * Real.sqrt (1 + t ^ 2) ^ 3 * Real.sqrt (1 - sC)) ≤
      3 / Real.pi := by
    have hden_ge : 2 * Real.pi * (1 / Real.sqrt 6) ≤
        2 * Real.pi * Real.sqrt (1 + t ^ 2) ^ 3 * Real.sqrt (1 - sC) := by
      have h1 : 1 ≤ Real.sqrt (1 + t ^ 2) ^ 3 := one_le_pow₀ hr_ge1
      have hpi : 0 < Real.pi := Real.pi_pos
      have hs6 : 0 < 1 / Real.sqrt 6 := by positivity
      have hstep1 : 2 * Real.pi * 1 ≤ 2 * Real.pi * Real.sqrt (1 + t ^ 2) ^ 3 := by nlinarith
      nlinarith
    have h1 : Real.sqrt 6 / (2 * Real.pi * Real.sqrt (1 + t ^ 2) ^ 3 * Real.sqrt (1 - sC)) ≤
        Real.sqrt 6 / (2 * Real.pi * (1 / Real.sqrt 6)) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden_ge
    have h2 : Real.sqrt 6 / (2 * Real.pi * (1 / Real.sqrt 6)) = 3 / Real.pi := by
      have hs6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
      have hs6_ne : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hs6_ne, hpi_ne]
      nlinarith
    linarith
  have hC_bound :
      Real.sqrt 6 / (2 * Real.pi * Real.sqrt (1 + t ^ 2) ^ 3 * Real.sqrt (1 - sC)) *
        (1 - 2 * sC + (3 - 2 * sC) * vC2 / (1 - sC)) ≤ 3 / (2 * Real.pi) := by
    have hcoef_nn : 0 ≤ Real.sqrt 6 / (2 * Real.pi * Real.sqrt (1 + t ^ 2) ^ 3 * Real.sqrt (1 - sC)) := by
      positivity
    calc Real.sqrt 6 / (2 * Real.pi * Real.sqrt (1 + t ^ 2) ^ 3 * Real.sqrt (1 - sC)) *
          (1 - 2 * sC + (3 - 2 * sC) * vC2 / (1 - sC))
        ≤ Real.sqrt 6 / (2 * Real.pi * Real.sqrt (1 + t ^ 2) ^ 3 * Real.sqrt (1 - sC)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hbrack' hcoef_nn
      _ ≤ (3 / Real.pi) * (1 / 2) := mul_le_mul_of_nonneg_right hcoef (by norm_num)
      _ = 3 / (2 * Real.pi) := by ring
  have h8 : 0 < 8 - 12 / Real.pi := by
    have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
    have : 12 / Real.pi < 4 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
    linarith
  exact ⟨hsA, hsB, ⟨hsC_lo, hsC_hi, hvC2⟩, hC_bound, h8⟩

/-! ### Exact Machine-Checked Endpoint Certificates for the Two-Layer ReLU NTK Kernel -/

/-- Exact two-layer ReLU NTK kernel for `x, y ∈ ℝ^3` with `d = x·y`, `nxy2 = ‖x‖^2 ‖y‖^2`,
    `s2 = nxy2 - d^2`: `K = d + (√s2 - 2 d arccos(d / √nxy2)) / (2π)`. -/
def ntkK (d nxy2 : ℝ) : ℝ :=
  d + (Real.sqrt (nxy2 - d ^ 2) - 2 * d * Real.arccos (d / Real.sqrt nxy2)) / (2 * Real.pi)

/-- Half-angle identity: for `u ≥ 0`, `arctan u = 2 * arctan (u / (√(u^2 + 1) + 1))`. -/
lemma arctan_half_angle (u : ℝ) (hu : 0 ≤ u) :
    Real.arctan u = 2 * Real.arctan (u / (Real.sqrt (u ^ 2 + 1) + 1)) := by
  let f : ℝ → ℝ := fun x =>
    2 * Real.arctan (x / (Real.sqrt (x ^ 2 + 1) + 1)) - Real.arctan x
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f 0 x := by
    intro x _
    have hpos : 0 < x ^ 2 + 1 := by positivity
    have hsq : Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (le_of_lt hpos)
    have hsq_pos : 0 < Real.sqrt (x ^ 2 + 1) := Real.sqrt_pos.mpr hpos
    have hden_pos : 0 < Real.sqrt (x ^ 2 + 1) + 1 := by linarith
    have hd_sq : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + 1))
        ((2 * x) / (2 * Real.sqrt (x ^ 2 + 1))) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const 1
      have h2 := h1.sqrt (ne_of_gt hpos)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2
    have hd_den : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + 1) + 1)
        (x / Real.sqrt (x ^ 2 + 1)) x := by
      refine (hd_sq.add_const 1).congr_deriv ?_
      ring
    have hd_q : HasDerivAt (fun y : ℝ => y / (Real.sqrt (y ^ 2 + 1) + 1))
        ((1 * (Real.sqrt (x ^ 2 + 1) + 1) - x * (x / Real.sqrt (x ^ 2 + 1))) /
          (Real.sqrt (x ^ 2 + 1) + 1) ^ 2) x :=
      (hasDerivAt_id x).div hd_den (ne_of_gt hden_pos)
    have hd_at1 := (Real.hasDerivAt_arctan _).comp x hd_q
    have hd_at2 := Real.hasDerivAt_arctan x
    have hcomb := (hd_at1.const_mul 2).sub hd_at2
    refine hcomb.congr_deriv ?_
    set r := Real.sqrt (x ^ 2 + 1)
    have hr_ne : r ≠ 0 := ne_of_gt hsq_pos
    have hr1_ne : r + 1 ≠ 0 := ne_of_gt hden_pos
    have hden2 : 1 + (x / (r + 1)) ^ 2 ≠ 0 := by positivity
    have hden3 : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp [hr_ne, hr1_ne, hden2, hden3]
    nlinarith [hsq]
  have hconst : f u = f 0 := by
    have hcont : ContinuousOn f (Set.Icc 0 u) :=
      fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo 0 u, HasDerivAt f 0 x := fun x hx => hderiv x (le_of_lt hx.1)
    by_cases hu0 : u = 0
    · rw [hu0]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have := exists_hasDerivAt_eq_slope f (fun _ => 0) hu_pos hcont hdiff
      rcases this with ⟨c, _, hc⟩
      have : f u - f 0 = 0 := by
        have hne : u - 0 ≠ 0 := by linarith
        exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
      linarith
  have hf0 : f 0 = 0 := by simp [f]
  linarith [hconst, hf0]

/-- Alternating degree 9/11 Taylor bounds on `arctan q` for all `q ≥ 0`. -/
lemma arctan_taylor_bounds (q : ℝ) (hq : 0 ≤ q) :
    q - q ^ 3 / 3 + q ^ 5 / 5 - q ^ 7 / 7 + q ^ 9 / 9 - q ^ 11 / 11 ≤ Real.arctan q ∧
    Real.arctan q ≤ q - q ^ 3 / 3 + q ^ 5 / 5 - q ^ 7 / 7 + q ^ 9 / 9 := by
  constructor
  · let g : ℝ → ℝ := fun x =>
      Real.arctan x - (x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11)
    have hdg : ∀ x : ℝ, HasDerivAt g (x ^ 12 / (1 + x ^ 2)) x := by
      intro x
      have h1 := Real.hasDerivAt_arctan x
      have h2 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7 + y ^ 9 / 9 - y ^ 11 / 11)
          (1 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8 - x ^ 10) x := by
        have p1 := hasDerivAt_id x
        have p3 := (hasDerivAt_pow 3 x).div_const 3
        have p5 := (hasDerivAt_pow 5 x).div_const 5
        have p7 := (hasDerivAt_pow 7 x).div_const 7
        have p9 := (hasDerivAt_pow 9 x).div_const 9
        have p11 := (hasDerivAt_pow 11 x).div_const 11
        refine (((((p1.sub p3).add p5).sub p7).add p9).sub p11).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub]
        ring
      refine (h1.sub h2).congr_deriv ?_
      have hpos : 1 + x ^ 2 ≠ 0 := by positivity
      field_simp [hpos]; ring
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x _ => (hdg x).continuousAt.continuousWithinAt
      · exact fun x _ => (hdg x).differentiableAt.differentiableWithinAt
      · intro x _
        rw [(hdg x).deriv]
        positivity
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hq hq
    simp only [g, Real.arctan_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_div, sub_zero, add_zero] at h0
    linarith
  · let g : ℝ → ℝ := fun x =>
      (x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9) - Real.arctan x
    have hdg : ∀ x : ℝ, HasDerivAt g (x ^ 10 / (1 + x ^ 2)) x := by
      intro x
      have h1 := Real.hasDerivAt_arctan x
      have h2 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7 + y ^ 9 / 9)
          (1 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8) x := by
        have p1 := hasDerivAt_id x
        have p3 := (hasDerivAt_pow 3 x).div_const 3
        have p5 := (hasDerivAt_pow 5 x).div_const 5
        have p7 := (hasDerivAt_pow 7 x).div_const 7
        have p9 := (hasDerivAt_pow 9 x).div_const 9
        refine ((((p1.sub p3).add p5).sub p7).add p9).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub]
        ring
      refine (h2.sub h1).congr_deriv ?_
      have hpos : 1 + x ^ 2 ≠ 0 := by positivity
      field_simp [hpos]; ring
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x _ => (hdg x).continuousAt.continuousWithinAt
      · exact fun x _ => (hdg x).differentiableAt.differentiableWithinAt
      · intro x _
        rw [(hdg x).deriv]
        positivity
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hq hq
    simp only [g, Real.arctan_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_div, sub_zero, add_zero] at h0
    linarith

/-- Bridge from `arccos (d / √nxy2)` to `2 * arctan (√(nxy2 - d^2) / (√nxy2 + d))` for `d > 0`. -/
lemma arccos_eq_two_arctan_half {d nxy2 : ℝ} (hd : 0 < d) (hle : d ^ 2 ≤ nxy2) :
    Real.arccos (d / Real.sqrt nxy2) =
    2 * Real.arctan (Real.sqrt (nxy2 - d ^ 2) / (Real.sqrt nxy2 + d)) := by
  have hn_pos : 0 < nxy2 := by nlinarith
  have hs_nn : 0 ≤ Real.sqrt (nxy2 - d ^ 2) := Real.sqrt_nonneg _
  have hu_nn : 0 ≤ Real.sqrt (nxy2 - d ^ 2) / d := div_nonneg hs_nn (le_of_lt hd)
  have h1 : Real.arctan (Real.sqrt (nxy2 - d ^ 2) / d) = Real.arccos (d / Real.sqrt nxy2) := by
    rw [Real.arctan_eq_arccos hu_nn]
    congr 1
    have hsq : 1 + (Real.sqrt (nxy2 - d ^ 2) / d) ^ 2 = nxy2 / d ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith)]
      field_simp [ne_of_gt hd]; ring
    rw [hsq, Real.sqrt_div (le_of_lt hn_pos), Real.sqrt_sq (le_of_lt hd), inv_div]
  rw [← h1, arctan_half_angle _ hu_nn]
  congr 2
  have hsq : Real.sqrt ((Real.sqrt (nxy2 - d ^ 2) / d) ^ 2 + 1) = Real.sqrt nxy2 / d := by
    have : (Real.sqrt (nxy2 - d ^ 2) / d) ^ 2 + 1 = nxy2 / d ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith)]
      field_simp [ne_of_gt hd]; ring
    rw [this, Real.sqrt_div (le_of_lt hn_pos), Real.sqrt_sq (le_of_lt hd)]
  rw [hsq]
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hden_ne : Real.sqrt nxy2 + d ≠ 0 := ne_of_gt (by linarith [Real.sqrt_pos.mpr hn_pos])
  field_simp [hd_ne, hden_ne]

/-- Generic rational-enclosure lemma for `ntkK d nxy2` when `d > 0`. -/
lemma ntkK_bounds {d nxy2 slo shi nlo nhi tlo thi lo hi : ℝ}
    (hd : 0 < d) (hs2 : 0 ≤ nxy2 - d ^ 2)
    (hslo0 : 0 ≤ slo) (hslo : slo ^ 2 ≤ nxy2 - d ^ 2)
    (hshi0 : 0 ≤ shi) (hshi : nxy2 - d ^ 2 ≤ shi ^ 2)
    (hnlo0 : 0 ≤ nlo) (hnlo : nlo ^ 2 ≤ nxy2)
    (hnhi0 : 0 ≤ nhi) (hnhi : nxy2 ≤ nhi ^ 2)
    (htlo0 : 0 ≤ tlo) (htlo : tlo * (nhi + d) ≤ slo)
    (hthi : shi ≤ thi * (nlo + d))
    (hlo1 : lo ≤ d + (slo - 2 * d * (2 * (thi - thi ^ 3 / 3 + thi ^ 5 / 5 - thi ^ 7 / 7 + thi ^ 9 / 9))) / (2 * (3.141592 : ℝ)))
    (hlo2 : lo ≤ d + (slo - 2 * d * (2 * (thi - thi ^ 3 / 3 + thi ^ 5 / 5 - thi ^ 7 / 7 + thi ^ 9 / 9))) / (2 * (3.141593 : ℝ)))
    (hhi1 : d + (shi - 2 * d * (2 * (tlo - tlo ^ 3 / 3 + tlo ^ 5 / 5 - tlo ^ 7 / 7 + tlo ^ 9 / 9 - tlo ^ 11 / 11))) / (2 * (3.141592 : ℝ)) ≤ hi)
    (hhi2 : d + (shi - 2 * d * (2 * (tlo - tlo ^ 3 / 3 + tlo ^ 5 / 5 - tlo ^ 7 / 7 + tlo ^ 9 / 9 - tlo ^ 11 / 11))) / (2 * (3.141593 : ℝ)) ≤ hi) :
    lo ≤ ntkK d nxy2 ∧ ntkK d nxy2 ≤ hi := by
  have hs_lo : slo ≤ Real.sqrt (nxy2 - d ^ 2) := (Real.le_sqrt hslo0 hs2).mpr hslo
  have hs_hi : Real.sqrt (nxy2 - d ^ 2) ≤ shi := Real.sqrt_le_iff.mpr ⟨hshi0, hshi⟩
  have hn_lo : nlo ≤ Real.sqrt nxy2 := (Real.le_sqrt hnlo0 (by nlinarith)).mpr hnlo
  have hn_hi : Real.sqrt nxy2 ≤ nhi := Real.sqrt_le_iff.mpr ⟨hnhi0, hnhi⟩
  set t := Real.sqrt (nxy2 - d ^ 2) / (Real.sqrt nxy2 + d)
  have ht_lo : tlo ≤ t := by
    rw [le_div_iff₀ (by linarith [Real.sqrt_nonneg nxy2])]
    nlinarith
  have ht_hi : t ≤ thi := by
    rw [div_le_iff₀ (by linarith [Real.sqrt_nonneg nxy2])]
    nlinarith
  have ht_nn : 0 ≤ t := le_trans htlo0 ht_lo
  have hthi_nn : 0 ≤ thi := le_trans ht_nn ht_hi
  have hat_lo : tlo - tlo ^ 3 / 3 + tlo ^ 5 / 5 - tlo ^ 7 / 7 + tlo ^ 9 / 9 - tlo ^ 11 / 11 ≤ Real.arctan t :=
    le_trans (arctan_taylor_bounds tlo htlo0).1 (Real.arctan_mono ht_lo)
  have hat_hi : Real.arctan t ≤ thi - thi ^ 3 / 3 + thi ^ 5 / 5 - thi ^ 7 / 7 + thi ^ 9 / 9 :=
    le_trans (Real.arctan_mono ht_hi) (arctan_taylor_bounds thi hthi_nn).2
  unfold ntkK
  rw [arccos_eq_two_arctan_half hd (by linarith)]
  set N := Real.sqrt (nxy2 - d ^ 2) - 2 * d * (2 * Real.arctan t)
  set Nlo := slo - 2 * d * (2 * (thi - thi ^ 3 / 3 + thi ^ 5 / 5 - thi ^ 7 / 7 + thi ^ 9 / 9))
  set Nhi := shi - 2 * d * (2 * (tlo - tlo ^ 3 / 3 + tlo ^ 5 / 5 - tlo ^ 7 / 7 + tlo ^ 9 / 9 - tlo ^ 11 / 11))
  have hNlo : Nlo ≤ N := by dsimp only [N, Nlo]; nlinarith
  have hNhi : N ≤ Nhi := by dsimp only [N, Nhi]; nlinarith
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  constructor
  · have h1 : Nlo / (2 * Real.pi) ≤ N / (2 * Real.pi) :=
      div_le_div_of_nonneg_right hNlo (by positivity)
    by_cases hsign : 0 ≤ Nlo
    · have h2 : Nlo / (2 * (3.141593 : ℝ)) ≤ Nlo / (2 * Real.pi) :=
        div_le_div_of_nonneg_left hsign (by positivity) (by linarith)
      linarith
    · push Not at hsign
      have h2 : Nlo / (2 * (3.141592 : ℝ)) ≤ Nlo / (2 * Real.pi) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith only [hsign, hpi_lo]
      linarith only [hlo1, h1, h2]
  · have h1 : N / (2 * Real.pi) ≤ Nhi / (2 * Real.pi) :=
      div_le_div_of_nonneg_right hNhi (by positivity)
    by_cases hsign : 0 ≤ Nhi
    · have h2 : Nhi / (2 * Real.pi) ≤ Nhi / (2 * (3.141592 : ℝ)) :=
        div_le_div_of_nonneg_left hsign (by norm_num) (by linarith only [hpi_lo])
      linarith only [hhi1, h1, h2]
    · push Not at hsign
      have h2 : Nhi / (2 * Real.pi) ≤ Nhi / (2 * (3.141593 : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hsign, hpi_hi]
      linarith only [hhi2, h1, h2]

/-- Theorem 8: Machine-checked NTK Gram-form certificates `D(0) < 6`, `D(1/2) < 6`, and `J < 85`. -/
theorem ntk_endpoint_certificates :
    -- `D(0) = ‖Φ(A) + Φ(B) - 2Φ(C) + 2Φ(0,1,0)‖^2 < 6`
    (36 + 2 * ntkK 3 12 - 4 * ntkK 2 12 - 4 * ntkK 5 36 +
      4 * ntkK 0 2 + 4 * ntkK 1 6 - 8 * ntkK 2 6 < 6) ∧
    -- `D(1/2) = ‖Φ(A) + Φ(B) - 2Φ(C) + Φ(1,2,0)‖^2 < 6`
    (37 + 2 * ntkK 3 12 - 4 * ntkK 2 12 - 4 * ntkK 5 36 +
      2 * ntkK 1 10 + 2 * ntkK 3 30 - 4 * ntkK 5 30 < 6) ∧
    -- `J = ‖2Φ(A) + Φ(B) - 9Φ(C) + 2Φ(F) + 7Φ(E)‖^2 < 85`
    (702 - 122 * ntkK 3 12 - 22 * ntkK 2 12 - 18 * ntkK 5 36 +
      8 * ntkK 5 52 + 4 * ntkK 12 156 - 36 * ntkK 11 156 +
      28 * ntkK 1 4 + 28 * ntkK 4 52 < 85) := by
  have hAB : (5551 / 2000 : ℝ) ≤ ntkK 3 12 ∧ ntkK 3 12 ≤ 13879 / 5000 :=
    ntkK_bounds (slo := 433 / 250) (shi := 17321 / 10000) (nlo := 34641 / 10000) (nhi := 17321 / 5000)
      (tlo := 2679 / 10000) (thi := 67 / 250)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hAC : (9209 / 5000 : ℝ) ≤ ntkK 2 12 ∧ ntkK 2 12 ≤ 18421 / 10000 :=
    ntkK_bounds (slo := 7071 / 2500) (shi := 5657 / 2000) (nlo := 34641 / 10000) (nhi := 17321 / 5000)
      (tlo := 647 / 1250) (thi := 5177 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hBC : (22977 / 5000 : ℝ) ≤ ntkK 5 36 ∧ ntkK 5 36 ≤ 22979 / 5000 :=
    ntkK_bounds (slo := 16583 / 5000) (shi := 33167 / 10000) (nlo := 6) (nhi := 6)
      (tlo := 603 / 2000) (thi := 377 / 1250)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hAZ0 : ntkK 0 2 ≤ 2251 / 10000 := by
    unfold ntkK
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero, mul_zero,
      zero_mul, zero_add]
    have hs2 : Real.sqrt 2 ≤ (14143 / 10000 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have h1 : Real.sqrt 2 / (2 * Real.pi) ≤ (14143 / 10000 : ℝ) / (2 * (3.141592 : ℝ)) :=
      div_le_div₀ (by norm_num) hs2 (by norm_num) (by linarith)
    linarith
  have hBZ0 : (9893 / 10000 : ℝ) ≤ ntkK 1 6 ∧ ntkK 1 6 ≤ 9899 / 10000 :=
    ntkK_bounds (slo := 559 / 250) (shi := 22361 / 10000) (nlo := 12247 / 5000) (nhi := 4899 / 2000)
      (tlo := 3241 / 5000) (thi := 6483 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hCZ0 : (18331 / 10000 : ℝ) ≤ ntkK 2 6 ∧ ntkK 2 6 ≤ 9167 / 5000 :=
    ntkK_bounds (slo := 7071 / 5000) (shi := 14143 / 10000) (nlo := 12247 / 5000) (nhi := 4899 / 2000)
      (tlo := 1589 / 5000) (thi := 3179 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hAZ1 : (10787 / 10000 : ℝ) ≤ ntkK 1 10 ∧ ntkK 1 10 ≤ 2701 / 2500 :=
    ntkK_bounds (slo := 3) (shi := 3) (nlo := 15811 / 5000) (nhi := 31623 / 10000)
      (tlo := 7207 / 10000) (thi := 901 / 1250)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hBZ1 : (13913 / 5000 : ℝ) ≤ ntkK 3 30 ∧ ntkK 3 30 ≤ 27831 / 10000 :=
    ntkK_bounds (slo := 1833 / 400) (shi := 22913 / 5000) (nlo := 13693 / 2500) (nhi := 54773 / 10000)
      (tlo := 1081 / 2000) (thi := 2703 / 5000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hCZ1 : (46863 / 10000 : ℝ) ≤ ntkK 5 30 ∧ ntkK 5 30 ≤ 46867 / 10000 :=
    ntkK_bounds (slo := 559 / 250) (shi := 22361 / 10000) (nlo := 13693 / 2500) (nhi := 54773 / 10000)
      (tlo := 1067 / 5000) (thi := 427 / 2000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hAF : (45461 / 10000 : ℝ) ≤ ntkK 5 52 ∧ ntkK 5 52 ≤ 9093 / 2000 :=
    ntkK_bounds (slo := 51961 / 10000) (shi := 25981 / 5000) (nlo := 72111 / 10000) (nhi := 4507 / 625)
      (tlo := 851 / 2000) (thi := 266 / 625)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hBF : (57387 / 5000 : ℝ) ≤ ntkK 12 156 ∧ ntkK 12 156 ≤ 114783 / 10000 :=
    ntkK_bounds (slo := 34641 / 10000) (shi := 17321 / 5000) (nlo := 124899 / 10000) (nhi := 1249 / 100)
      (tlo := 707 / 5000) (thi := 283 / 2000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hCF : (20427 / 2000 : ℝ) ≤ ntkK 11 156 ∧ ntkK 11 156 ≤ 51071 / 5000 :=
    ntkK_bounds (slo := 1479 / 250) (shi := 59161 / 10000) (nlo := 124899 / 10000) (nhi := 1249 / 100)
      (tlo := 1259 / 5000) (thi := 2519 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hAE : (9421 / 10000 : ℝ) ≤ ntkK 1 4 ∧ ntkK 1 4 ≤ 589 / 625 :=
    ntkK_bounds (slo := 433 / 250) (shi := 17321 / 10000) (nlo := 2) (nhi := 2)
      (tlo := 5773 / 10000) (thi := 2887 / 5000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hFE : (37033 / 10000 : ℝ) ≤ ntkK 4 52 ∧ ntkK 4 52 ≤ 37039 / 10000 :=
    ntkK_bounds (slo := 6) (shi := 6) (nlo := 72111 / 10000) (nhi := 4507 / 625)
      (tlo := 5351 / 10000) (thi := 669 / 1250)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Theorem 9: Combining `R^2 < 23/10` with `D < 6` and `J < 85` proves
    `f_*(1, p, 0) < -p / 8` for all real `p ≥ 2` and `f_*(1, 1, 0) < 0`. -/
theorem svm_unseen_negative (R D J p f_p f_E : ℝ)
    (hR0 : 0 ≤ R) (hR2 : R ^ 2 < 23 / 10)
    (hD0 : 0 ≤ D) (hD : D < 6)
    (hJ0 : 0 ≤ J) (hJ : J < 85)
    (hp : 2 ≤ p)
    (hdual_p : 4 + (2 / p) * f_p ≤ R * Real.sqrt D)
    (hdual_E : 14 + 7 * f_E ≤ R * Real.sqrt J) :
    f_p < -p / 8 ∧ f_E < 0 := by
  constructor
  · have hprod : R * Real.sqrt D < 15 / 4 := by
      have hsq : (R * Real.sqrt D) ^ 2 < (15 / 4 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hD0]
        nlinarith
      have hnn : 0 ≤ R * Real.sqrt D := mul_nonneg hR0 (Real.sqrt_nonneg _)
      nlinarith
    have h1 : (2 / p) * f_p < -1 / 4 := by linarith
    have hp_pos : 0 < p := by linarith
    have h2 : f_p * 2 < (-1 / 4) * p := by
      have := mul_lt_mul_of_pos_right h1 hp_pos
      have heq : 2 / p * f_p * p = f_p * 2 := by field_simp [ne_of_gt hp_pos]
      linarith
    linarith
  · have hprod : R * Real.sqrt J < 14 := by
      have hsq : (R * Real.sqrt J) ^ 2 < (14 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hJ0]
        nlinarith
      have hnn : 0 ≤ R * Real.sqrt J := mul_nonneg hR0 (Real.sqrt_nonneg _)
      nlinarith
    linarith

/-- The minimum-norm solution of closed convex margin constraints in a real Hilbert
space exists and has negative probe scores. `C` denotes the unsigned feature of the
negative example, `P` the unscaled probe at position `p`. The two witness norms are
hypotheses here; the note derives them from the kernel and the scalar certificates. -/
theorem margin_optimizer_probe {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (S : Set H) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) (g A B C F E P : H) (p : ℝ) (hp : 2 ≤ p)
    (hg : g ∈ S) (hcost : ‖g‖ ^ 2 < 23 / 10)
    (hmargin : ∀ w ∈ S, 1 ≤ ⟪w, A⟫ ∧ 1 ≤ ⟪w, B⟫ ∧ ⟪w, C⟫ ≤ -1 ∧ 1 ≤ ⟪w, F⟫)
    (hD : ‖A + B - (2 : ℝ) • C + (2 / p) • P‖ ^ 2 < 6)
    (hJ : ‖(2 : ℝ) • A + B - (9 : ℝ) • C + (2 : ℝ) • F + (7 : ℝ) • E‖ ^ 2 < 85) :
    ∃ w ∈ S, (∀ v ∈ S, ‖w‖ ≤ ‖v‖) ∧ ⟪w, P⟫ < -p / 8 ∧ ⟪w, E⟫ < 0 := by
  obtain ⟨w, hw, hproj⟩ := exists_norm_eq_iInf_of_complete_convex
    (K := S) ⟨g, hg⟩ hclosed.isComplete hconv 0
  have hmin : ∀ v ∈ S, ‖w‖ ≤ ‖v‖ := by
    intro v hv
    have hu : (⨅ u : S, ‖(0 : H) - (u : H)‖) ≤ ‖(0 : H) - v‖ :=
      ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨v, hv⟩ : S)
    simpa using hproj.le.trans hu
  refine ⟨w, hw, hmin, ?_⟩
  obtain ⟨hA,hB,hC,hF⟩ := hmargin w hw
  have hR : ‖w‖ ^ 2 < 23 / 10 :=
    lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg w) (hmin g hg) 2) hcost
  refine svm_unseen_negative _ _ _ _ _ _ (norm_nonneg w) hR (sq_nonneg _) hD
    (sq_nonneg _) hJ hp ?_ ?_
  · rw [Real.sqrt_sq (norm_nonneg _)]
    apply le_trans _ (real_inner_le_norm w _)
    simp only [inner_add_right, inner_sub_right, inner_smul_right]
    linarith only [hA,hB,hC]
  · rw [Real.sqrt_sq (norm_nonneg _)]
    apply le_trans _ (real_inner_le_norm w _)
    simp only [inner_add_right, inner_sub_right, inner_smul_right]
    linarith only [hA,hB,hC,hF]

end MAISO90
