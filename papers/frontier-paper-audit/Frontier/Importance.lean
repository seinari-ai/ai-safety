import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Nguyen et al. (NeurIPS 2025), Theorem 1, equation (12). We compute actual
coordinate derivatives, with the importance weight *outside* the derivative. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace Frontier.IS
variable {Y : Type*} [Fintype Y]

/-- One prompt. Y indexes the common support. A scalar parameter can be any
coordinate or differentiable path in a multidimensional policy family. -/
structure At (p : Y → ℝ → ℝ) (q d : Y → ℝ) (t : ℝ) : Prop where
  ref : ∀ i, 0 < q i
  total : ∑ i, q i = 1
  live : ∀ i, 0 < p i t
  norm : ∀ᶠ u in 𝓝 t, ∑ i, p i u = 1
  grad : ∀ i, HasDerivAt (p i) (d i) t

def logRatio (p : Y → ℝ → ℝ) (q : Y → ℝ) (i : Y) (u : ℝ) := log (p i u / q i)

def halfSquare (p : Y → ℝ → ℝ) (q : Y → ℝ) (i j : Y) (u : ℝ) :=
  (logRatio p q i u - logRatio p q j u)^2 / 2

def kl (p : Y → ℝ → ℝ) (q : Y → ℝ) (u : ℝ) := ∑ i, p i u * logRatio p q i u

def weight (p : Y → ℝ → ℝ) (q : Y → ℝ) (t : ℝ) (i j : Y) := p i t / q i * (p j t / q j)

def weighted (p : Y → ℝ → ℝ) (q : Y → ℝ) (t : ℝ) (f : Y → Y → ℝ) :=
  ∑ i, ∑ j, q i * q j * (weight p q t i j * f i j)

def lhs (p : Y → ℝ → ℝ) (q : Y → ℝ) (t : ℝ) :=
  weighted p q t (fun i j => deriv (halfSquare p q i j) t)

variable {p : Y → ℝ → ℝ} {q d : Y → ℝ} {t : ℝ}

/-- The ordinary importance-sampling identity, for any integrand including
conditional expectations over labels, survives unchanged. -/
theorem change_of_law (h : ∀ i, 0 < q i) (p : Y → ℝ → ℝ) (t : ℝ) (f : Y → Y → ℝ) :
    weighted p q t f = ∑ i, ∑ j, p i t * p j t * f i j := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold weight
  have hi := (h i).ne'
  have hj := (h j).ne'
  field_simp

/-- Reordering the two draws by any preference-label rule leaves (12) unchanged. -/
theorem label_invariance (p : Y → ℝ → ℝ) (q : Y → ℝ) (t : ℝ) (a : Y → Y → ℝ) :
    weighted p q t (fun i j => a i j * deriv (halfSquare p q i j) t +
      (1 - a i j) * deriv (halfSquare p q j i) t) = lhs p q t := by
  unfold lhs
  congr 1
  funext i j
  have swap : halfSquare p q j i = halfSquare p q i j := by
    funext u
    unfold halfSquare
    rw [sub_sq_comm]
  rw [swap]
  ring

theorem At.tangent (h : At p q d t) : ∑ i, d i = 0 := by
  have hsum := HasDerivAt.fun_sum (u := univ) (fun i _ => h.grad i)
  exact (hsum.congr_of_eventuallyEq (show (fun _ => (1 : ℝ)) =ᶠ[𝓝 t] (fun u => ∑ i, p i u)
    from h.norm.mono fun _ e => e.symm)).unique (hasDerivAt_const _ _)

theorem At.log_grad (h : At p q d t) (i : Y) :
    HasDerivAt (logRatio p q i) (d i / p i t) t := by
  have hi := (h.live i).ne'
  have qi := (h.ref i).ne'
  have e : d i / p i t = d i / q i / (p i t / q i) := by field_simp
  rw [e]
  exact ((h.grad i).div_const (q i)).log (div_ne_zero hi qi)

theorem At.kl_grad (h : At p q d t) :
    HasDerivAt (kl p q) (∑ i, d i * logRatio p q i t) t := by
  have aux (i : Y) : HasDerivAt (fun u => p i u * logRatio p q i u)
      (d i * logRatio p q i t + d i) t := by
    have hi := (h.live i).ne'
    simpa only [mul_div_cancel₀ _ hi] using (h.grad i).fun_mul (h.log_grad i)
  have total := HasDerivAt.fun_sum (u := univ) (fun i _ => aux i)
  rw [sum_add_distrib, h.tangent, add_zero] at total
  exact total

theorem At.pair_grad (h : At p q d t) (i j : Y) :
    deriv (halfSquare p q i j) t =
      (logRatio p q i t - logRatio p q j t) * (d i / p i t - d j / p j t) := by
  have e := (((h.log_grad i).fun_sub (h.log_grad j)).fun_pow 2).div_const 2
  unfold halfSquare
  rw [e.deriv]
  norm_num
  ring

private theorem centered_sum (a d l : Y → ℝ) (ha : ∑ i, a i = 1) (hd : ∑ i, d i = 0) :
    (∑ i, ∑ j, (d i*l i*a j + a i*(d j*l j) - (a i*l i)*d j - d i*(a j*l j))) =
      2 * ∑ i, d i*l i := by
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ha, hd,
    mul_zero, zero_mul, sub_zero, mul_one, one_mul]
  ring

/-- The two diagonal terms each contribute a full reverse-KL gradient. -/
theorem corrected_gradient (h : At p q d t) : lhs p q t = 2 * deriv (kl p q) t := by
  rw [lhs, change_of_law h.ref, h.kl_grad.deriv]
  refine Eq.trans ?_ (centered_sum (fun i => p i t) d (fun i => logRatio p q i t)
    h.norm.self_of_nhds h.tangent)
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [h.pair_grad]
  have hi := (h.live i).ne'
  have hj := (h.live j).ne'
  field_simp
  ring

theorem eq12_iff_stationary (h : At p q d t) :
    lhs p q t = deriv (kl p q) t ↔ deriv (kl p q) t = 0 := by
  rw [corrected_gradient h]
  constructor <;> intro he <;> linarith

/-- For a finite prompt distribution the factor is the same; cancellation is
possible exactly at aggregate stationarity. -/
theorem prompts {X : Type*} [Fintype X] (μ : X → ℝ) {P : X → Y → ℝ → ℝ}
    {Q D : X → Y → ℝ} (h : ∀ x, At (P x) (Q x) (D x) t) :
    (∑ x, μ x * lhs (P x) (Q x) t) = 2 * ∑ x, μ x * deriv (kl (P x) (Q x)) t := by
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [corrected_gradient (h x)]
  ring

def coin (b : Bool) (u : ℝ) := if b then u else 1-u

def uniform (_ : Bool) : ℝ := 1/2

def velocity (b : Bool) : ℝ := if b then 1 else -1

theorem coin_at : At coin uniform velocity (3/4) := by
  constructor
  · intro i; norm_num [uniform]
  · norm_num [uniform, Fintype.sum_bool]
  · intro i; cases i <;> norm_num [coin]
  · exact Eventually.of_forall fun u => by simp [coin]
  · intro i
    cases i
    · exact (hasDerivAt_id' _).const_sub 1
    · exact hasDerivAt_id' _

theorem coin_kl : deriv (kl coin uniform) (3/4) = log 3 := by
  rw [coin_at.kl_grad.deriv, Fintype.sum_bool]
  norm_num [velocity, logRatio, coin, uniform]
  ring_nf
  simp [Real.log_div]

/-- Full common support, one prompt, two independent responses. -/
theorem nguyen_theorem1_counterexample :
    At coin uniform velocity (3/4) ∧ (∀ i, coin i (3/4) ≠ 0 ↔ uniform i ≠ 0) ∧
    deriv (kl coin uniform) (3/4) = log 3 ∧ lhs coin uniform (3/4) = 2 * log 3 ∧
    lhs coin uniform (3/4) ≠ deriv (kl coin uniform) (3/4) := by
  refine ⟨coin_at, fun i => iff_of_true (coin_at.live i).ne' (coin_at.ref i).ne', coin_kl,
    by rw [corrected_gradient coin_at, coin_kl], ?_⟩
  rw [ne_eq, eq12_iff_stationary coin_at, coin_kl]
  exact (log_pos (by norm_num : (1 : ℝ) < 3)).ne'

/-- Half of the stated estimator is the unique constant rescaling valid uniformly. -/
theorem unique_scaling (c : ℝ) :
    (∀ (p : Bool → ℝ → ℝ) (q d : Bool → ℝ) (t : ℝ), At p q d t →
      c * lhs p q t = deriv (kl p q) t) ↔ c = 1/2 := by
  constructor
  · intro hall
    have e := hall _ _ _ _ coin_at
    rw [corrected_gradient coin_at, coin_kl] at e
    apply mul_right_cancel₀ (log_pos (by norm_num : (1 : ℝ) < 3)).ne'
    linarith
  · rintro rfl p q d t h
    rw [corrected_gradient h]
    ring

end Frontier.IS
