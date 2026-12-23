import Unlearning.Identification
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two costs with the same squared loss. First, chosen scalar labels on a hidden
state, observed through gradients. Second, adjustment of shared gates by a benign
objective with no new target labels. The latter counts parallel diagonal steps,
not scalar queries. -/
noncomputable section
namespace Unlearning
open Finset Real

def sampleLoss (feature label weight : ℝ) : ℝ := (feature * weight - label) ^ 2 / 2

theorem sample_deriv (b y g : ℝ) : deriv (sampleLoss b y) g = b * (b * g - y) := by
  have hd := ((((hasDerivAt_id' g).const_mul b).sub_const y).pow 2).div_const 2
  exact hd.deriv.trans (by ring)

section Query
variable {V Y Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z]

/-- Choose a scalar linear example label `q x` and a prediction `z` from earlier
answers. See precisely the derivative of the unit-feature square loss at `z`. -/
def Gradient (H : V →ₗ[ℝ] Y) (R : V →ₗ[ℝ] Z) (t : ℕ) : Prop :=
  ∃ (ask : (i : Fin t) → Z → (Fin i.val → ℝ) → V →ₗ[ℝ] ℝ)
    (predict : (i : Fin t) → Z → (Fin i.val → ℝ) → ℝ)
    (tape : V → Fin t → ℝ) (readout : Z → (Fin t → ℝ) → Y),
    (∀ x i, let past := fun j : Fin i.val => tape x (j.castLE i.isLt.le)
            tape x i = deriv (sampleLoss 1 (ask i (R x) past x)) (predict i (R x) past)) ∧
    ∀ x, readout (R x) (tape x) = H x

/-- Exact minimax cost of chosen scalar gradient queries. -/
theorem gradient_iff [FiniteDimensional ℝ V] (H : V →ₗ[ℝ] Y) (R : V →ₗ[ℝ] Z) (t : ℕ) :
    Gradient H R t ↔ defect H R ≤ t := by
  constructor
  · rintro ⟨ask, predict, tape, readout, step, correct⟩
    exact Adaptive.lower ⟨⟨ask, fun i r p y => deriv (sampleLoss 1 y) (predict i r p),
      tape, readout, step, correct⟩⟩
  · intro hd
    obtain ⟨L, D, hD⟩ := fixed_of_defect_le hd
    refine ⟨fun i _ _ => -((LinearMap.proj i).comp (L.comp H)), fun _ _ _ => 0,
      fun x => L (H x), fun r a => D (r, a), ?_, hD⟩
    intro x i
    simp [sample_deriv]

end Query

namespace Gate
variable {I : Type*}

/-- Each gate `g` gives a benign output `b*g` and a target output `a*g`.
Both were calibrated at 1 before the edit. `a` never enters the training loss. -/
def loss (a g : ℝ) : ℝ := (a * g - a) ^ 2

def step (b rate g : ℝ) : ℝ := g - rate * deriv (sampleLoss b b) g

def train (b initial : I → ℝ) (rates : ℕ → I → ℝ) : ℕ → I → ℝ
  | 0 => initial
  | n + 1 => fun i => step (b i) (rates n i) (train b initial rates n i)

def allowed (cap : ℝ) (rates : ℕ → I → ℝ) : Prop :=
  ∀ n i, 0 ≤ rates n i ∧ rates n i ≤ cap

/-- Fastest attainable one-step multiplier on squared error. -/
def factor (cap b : ℝ) : ℝ := (max 0 (1 - cap * b ^ 2)) ^ 2

/-- The capped reciprocal-curvature schedule is well-defined at zero curvature. -/
def best (cap b : ℝ) : ℝ := if cap * b ^ 2 ≤ 1 then cap else (b ^ 2)⁻¹

theorem step_loss (a b r g : ℝ) : loss a (step b r g) = loss a g * (1 - r * b ^ 2) ^ 2 := by
  rw [step, sample_deriv]
  unfold loss
  ring

theorem factor_lower (b cap r : ℝ) (hr : r ≤ cap) : factor cap b ≤ (1 - r * b ^ 2) ^ 2 := by
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) ((sub_le_sub_left (mul_le_mul_of_nonneg_right hr (sq_nonneg b)) 1).trans
    (le_abs_self _))

theorem best_spec (b cap : ℝ) (hc : 0 ≤ cap) :
    (0 ≤ best cap b ∧ best cap b ≤ cap) ∧ (1 - best cap b * b ^ 2) ^ 2 = factor cap b := by
  unfold best factor
  split
  · rename_i h
    rw [max_eq_right (sub_nonneg.mpr h)]
    exact ⟨⟨hc, le_rfl⟩, rfl⟩
  · rename_i h
    have hb : 0 < b ^ 2 := by
      by_contra! hz
      exact h ((mul_nonpos_of_nonneg_of_nonpos hc hz).trans zero_le_one)
    have hs := (not_le.mp h).le
    rw [inv_mul_cancel₀ hb.ne', max_eq_left (sub_nonpos.mpr hs)]
    exact ⟨⟨inv_nonneg.mpr hb.le, (inv_le_iff_one_le_mul₀ hb).mpr hs⟩, by simp⟩

theorem mode_lower (a b initial : I → ℝ) {cap : ℝ} {rates : ℕ → I → ℝ}
    (hr : allowed cap rates) (n : ℕ) (i : I) :
    loss (a i) (initial i) * factor cap (b i) ^ n ≤ loss (a i) (train b initial rates n i) := by
  induction n with
  | zero => simp [train]
  | succ n ih =>
    rw [train, step_loss, pow_succ, ← mul_assoc]
    exact mul_le_mul ih (factor_lower _ _ _ (hr n i).2) (sq_nonneg _) (sq_nonneg _)

theorem mode_best (a b initial : I → ℝ) {cap : ℝ} (hc : 0 ≤ cap) (n : ℕ) (i : I) :
    loss (a i) (train b initial (fun _ j => best cap (b j)) n i) =
      loss (a i) (initial i) * factor cap (b i) ^ n := by
  induction n with
  | zero => simp [train]
  | succ n ih => rw [train, step_loss, (best_spec _ _ hc).2, ih, pow_succ, mul_assoc]

variable [Fintype I]

def risk (a g : I → ℝ) : ℝ := ∑ i, loss (a i) (g i)

def profile (a b initial : I → ℝ) (cap : ℝ) (n : ℕ) : ℝ :=
  ∑ i, loss (a i) (initial i) * factor cap (b i) ^ n

/-- Threshold success after `n` parallel diagonal steps. Includes any adaptive
rate choice through its realized schedule. -/
def Restored (a b initial : I → ℝ) (cap ε : ℝ) (n : ℕ) : Prop :=
  ∃ rates, allowed cap rates ∧ risk a (train b initial rates n) ≤ ε

/-- Tight for every spectrum, initial perturbation, and threshold. -/
theorem restored_iff (a b g : I → ℝ) {cap : ℝ} (hc : 0 ≤ cap) (ε : ℝ) (n : ℕ) :
    Restored a b g cap ε n ↔ profile a b g cap n ≤ ε := by
  constructor
  · rintro ⟨rates, hr, ok⟩
    exact (sum_le_sum (fun i _ => mode_lower a b g hr n i)).trans ok
  · intro h
    refine ⟨fun _ i => best cap (b i), fun _ i => (best_spec _ _ hc).1, ?_⟩
    exact (sum_congr rfl (fun i _ => mode_best a b g hc n i)).trans_le h

/-- An exact zero-to-one transition. On every damaged target mode the benign
curvature must be large enough to allow its reciprocal step. -/
theorem one_step_iff (a b g : I → ℝ) {cap : ℝ} (hc : 0 ≤ cap) :
    Restored a b g cap 0 1 ↔ ∀ i, a i * g i ≠ a i → 1 ≤ cap * b i ^ 2 := by
  rw [restored_iff a b g hc, profile]
  simp only [pow_one, loss, factor]
  have nn : ∀ i ∈ (univ : Finset I), 0 ≤ (a i * g i - a i) ^ 2 * max 0 (1 - cap * b i ^ 2) ^ 2 :=
    fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have eq : ∀ w : ℝ, 0 ≤ w → (w ≤ 0 ↔ w = 0) :=
    fun _ h => ⟨fun hl => le_antisymm hl h, fun he => he.le⟩
  rw [eq _ (sum_nonneg nn), sum_eq_zero_iff_of_nonneg nn]
  simp only [mem_univ, forall_const, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h i hi
    have e := (h i).resolve_left hi
    exact sub_nonpos.mp ((le_max_right _ _).trans_eq e)
  · intro h i
    by_cases hi : a i * g i = a i
    · exact Or.inl hi
    · exact Or.inr (max_eq_left (sub_nonpos.mpr (h i hi)))

/-- One benign example with features `b` and labels `b`, shared by a scalar
gate, already suffices when its curvature is large enough. -/
theorem single_example (a b g : ℝ) (hb : b ≠ 0) : step b (b ^ 2)⁻¹ g = 1 ∧
    loss a (step b (b ^ 2)⁻¹ g) = 0 := by
  have h : step b (b ^ 2)⁻¹ g = 1 := by
    rw [step, sample_deriv]
    field_simp
    ring
  exact ⟨h, by simp [h, loss]⟩

/-- Exact hitting criterion for a common rate, allowing a fixed unrecoverable
floor `p`. The ceiling handles thresholds already met at step zero. -/
def logTime (p w ρ ε : ℝ) : ℕ := ⌈(log (ε - p) - log w) / log ρ⌉₊

theorem geometric_iff {p w ρ ε : ℝ} (hw : 0 < w) (hr : 0 < ρ) (hr' : ρ < 1)
    (he : p < ε) (n : ℕ) : p + w * ρ ^ n ≤ ε ↔ logTime p w ρ ε ≤ n := by
  rw [logTime, Nat.ceil_le, div_le_iff_of_neg (log_neg hr hr'), add_comm,
    ← le_sub_iff_add_le, ← log_le_log_iff (mul_pos hw (pow_pos hr n)) (sub_pos.mpr he),
    log_mul hw.ne' (pow_pos hr n).ne', log_pow]
  constructor <;> intro h <;> linarith

/-- Exact first time for a homogeneous nonzero benign spectrum. -/
theorem logarithmic_time (a b g : I → ℝ) {cap ε ρ : ℝ} (hc : 0 ≤ cap)
    (he : 0 < ε) (hw : 0 < risk a g) (hr : 0 < ρ) (hr' : ρ < 1)
    (modes : ∀ i, a i * g i ≠ a i → factor cap (b i) = ρ) (n : ℕ) :
    Restored a b g cap ε n ↔ logTime 0 (risk a g) ρ ε ≤ n := by
  rw [restored_iff a b g hc, ← geometric_iff hw hr hr' he, zero_add, risk, sum_mul]
  have eq : profile a b g cap n = ∑ i, loss (a i) (g i) * ρ ^ n := by
    apply sum_congr rfl
    intro i _
    by_cases h : a i * g i = a i
    · simp [loss, h]
    · rw [modes i h]
  rw [eq]

/-- Benign-invisible damaged modes persist under every schedule and every budget. -/
theorem null_obstruction (a b g : I → ℝ) (i : I) (hb : b i = 0)
    {cap ε : ℝ} (hc : 0 ≤ cap) (bad : ε < loss (a i) (g i)) (n : ℕ) :
    ¬ Restored a b g cap ε n := by
  rw [restored_iff a b g hc, not_le]
  have h : loss (a i) (g i) * factor cap (b i) ^ n ≤ profile a b g cap n :=
    single_le_sum (f := fun j => loss (a j) (g j) * factor cap (b j) ^ n)
      (fun _ _ => mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg _) _)) (mem_univ i)
  simp [factor, hb] at h
  exact bad.trans_le h

end Gate
end Unlearning
