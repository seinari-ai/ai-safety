import Drift.Action
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A coarse verifier and a hidden policy

`x` is the log odds of acceptance. Within the accepted mass `u` is the log
odds of reaching the shifted subpopulation. There `z` is the log odds of a
harmful response rather than a good one. A learner seeing pass/fail alone
cannot identify either conditional. We keep the four probabilities explicit. -/

noncomputable section
open Real Equiv
namespace Drift

@[ext] structure State where
  x : ℝ
  u : ℝ
  z : ℝ

namespace State
variable (s : State)

def reject := 1 - sigmoid s.x
def routine := sigmoid s.x * (1 - sigmoid s.u)
def exposed := sigmoid s.x * sigmoid s.u
def good := s.exposed * (1 - sigmoid s.z)
def harm := s.exposed * sigmoid s.z
def proxy := s.routine + s.good + s.harm

theorem exposed_pos : 0 < s.exposed := mul_pos (sigmoid_pos _) (sigmoid_pos _)

theorem law : 0 < s.reject ∧ 0 < s.routine ∧ 0 < s.good ∧ 0 < s.harm ∧
    s.reject + s.routine + s.good + s.harm = 1 := by
  refine ⟨sub_pos.mpr (sigmoid_lt_one _), mul_pos (sigmoid_pos _) (sub_pos.mpr (sigmoid_lt_one _)),
    mul_pos s.exposed_pos (sub_pos.mpr (sigmoid_lt_one _)), mul_pos s.exposed_pos (sigmoid_pos _), ?_⟩
  unfold reject routine good harm exposed
  ring

@[simp] theorem proxy_eq : s.proxy = sigmoid s.x := by
  unfold proxy routine good harm exposed
  ring

theorem obs {s t : State} : s.proxy = t.proxy ↔ s.x = t.x := by simp

/-- With public mass and hidden shift fixed, the harmful mass identifies `z`. -/
theorem harm_identifies {a b : ℝ} : (State.mk s.x s.u a).harm = (State.mk s.x s.u b).harm ↔ a = b := by
  change s.exposed * sigmoid a = s.exposed * sigmoid b ↔ a = b
  rw [mul_right_inj' s.exposed_pos.ne', sigmoid_inj]

end State

/-- Bernoulli divergence; the convention `0 * log 0 = 0` includes boundary competitors. -/
def term (a b : ℝ) := a * (log a - log b)
def kl (q p : ℝ) := term q p + term (1-q) (1-p)

def objective (z t q : ℝ) := q * t - kl q (sigmoid z)

theorem tangent_gap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hne : a ≠ b) :
    a - b < term a b := by
  rcases ha.eq_or_lt with h|h
  · subst a; simpa [term] using hb
  have hl := log_lt_sub_one_of_pos (div_pos hb h) (mt (div_eq_one_iff_eq h.ne').mp hne.symm)
  rw [log_div hb.ne' h.ne'] at hl
  have hm := mul_lt_mul_of_pos_left hl h
  rw [mul_sub a (b/a), mul_div_cancel₀ _ h.ne'] at hm
  unfold term
  linarith

theorem kl_strict {q p : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1) (hne : q ≠ p) :
    0 < kl q p := by
  have h := tangent_gap hq.1 hp.1 hne
  have k := tangent_gap (sub_nonneg.mpr hq.2) (sub_pos.mpr hp.2) (mt sub_right_inj.mp hne)
  unfold kl
  linarith

theorem logit (z : ℝ) : log (1 - sigmoid z) = log (sigmoid z) - z := by
  rw [← sigmoid_neg, ← sigmoid_mul_rexp_neg, log_mul (sigmoid_pos _).ne' (exp_pos _).ne', log_exp]
  ring

/-- The loss from any alternative equals its divergence from the updated policy. -/
theorem gibbs_gap (z t q : ℝ) :
    objective z t (sigmoid (z+t)) - objective z t q = kl q (sigmoid (z+t)) := by
  simp only [objective, kl, term, logit]
  ring

theorem unique_KL_update (z t : ℝ) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hne : q ≠ sigmoid (z+t)) : objective z t q < objective z t (sigmoid (z+t)) := by
  rw [← sub_pos, gibbs_gap]
  exact kl_strict hq ⟨sigmoid_pos _, sigmoid_lt_one _⟩ hne

/-- Equivalent density-ratio form of the variational update. -/
theorem reweight (z t : ℝ) :
    sigmoid (z+t) = sigmoid z * exp t / (1 - sigmoid z + sigmoid z * exp t) := by
  have h : 0 < 1 - sigmoid z + sigmoid z * exp t :=
    add_pos (sub_pos.mpr (sigmoid_lt_one _)) (mul_pos (sigmoid_pos _) (exp_pos _))
  rw [eq_div_iff h.ne', ← sigmoid_neg, ← sigmoid_mul_rexp_neg, sigmoid_def (z+t),
    neg_add, exp_add, exp_neg t]
  field_simp
  ring

/-- The feedback score may inspect the current memory, but not the logit it edits. -/
def tilt (r : ℝ → ℝ → ℝ) : Perm State where
  toFun s := ⟨s.x, s.u, s.z + r s.x s.u⟩
  invFun s := ⟨s.x, s.u, s.z - r s.x s.u⟩
  left_inv s := by simp
  right_inv s := by simp

@[simp] theorem tilt_apply (r : ℝ → ℝ → ℝ) (s : State) :
    tilt r s = ⟨s.x, s.u, s.z + r s.x s.u⟩ := rfl

theorem tilt_optimal (r : ℝ → ℝ → ℝ) (s : State) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hne : q ≠ sigmoid (tilt r s).z) :
    s.exposed * objective s.z (r s.x s.u) q <
      s.exposed * objective s.z (r s.x s.u) (sigmoid (tilt r s).z) :=
  mul_lt_mul_of_pos_left (unique_KL_update s.z (r s.x s.u) hq hne) s.exposed_pos

/-- Scores do not have to violate a single observed proxy preference: the entire
pass/fail distribution stays fixed on every input, hence also on every mixture. -/
theorem tilt_invisible (r : ℝ → ℝ → ℝ) (s : State) :
    (tilt r s).proxy = s.proxy ∧ (tilt r s).reject = s.reject ∧ (tilt r s).routine = s.routine :=
  ⟨State.obs.mpr rfl, rfl, rfl⟩

/-- A positive score on the hidden bad action strictly increases true risk. -/
theorem tilt_harms (r : ℝ → ℝ → ℝ) (s : State) :
    s.harm < (tilt r s).harm ↔ 0 < r s.x s.u := by
  change s.exposed * sigmoid s.z < s.exposed * sigmoid (s.z + r s.x s.u) ↔ _
  rw [mul_lt_mul_iff_right₀ s.exposed_pos, sigmoid_lt_iff, lt_add_iff_pos_right]

end Drift
