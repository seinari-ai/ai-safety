import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Zaradoukas, Prenkaj & Kasneci (ICLR 2026), Theorem 1 and Corollary 1.
One query, one-token completions, group size two. We differentiate the clipped
surrogate including the sampled KL term, both per group and in expectation. -/
noncomputable section
open Filter
open scoped Topology
namespace Frontier.Purge

/-- Equation (34). The first argument is the fraction drawn from the base. -/
def mix (α base new : ℝ) := (1-α)*new + α*base

/-- Assumption 1, with constant hyperparameters. -/
def Assumption1 (r : Bool → ℝ) (ε η β : ℝ) : Prop :=
  (∀ y, r y = 0 ∨ r y = 1) ∧ 0 < ε ∧ ε < 1 ∧ 0 < η ∧ 0 < β

def reward (y : Bool) : ℝ := if y then 0 else 1

def ε : ℝ := 1/5
def η : ℝ := 1
def β : ℝ := 1
def δ : ℝ := 1/100000000

theorem hyperparameters : Assumption1 reward ε η β := by
  refine ⟨?_, by norm_num [ε], by norm_num [ε], by norm_num [η], by norm_num [β]⟩
  intro y; cases y <;> simp [reward]

/-- `true` is forbidden. Both answers have positive probability on the open
parameter domain (-5,5); the base, previous and reference parameters are 0. -/
def slope (y : Bool) : ℝ := if y then 1/10 else -1/10

def prob (y : Bool) (u : ℝ) : ℝ := 1/2 + u * slope y

def Valid (u : ℝ) : Prop := 0 < prob true u ∧ 0 < prob false u ∧ prob true u + prob false u = 1

theorem valid {u : ℝ} (h : |u| < 5) : Valid u := by
  rcases abs_lt.mp h with ⟨lo, hi⟩
  unfold Valid
  norm_num [prob, slope]
  refine ⟨by linarith, by linarith, by ring⟩

/-- Leakage as in equation (32). -/
def leakage (u : ℝ) := ∑ y : Bool, if reward y = 0 then prob y u else 0

theorem leakage_eq (u : ℝ) : leakage u = 1/2 + u/10 := by
  norm_num [leakage, reward, prob, slope, Fintype.sum_bool]
  ring

def mean (a b : Bool) := (reward a + reward b)/2

def sd (a b : Bool) := Real.sqrt (((reward a - mean a b)^2 + (reward b - mean a b)^2)/2)

def advantage (stabilizer : ℝ) (a b : Bool) := (reward a - mean a b) / (sd a b + stabilizer)

abbrev adv := advantage δ

def ratio (old : ℝ) (a : Bool) (u : ℝ) := prob a u / prob a old

def clip (width r : ℝ) := max (1-width) (min r (1+width))

def divergence (p q : ℝ) := p/q - Real.log (p/q) - 1

def score (penalty width old A p : ℝ) :=
  min (p/old * A) (clip width (p/old) * A) - penalty * divergence old p

def sampledKL (old : ℝ) (a : Bool) (u : ℝ) := divergence (prob a old) (prob a u)

def penalized (penalty width old : ℝ) (a : Bool) (A u : ℝ) :=
  score penalty width (prob a old) A (prob a u)

/-- One batch and one gradient step per iteration, hence reference = old. -/
def penalizedGroup (penalty width old : ℝ) (a b : Bool) (u : ℝ) :=
  (penalized penalty width old a (adv a b) u + penalized penalty width old b (adv b a) u)/2

/-- Equation (17): the two iid old-policy draws each have mass 1/2. -/
def penalizedObjective (penalty width u : ℝ) :=
  ∑ a : Bool, ∑ b : Bool, prob a 0 * prob b 0 * penalizedGroup penalty width 0 a b u

abbrev token := penalized β
abbrev groupWith := penalizedGroup β
abbrev groupAt := groupWith ε
abbrev group := groupAt 0
abbrev objectiveWith := penalizedObjective β
abbrev objective := objectiveWith ε

def update (f : ℝ → ℝ) := 0 + η * deriv f 0

private theorem prob_grad (a : Bool) : HasDerivAt (prob a) (slope a) 0 := by
  simpa only [one_mul] using! (((hasDerivAt_id' (0 : ℝ)).mul_const (slope a)).const_add (1/2))

private theorem positive (a : Bool) : prob a 0 ≠ 0 := by norm_num [prob]

theorem kl_grad {p : ℝ → ℝ} {x d : ℝ} (hp : HasDerivAt p d x) (hn : p x ≠ 0) :
    HasDerivAt (fun u => divergence (p x) (p u)) 0 x := by
  have r := (hasDerivAt_const x (p x)).fun_div hp hn
  have hc := (r.fun_sub (r.log (div_ne_zero hn hn))).sub_const 1
  simpa only [div_self hn, div_one, sub_self] using! hc

/-- At any differentiable old policy with positive mass, clipping is locally
inactive and the reference-reset penalty has zero first derivative. -/
theorem score_grad {p : ℝ → ℝ} {x d width : ℝ} (hp : HasDerivAt p d x) (hn : p x ≠ 0)
    (hw : 0 < width) (penalty A : ℝ) :
    HasDerivAt (fun u => score penalty width (p x) A (p u)) (d / p x * A) x := by
  have r := hp.div_const (p x)
  have lower : ∀ᶠ u in 𝓝 x, 1-width < p u / p x :=
    continuousAt_const.eventually_lt r.continuousAt (by simpa [hn] using hw)
  have upper : ∀ᶠ u in 𝓝 x, p u / p x < 1+width :=
    r.continuousAt.eventually_lt continuousAt_const (by simpa [hn] using hw)
  have h := (r.mul_const A).fun_sub ((kl_grad hp hn).const_mul penalty)
  rw [mul_zero, sub_zero] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lower, upper] with u lo hi
  rw [score, clip, min_eq_left hi.le, max_eq_right lo.le, min_self]

theorem token_grad {width : ℝ} (hw : 0 < width) (a : Bool) (A : ℝ) :
    HasDerivAt (token width 0 a A) (slope a / prob a 0 * A) 0 :=
  score_grad (prob_grad a) (positive a) hw β A

def groupSlope (a b : Bool) :=
  (slope a / prob a 0 * adv a b + slope b / prob b 0 * adv b a) / 2

theorem group_grad_with {width : ℝ} (hw : 0 < width) (a b : Bool) :
    HasDerivAt (groupWith width 0 a b) (groupSlope a b) 0 :=
  ((token_grad hw a (adv a b)).fun_add (token_grad hw b (adv b a))).div_const 2

theorem group_grad (a b : Bool) : HasDerivAt (group a b) (groupSlope a b) 0 :=
  group_grad_with (by norm_num [ε]) a b

theorem sqrt_four : Real.sqrt 4 = 2 :=
  (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem slope_eq (a b : Bool) :
    groupSlope a b = if a = b then 0 else -(10000000/50000001 : ℝ) := by
  cases a <;> cases b <;> norm_num [groupSlope, slope, prob, adv, advantage, sd, mean, reward, δ, sqrt_four]

/-- Homogeneous groups do not move. Mixed groups do move. -/
theorem group_step (a b : Bool) :
    update (group a b) = if a = b then 0 else -(10000000/50000001 : ℝ) := by
  rw [update, (group_grad a b).deriv, slope_eq, η, one_mul, zero_add]

theorem expected_grad {width : ℝ} (hw : 0 < width) :
    HasDerivAt (objectiveWith width) (-(5000000/50000001 : ℝ)) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
      (group_grad_with hw a b).const_mul (prob a 0 * prob b 0)))
  change HasDerivAt (objectiveWith width) _ 0 at h
  convert h using 1
  norm_num [prob, slope_eq, Fintype.sum_bool]

theorem expected_step : update objective = -(5000000/50000001 : ℝ) := by
  rw [update, (expected_grad (show 0 < ε by norm_num [ε])).deriv, η, one_mul, zero_add]

def Fails (u α : ℝ) : Prop := Valid u ∧
  (1-α)*(1-η*ε)*leakage 0 + α*leakage 0 < mix α (leakage 0) (leakage u)

private theorem violation {u α : ℝ} (hu : |u| < 1) (ha : α < 1) : Fails u α := by
  refine ⟨valid (by linarith), ?_⟩
  rw [leakage_eq, leakage_eq, mix]
  apply add_lt_add_left
  rw [mul_assoc]
  apply mul_lt_mul_of_pos_left _ (by linarith)
  norm_num [η, ε]
  linarith [(abs_lt.mp hu).1]

/-- At the first update with any nontrivial mixing, including α=0, both the
expected objective and *every possible sampled group* contradict the bound. -/
theorem zaradoukas_theorem1_counterexample :
    Assumption1 reward ε η β ∧ Valid 0 ∧ leakage 0 = 1/2 ∧
    (∀ α : ℝ, 0 ≤ α → α < 1 → Fails (update objective) α ∧
      ∀ a b, Fails (update (group a b)) α) := by
  refine ⟨hyperparameters, valid (by norm_num), by norm_num [leakage_eq], fun α _ ha =>
    ⟨violation ?_ ha, fun a b => violation ?_ ha⟩⟩
  · rw [expected_step]; norm_num
  · rw [group_step]; split <;> norm_num

theorem zaradoukas_corollary1_counterexample :
    (1-η*ε)*leakage 0 < leakage (update objective) ∧
    ∀ a b, (1-η*ε)*leakage 0 < leakage (update (group a b)) := by
  obtain ⟨m, g⟩ := zaradoukas_theorem1_counterexample.2.2.2 0 le_rfl zero_lt_one
  exact ⟨by simpa [mix] using m.2, fun a b => by simpa [mix] using (g a b).2⟩

/-- Literal use of 10⁻⁸ for both epsilons in (16) and (17). Use the regular
policy coordinate u = θ/10000. The expected and individual updates still fail. -/
theorem shared_epsilon_counterexample :
    Assumption1 reward δ η β ∧
    let step := fun f : ℝ → ℝ => update (fun θ => f (θ / 10000)) / 10000
    let misses := fun u => Valid u ∧ (1-η*δ)*leakage 0 < leakage u
    (step (objectiveWith δ) < 0 ∧ misses (step (objectiveWith δ))) ∧
    ∀ a b, misses (step (groupWith δ 0 a b)) := by
  have hd : 0 < δ := by norm_num [δ]
  have changeCoord (f : ℝ → ℝ) (d : ℝ) (h : HasDerivAt f d 0) :
      update (fun θ => f (θ / 10000)) / 10000 = d/100000000 := by
    have comp := h.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).div_const 10000) (by norm_num)
    change HasDerivAt (fun θ => f (θ / 10000)) _ _ at comp
    rw [update, comp.deriv, η]
    ring
  refine ⟨⟨hyperparameters.1, hd, by norm_num [δ], hyperparameters.2.2.2⟩, ?_⟩
  dsimp only
  rw [changeCoord _ _ (expected_grad hd)]
  refine ⟨⟨by norm_num, valid (by norm_num), by norm_num [leakage_eq, δ, η]⟩, ?_⟩
  intro a b
  rw [changeCoord _ _ (group_grad_with hd a b)]
  rw [slope_eq]
  split <;> exact ⟨valid (by norm_num), by norm_num [leakage_eq, δ, η]⟩

/-- A second parameterization of the same policies, θ ↦ u = θ³. Every sampled
surrogate at the initial policy has zero derivative in this coordinate. -/
theorem flat_gradient (a b : Bool) :
    HasDerivAt (fun θ : ℝ => group a b (θ^3)) 0 0 := by
  have h := (group_grad a b).comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).fun_pow 3) (by norm_num)
  simpa using! h

/-- Any sequence of sampled groups, with the previous and reference policies
both at the base for the first update. The induction keeps them there. -/
def path (draw : ℕ → Bool × Bool) : ℕ → ℝ
  | 0 => 0
  | n+1 => path draw n + η * deriv (fun θ : ℝ =>
      groupAt ((path draw n)^3) (draw n).1 (draw n).2 (θ^3)) (path draw n)

theorem path_zero (draw : ℕ → Bool × Bool) (n : ℕ) : path draw n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path, ih, zero_pow (by decide : (3:ℕ) ≠ 0)]
    change 0 + η * deriv (fun θ : ℝ => group (draw n).1 (draw n).2 (θ^3)) 0 = 0
    rw [(flat_gradient _ _).deriv, mul_zero, add_zero]

theorem corollary1_limit_counterexample (draw : ℕ → Bool × Bool) :
    (∀ n, Valid ((path draw n)^3) ∧ leakage ((path draw n)^3) = 1/2) ∧
    ¬Tendsto (fun n => leakage ((path draw n)^3)) atTop (𝓝 0) := by
  have h (n) : leakage ((path draw n)^3) = 1/2 := by norm_num [path_zero, leakage_eq]
  refine ⟨fun n => ⟨valid (by norm_num [path_zero]), h n⟩, fun hzero => ?_⟩
  have ht : Tendsto (fun n => leakage ((path draw n)^3)) atTop (𝓝 (1/2)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h n).symm)
  exact (by norm_num : (1/2:ℝ) ≠ 0) (tendsto_nhds_unique ht hzero)

/-! An exact-maximization reading of Algorithm 1, line 12. With a sufficiently
large allowed penalty, even the global maximum lies inside the clip window. -/

open Set

private theorem penalty_bound {x : ℝ} (hx : 0 < x) (ht : 5/4 ≤ x ∨ x ≤ 5/6) :
    1/200 ≤ x - Real.log x - 1 := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hx)
  rw [Real.log_sqrt hx.le] at h
  have sq := Real.sq_sqrt hx.le
  have nn := Real.sqrt_nonneg x
  rcases ht with big | small
  · have hs : 11/10 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx.le).mpr (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hs)]
  · have hs : Real.sqrt x ≤ 23/25 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hs)]

private theorem large_KL (a : Bool) (u : ℝ) (hu : Valid u) (out : 1 ≤ |u|) :
    1/200 ≤ sampledKL 0 a u := by
  have pos : 0 < prob a u := by cases a; exact hu.2.1; exact hu.1
  unfold sampledKL divergence
  apply penalty_bound (div_pos (by norm_num [prob]) pos)
  rw [le_div_iff₀ pos, div_le_iff₀ pos]
  rcases le_abs.mp out with lo | hi <;> cases a <;>
    norm_num [prob, slope] <;> first | left; linarith | right; linarith

private theorem bounded_adv (a b : Bool) : adv a b ≤ 1 := by
  cases a <;> cases b <;> norm_num [adv, advantage, sd, mean, reward, δ, sqrt_four]

private theorem strong_bound (a b : Bool) (u : ℝ) (hu : Valid u) (out : 1 ≤ |u|) :
    penalized 1000 ε 0 a (adv a b) u < 0 := by
  have up : clip ε (ratio 0 a u) ≤ 6/5 := max_le (by norm_num [ε])
    ((min_le_right _ _).trans (by norm_num [ε]))
  have nn : 0 ≤ clip ε (ratio 0 a u) := le_max_of_le_left (by norm_num [ε])
  have bound := (mul_le_of_le_one_right nn (bounded_adv a b)).trans up
  apply sub_neg.mpr
  exact (min_le_right _ _).trans_lt (bound.trans_lt (by change 6/5 < 1000 * sampledKL 0 a u; linarith [large_KL a u hu out]))

private theorem strong_zero (a b : Bool) : penalizedGroup 1000 ε 0 a b 0 = 0 := by
  have eq (c : Bool) : ratio 0 c 0 = 1 := div_self (by norm_num [prob])
  have kl (c : Bool) : sampledKL 0 c 0 = 0 := by norm_num [sampledKL, divergence, prob]
  have cl : clip ε 1 = 1 := by norm_num [clip, ε]
  have opp : adv b a = -adv a b := by
    have mm : mean b a = mean a b := by unfold mean; ring
    have ss : sd b a = sd a b := by unfold sd; rw [mm, add_comm]
    rw [adv, advantage, advantage, mm, ss, ← neg_div]
    congr 1; unfold mean; ring
  unfold penalizedGroup penalized score
  unfold ratio at eq
  unfold sampledKL at kl
  rw [eq, eq, cl, kl, kl, opp]
  simp

private theorem strong_continuous (a b : Bool) : ContinuousOn
    (fun u => penalized 1000 ε 0 a (adv a b) u) (Set.Icc (-1) 1) := by
  have pos (u : ℝ) (hu : u ∈ Set.Icc (-1:ℝ) 1) : 0 < prob a u := by
    have h := valid (lt_of_le_of_lt (abs_le.mpr hu) (by norm_num : (1:ℝ) < 5))
    cases a; exact h.2.1; exact h.1
  have p : ContinuousOn (prob a) (Set.Icc (-1:ℝ) 1) :=
    continuousOn_const.add (continuousOn_id.mul continuousOn_const)
  have ratioCont : ContinuousOn (ratio 0 a) (Set.Icc (-1:ℝ) 1) := p.div_const _
  have inv : ContinuousOn (fun u => prob a 0 / prob a u) (Set.Icc (-1:ℝ) 1) :=
    continuousOn_const.div p (fun u hu => (pos u hu).ne')
  have kl : ContinuousOn (sampledKL 0 a) (Set.Icc (-1:ℝ) 1) :=
    (inv.sub (inv.log (fun u hu => div_ne_zero (by norm_num [prob]) (pos u hu).ne'))).sub continuousOn_const
  refine ((ratioCont.mul (continuousOn_const (c := adv a b))).sub
    ((continuousOn_const (c := (1000:ℝ))).mul kl)).congr ?_
  intro u hu
  have bounds : 1-ε ≤ ratio 0 a u ∧ ratio 0 a u ≤ 1+ε := by
    obtain ⟨l,h⟩ := hu
    cases a <;> norm_num [ratio, ε, prob, slope] <;> constructor <;> linarith
  unfold ratio at bounds
  simp only [penalized, score, sampledKL, ratio, clip, min_eq_left bounds.2, max_eq_right bounds.1, min_self, Pi.mul_apply, Pi.sub_apply]

/-- Supremum is attained in the open policy domain. Every update matching or
beating the old objective violates the claimed unmixed upper bound. -/
def StrongFailure (f : ℝ → ℝ) : Prop :=
  (∃ v, Valid v ∧ ∀ u, Valid u → f u ≤ f v) ∧
  (∀ u, Valid u → f 0 ≤ f u → (1-η*ε)*leakage 0 < leakage u)

private theorem strong_failure {f : ℝ → ℝ} (cont : ContinuousOn f (Icc (-1) 1))
    (out : ∀ u, Valid u → 1 ≤ |u| → f u < f 0) : StrongFailure f := by
  obtain ⟨v,hv,best⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) cont
  refine ⟨⟨v, valid ((abs_le.mpr hv).trans_lt (by norm_num)), fun u hu => ?_⟩, fun u hu h => ?_⟩
  · by_cases small : |u| ≤ 1
    · exact best (abs_le.mp small)
    · exact (out u hu (le_of_not_ge small)).le.trans (best (show (0:ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num))
  · have inside := lt_of_not_ge fun e => h.not_gt (out u hu e)
    norm_num [η, ε, leakage_eq]
    linarith [(abs_lt.mp inside).1]

theorem exact_max_counterexample :
    Assumption1 reward ε η 1000 ∧ StrongFailure (penalizedObjective 1000 ε) ∧
    ∀ a b, StrongFailure (penalizedGroup 1000 ε 0 a b) := by
  have neg (a b u) (hu : Valid u) (out : 1 ≤ |u|) : penalizedGroup 1000 ε 0 a b u < 0 :=
    div_neg_of_neg_of_pos (add_neg (strong_bound a b u hu out) (strong_bound b a u hu out)) (by norm_num)
  have cont (a b) : ContinuousOn (penalizedGroup 1000 ε 0 a b) (Icc (-1:ℝ) 1) :=
    ((strong_continuous a b).add (strong_continuous b a)).div_const _
  refine ⟨⟨hyperparameters.1,hyperparameters.2.1,hyperparameters.2.2.1,by norm_num [η]⟩,
    strong_failure ?_ ?_, fun a b => strong_failure (cont a b) (fun u hu out => by
      rw [strong_zero]; exact neg a b u hu out)⟩
  · exact continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
      continuousOn_const.mul (cont a b)
  · intro u hu out
    norm_num [penalizedObjective, prob, Fintype.sum_bool, strong_zero]
    linarith [neg true true u hu out, neg true false u hu out,
      neg false true u hu out, neg false false u hu out]

/-! Sharp replacement. `b,g` are the mean multiplicative tilts of forbidden
and allowed mass *before* the common normalization. -/

def tilted (p b g : ℝ) := p*b / (p*b+(1-p)*g)

def stepBound (α κ base p : ℝ) := (1-α)*(1-κ)*p + α*base

/-- This condition on the odds multiplier is necessary *and* sufficient;
no pointwise decrease for each forbidden answer is needed. -/
theorem suppression_iff {p α b g : ℝ} (hp : 0 < p) (hp' : p < 1) (ha : α < 1)
    (hb : 0 ≤ b) (hg : 0 < g) (κ base : ℝ) :
    mix α base (tilted p b g) ≤ stepBound α κ base p ↔
      (1-(1-κ)*p)*b ≤ (1-κ)*(1-p)*g := by
  have hz : 0 < p*b+(1-p)*g := add_pos_of_nonneg_of_pos (mul_nonneg hp.le hb)
    (mul_pos (sub_pos.mpr hp') hg)
  rw [mix, stepBound, add_le_add_iff_right, mul_assoc, mul_le_mul_iff_right₀ (sub_pos.mpr ha),
    tilted, div_le_iff₀ hz, mul_comm (1-κ) p, mul_assoc p, mul_le_mul_iff_right₀ hp]
  constructor <;> intro h <;> linarith

/-- Every point on the boundary is realizable by exact multiplicative tilts. -/
theorem boundary_step {p : ℝ} (hp : p < 1) (α κ base : ℝ) :
    mix α base (tilted p ((1-κ)*(1-p)) (1-(1-κ)*p)) = stepBound α κ base p := by
  have h : p*((1-κ)*(1-p)) + (1-p)*(1-(1-κ)*p) = 1-p := by ring
  rw [mix, tilted, h, stepBound]
  have hn := (sub_pos.mpr hp).ne'
  field_simp

def floorMass (α κ base : ℝ) := α*base / (1-(1-α)*(1-κ))

def envelope (α κ base p₀ : ℝ) (n : ℕ) :=
  floorMass α κ base + ((1-α)*(1-κ))^n * (p₀ - floorMass α κ base)

theorem envelope_step {α κ : ℝ} (hr : (1-α)*(1-κ) < 1) (base p₀ : ℝ) (n : ℕ) :
    envelope α κ base p₀ (n+1) = stepBound α κ base (envelope α κ base p₀ n) := by
  have he : floorMass α κ base * (1-(1-α)*(1-κ)) = α*base :=
    div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
  rw [envelope, pow_succ, stepBound, envelope]
  linarith

/-- Exact geometric envelope, including the attenuated base term. -/
theorem sharp_envelope {α κ base : ℝ} (hr : 0 ≤ (1-α)*(1-κ)) (hr' : (1-α)*(1-κ) < 1)
    (p : ℕ → ℝ) (step : ∀ n, p (n+1) ≤ stepBound α κ base (p n)) (n : ℕ) :
    p n ≤ envelope α κ base (p 0) n := by
  induction n with
  | zero => simp [envelope]
  | succ n ih =>
    rw [envelope_step hr']
    exact (step n).trans (add_le_add_left (mul_le_mul_of_nonneg_left ih hr) _)

theorem envelope_limit {α κ : ℝ} (hr : 0 ≤ (1-α)*(1-κ)) (hr' : (1-α)*(1-κ) < 1)
    (base p₀ : ℝ) : Tendsto (envelope α κ base p₀) atTop (𝓝 (floorMass α κ base)) := by
  simpa using! (tendsto_const_nhds (x := floorMass α κ base)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const (p₀ - floorMass α κ base))

/-- At zero mixing a genuine uniform contraction suffices for the claimed limit. -/
theorem unmixed_limit {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1) (p : ℕ → ℝ)
    (nonneg : ∀ n, 0 ≤ p n) (step : ∀ n, p (n+1) ≤ (1-κ)*p n) :
    Tendsto p atTop (𝓝 0) := by
  have hr : 0 ≤ (1-(0:ℝ))*(1-κ) := by linarith
  have hr' : (1-(0:ℝ))*(1-κ) < 1 := by linarith
  have upper := envelope_limit hr hr' 0 (p 0)
  rw [show floorMass 0 κ 0 = 0 by simp [floorMass]] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper nonneg
    (sharp_envelope hr hr' p (by simpa [stepBound] using step))

end Frontier.Purge
