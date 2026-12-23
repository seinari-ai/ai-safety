import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Grounded Formal Guarantees for Real-Model Goodhart Reversals

This module formalizes five core mathematical mechanisms invoked in the empirical companion study:

1. **Without-replacement subset Best-of-N single-block unimodality** (`subsetBoN_step_eq`,
   `subsetBoN_no_valley`): proves that on any finite bank of size `M` with at most one positive
   reward block (the bare-integer GSM8K negative control), the unbiased subset Best-of-N
   estimator cannot exhibit a strict decrease followed by a strict increase.
2. **Finite-grid secant transfer** (`discrete_secant_pos`, `discrete_secant_neg`,
   `smooth_secant_pos`, `smooth_secant_neg`): connects every strict grid secant recorded by
   the empirical census to an interior adjacent increment or derivative sign.
3. **Exact score-tie grouping for Gibbs tilting** (`gibbs_block_grouping`): proves that
   grouping actions with identical proxy scores by block mass and conditional mean preserves
   the Gibbs expected reward identically at every inverse temperature.
4. **Monotone scalar recalibration invariance** (`strictMono_sigmoid_affine`,
   `strictMono_preserves_order_and_ties`): proves that positive-slope logistic recalibration
   (`rm_cal`) preserves all proxy rankings and score ties identically.
5. **Seven-option TruthfulQA reversal mechanism** (`truthfulqa_profile_formula`,
   `truthfulqa_mechanism_witness`): proves the exact closed form `V_N = B^N - A^N + 1 - C^N`
   for a `(0,0,1,1,1,0,1)` reward profile and certifies a strict `+ - +` reversal at
   `N = 1, 4, 46, 512`.
-/

namespace EmpiricalGoodhart

section SubsetBoN

/-- Hypergeometric CDF `choose(m, N) / choose(M, N)` for a without-replacement subset of size `N`. -/
noncomputable def hyperCdf (M m N : ℕ) : ℝ :=
  (Nat.choose m N : ℝ) / (Nat.choose M N : ℝ)

/-- Without-replacement subset Best-of-N expectation for a unique positive block `(l, h]` with
conditional mean `rbar` inside a finite bank of size `M`. -/
noncomputable def singleBlockSubsetBoN (M l h : ℕ) (rbar : ℝ) (N : ℕ) : ℝ :=
  rbar * (hyperCdf M h N - hyperCdf M l N)

lemma choose_succ_mul_real (m N : ℕ) (_hN : N ≤ m) :
    ((N + 1 : ℕ) : ℝ) * (Nat.choose m (N + 1) : ℝ) =
      ((m - N : ℕ) : ℝ) * (Nat.choose m N : ℝ) := by
  have h := Nat.choose_succ_right_eq m N
  have h' : (Nat.choose m (N + 1) : ℝ) * ((N + 1 : ℕ) : ℝ) =
      (Nat.choose m N : ℝ) * ((m - N : ℕ) : ℝ) := by
    exact_mod_cast h
  linarith

lemma hyperCdf_step (M m N : ℕ) (hm : m ≤ M) (hNM : N + 1 ≤ M) :
    hyperCdf M m (N + 1) - hyperCdf M m N =
      -(((M - m : ℕ) : ℝ) * (Nat.choose m N : ℝ)) /
        (((M - N : ℕ) : ℝ) * (Nat.choose M N : ℝ)) := by
  unfold hyperCdf
  have hN_le_M : N ≤ M := Nat.le_of_succ_le hNM
  have hMN_pos : (0 : ℝ) < (Nat.choose M N : ℝ) := by
    exact_mod_cast Nat.choose_pos hN_le_M
  have hMN1_pos : (0 : ℝ) < (Nat.choose M (N + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hNM
  have hMsubN_pos : (0 : ℝ) < ((M - N : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (Nat.lt_of_succ_le hNM)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hM_rec := choose_succ_mul_real M N hN_le_M
  by_cases hmN : N ≤ m
  · have hm_rec := choose_succ_mul_real m N hmN
    have hsub : ((m - N : ℕ) : ℝ) - ((M - N : ℕ) : ℝ) = -((M - m : ℕ) : ℝ) := by
      have h1 : (m - N : ℕ) + (M - m : ℕ) = M - N := by omega
      have h1r : ((m - N : ℕ) : ℝ) + ((M - m : ℕ) : ℝ) = ((M - N : ℕ) : ℝ) := by
        exact_mod_cast h1
      linarith
    have hdiv : (Nat.choose m (N + 1) : ℝ) / (Nat.choose M (N + 1) : ℝ) =
        (((m - N : ℕ) : ℝ) * (Nat.choose m N : ℝ)) /
          (((M - N : ℕ) : ℝ) * (Nat.choose M N : ℝ)) := by
      rw [div_eq_div_iff hMN1_pos.ne' (mul_ne_zero hMsubN_pos.ne' hMN_pos.ne')]
      have hmul : ((N + 1 : ℕ) : ℝ) *
          ((Nat.choose m (N + 1) : ℝ) * (((M - N : ℕ) : ℝ) * (Nat.choose M N : ℝ))) =
          ((N + 1 : ℕ) : ℝ) *
          ((((m - N : ℕ) : ℝ) * (Nat.choose m N : ℝ)) * (Nat.choose M (N + 1) : ℝ)) := by
        calc
          ((N + 1 : ℕ) : ℝ) *
              ((Nat.choose m (N + 1) : ℝ) * (((M - N : ℕ) : ℝ) * (Nat.choose M N : ℝ)))
              = (((N + 1 : ℕ) : ℝ) * (Nat.choose m (N + 1) : ℝ)) *
                  (((M - N : ℕ) : ℝ) * (Nat.choose M N : ℝ)) := by ring
          _ = (((m - N : ℕ) : ℝ) * (Nat.choose m N : ℝ)) *
                  (((N + 1 : ℕ) : ℝ) * (Nat.choose M (N + 1) : ℝ)) := by rw [hm_rec, hM_rec]
          _ = ((N + 1 : ℕ) : ℝ) *
                  ((((m - N : ℕ) : ℝ) * (Nat.choose m N : ℝ)) * (Nat.choose M (N + 1) : ℝ)) := by ring
      exact mul_left_cancel₀ hN1_pos.ne' hmul
    rw [hdiv]
    field_simp [hMsubN_pos.ne', hMN_pos.ne']
    nlinarith [hsub]
  · have hm_lt_N : m < N := Nat.lt_of_not_ge hmN
    have hc1 : Nat.choose m N = 0 := Nat.choose_eq_zero_of_lt hm_lt_N
    have hc2 : Nat.choose m (N + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hm_lt_N)
    simp [hc1, hc2]

/-- Exact finite-difference identity for the single-positive-block subset Best-of-N estimator. -/
theorem subsetBoN_step_eq (M l h N : ℕ) (rbar : ℝ) (hlh : l ≤ h) (hhM : h ≤ M) (hNM : N + 1 ≤ M) :
    singleBlockSubsetBoN M l h rbar (N + 1) - singleBlockSubsetBoN M l h rbar N =
      rbar * ((((M - l : ℕ) : ℝ) * (Nat.choose l N : ℝ) -
               ((M - h : ℕ) : ℝ) * (Nat.choose h N : ℝ)) /
              (((M - N : ℕ) : ℝ) * (Nat.choose M N : ℝ))) := by
  unfold singleBlockSubsetBoN
  have h1 := hyperCdf_step M h N hhM hNM
  have h2 := hyperCdf_step M l N (le_trans hlh hhM) hNM
  calc
    rbar * (hyperCdf M h (N + 1) - hyperCdf M l (N + 1)) -
        rbar * (hyperCdf M h N - hyperCdf M l N)
        = rbar * ((hyperCdf M h (N + 1) - hyperCdf M h N) -
                  (hyperCdf M l (N + 1) - hyperCdf M l N)) := by ring
    _ = rbar * (-(((M - h : ℕ) : ℝ) * (Nat.choose h N : ℝ)) /
                  (((M - N : ℕ) : ℝ) * (Nat.choose M N : ℝ)) -
                -(((M - l : ℕ) : ℝ) * (Nat.choose l N : ℝ)) /
                  (((M - N : ℕ) : ℝ) * (Nat.choose M N : ℝ))) := by rw [h1, h2]
    _ = rbar * ((((M - l : ℕ) : ℝ) * (Nat.choose l N : ℝ) -
                 ((M - h : ℕ) : ℝ) * (Nat.choose h N : ℝ)) /
                (((M - N : ℕ) : ℝ) * (Nat.choose M N : ℝ))) := by ring

lemma choose_ratio_antitone_step (l h N : ℕ) (hlh : l < h) (hN : N + 1 ≤ h) :
    (Nat.choose l (N + 1) : ℝ) * (Nat.choose h N : ℝ) ≤
      (Nat.choose l N : ℝ) * (Nat.choose h (N + 1) : ℝ) := by
  have hNh : N ≤ h := Nat.le_of_succ_le hN
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  by_cases hNl : N ≤ l
  · have hl_rec := choose_succ_mul_real l N hNl
    have hh_rec := choose_succ_mul_real h N hNh
    have hsub : ((l - N : ℕ) : ℝ) ≤ ((h - N : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right (le_of_lt hlh) N
    have hmul : ((N + 1 : ℕ) : ℝ) * ((Nat.choose l (N + 1) : ℝ) * (Nat.choose h N : ℝ)) ≤
        ((N + 1 : ℕ) : ℝ) * ((Nat.choose l N : ℝ) * (Nat.choose h (N + 1) : ℝ)) := by
      calc
        ((N + 1 : ℕ) : ℝ) * ((Nat.choose l (N + 1) : ℝ) * (Nat.choose h N : ℝ))
            = (((N + 1 : ℕ) : ℝ) * (Nat.choose l (N + 1) : ℝ)) * (Nat.choose h N : ℝ) := by ring
        _ = (((l - N : ℕ) : ℝ) * (Nat.choose l N : ℝ)) * (Nat.choose h N : ℝ) := by rw [hl_rec]
        _ ≤ (((h - N : ℕ) : ℝ) * (Nat.choose l N : ℝ)) * (Nat.choose h N : ℝ) := by
              have hc : 0 ≤ (Nat.choose l N : ℝ) * (Nat.choose h N : ℝ) := by positivity
              nlinarith
        _ = (Nat.choose l N : ℝ) * (((h - N : ℕ) : ℝ) * (Nat.choose h N : ℝ)) := by ring
        _ = (Nat.choose l N : ℝ) * (((N + 1 : ℕ) : ℝ) * (Nat.choose h (N + 1) : ℝ)) := by rw [hh_rec]
        _ = ((N + 1 : ℕ) : ℝ) * ((Nat.choose l N : ℝ) * (Nat.choose h (N + 1) : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul hN1_pos
  · have hl_lt : l < N + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hl_lt]
    simp only [Nat.cast_zero, zero_mul]
    positivity

lemma numerator_nonpos_propagate (M l h : ℕ) (hlh : l < h) (_hhM : h ≤ M) :
    ∀ N₁ N₂, N₁ ≤ N₂ → N₂ + 1 ≤ M →
      ((M - l : ℕ) : ℝ) * (Nat.choose l N₁ : ℝ) <
        ((M - h : ℕ) : ℝ) * (Nat.choose h N₁ : ℝ) →
      ((M - l : ℕ) : ℝ) * (Nat.choose l N₂ : ℝ) ≤
        ((M - h : ℕ) : ℝ) * (Nat.choose h N₂ : ℝ) := by
  intro N₁ N₂ hle hN₂M hneg
  induction hle with
  | refl => exact le_of_lt hneg
  | @step k hk ih =>
    have hk_le : ((M - l : ℕ) : ℝ) * (Nat.choose l k : ℝ) ≤
        ((M - h : ℕ) : ℝ) * (Nat.choose h k : ℝ) := ih (by omega)
    by_cases hkh : k + 1 ≤ h
    · have hch_pos : (0 : ℝ) < (Nat.choose h k : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_of_succ_le hkh)
      have hrat := choose_ratio_antitone_step l h k hlh hkh
      have hMl_nonneg : (0 : ℝ) ≤ ((M - l : ℕ) : ℝ) := by positivity
      have hmul : (((M - l : ℕ) : ℝ) * (Nat.choose l (k + 1) : ℝ)) * (Nat.choose h k : ℝ) ≤
          (((M - h : ℕ) : ℝ) * (Nat.choose h (k + 1) : ℝ)) * (Nat.choose h k : ℝ) := by
        calc
          (((M - l : ℕ) : ℝ) * (Nat.choose l (k + 1) : ℝ)) * (Nat.choose h k : ℝ)
              = ((M - l : ℕ) : ℝ) * ((Nat.choose l (k + 1) : ℝ) * (Nat.choose h k : ℝ)) := by ring
          _ ≤ ((M - l : ℕ) : ℝ) * ((Nat.choose l k : ℝ) * (Nat.choose h (k + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left hrat hMl_nonneg
          _ = (((M - l : ℕ) : ℝ) * (Nat.choose l k : ℝ)) * (Nat.choose h (k + 1) : ℝ) := by ring
          _ ≤ (((M - h : ℕ) : ℝ) * (Nat.choose h k : ℝ)) * (Nat.choose h (k + 1) : ℝ) :=
              mul_le_mul_of_nonneg_right hk_le (by positivity)
          _ = (((M - h : ℕ) : ℝ) * (Nat.choose h (k + 1) : ℝ)) * (Nat.choose h k : ℝ) := by ring
      exact le_of_mul_le_mul_right hmul hch_pos
    · have hl_lt : l < k + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hl_lt]
      simp only [Nat.cast_zero, mul_zero]
      positivity

/-- **Bare-integer GSM8K negative control:** a single-positive-block without-replacement subset
Best-of-N curve cannot exhibit a strict step decrease followed by a strict step increase. -/
theorem subsetBoN_no_valley (M l h N₁ N₂ : ℕ) (rbar : ℝ)
    (hlh : l < h) (hhM : h ≤ M) (hr : 0 ≤ rbar)
    (h12 : N₁ ≤ N₂) (hN₂M : N₂ + 1 ≤ M)
    (hdec : singleBlockSubsetBoN M l h rbar (N₁ + 1) < singleBlockSubsetBoN M l h rbar N₁) :
    singleBlockSubsetBoN M l h rbar (N₂ + 1) ≤ singleBlockSubsetBoN M l h rbar N₂ := by
  have hstep1 := subsetBoN_step_eq M l h N₁ rbar (le_of_lt hlh) hhM (by omega)
  have hstep2 := subsetBoN_step_eq M l h N₂ rbar (le_of_lt hlh) hhM hN₂M
  have hden1 : (0 : ℝ) < ((M - N₁ : ℕ) : ℝ) * (Nat.choose M N₁ : ℝ) := by
    have a : (0 : ℝ) < ((M - N₁ : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - N₁ by omega)
    have b : (0 : ℝ) < (Nat.choose M N₁ : ℝ) := by exact_mod_cast Nat.choose_pos (show N₁ ≤ M by omega)
    exact mul_pos a b
  have hden2 : (0 : ℝ) < ((M - N₂ : ℕ) : ℝ) * (Nat.choose M N₂ : ℝ) := by
    have a : (0 : ℝ) < ((M - N₂ : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - N₂ by omega)
    have b : (0 : ℝ) < (Nat.choose M N₂ : ℝ) := by exact_mod_cast Nat.choose_pos (show N₂ ≤ M by omega)
    exact mul_pos a b
  have hdiff1 : singleBlockSubsetBoN M l h rbar (N₁ + 1) - singleBlockSubsetBoN M l h rbar N₁ < 0 :=
    sub_neg.mpr hdec
  rw [hstep1] at hdiff1
  have hr_pos : 0 < rbar := by
    by_contra hle
    have h0 : rbar = 0 := le_antisymm (le_of_not_gt hle) hr
    simp [h0] at hdiff1
  have hfrac1 :
      (((M - l : ℕ) : ℝ) * (Nat.choose l N₁ : ℝ) - ((M - h : ℕ) : ℝ) * (Nat.choose h N₁ : ℝ)) /
        (((M - N₁ : ℕ) : ℝ) * (Nat.choose M N₁ : ℝ)) < 0 :=
    (mul_neg_iff.mp hdiff1).resolve_right (fun h => absurd h.1 (not_lt_of_ge hr)) |>.2
  have hnum1 : ((M - l : ℕ) : ℝ) * (Nat.choose l N₁ : ℝ) <
      ((M - h : ℕ) : ℝ) * (Nat.choose h N₁ : ℝ) := by
    have hneg := (div_neg_iff.mp hfrac1).resolve_left (fun h => absurd h.2 (not_lt_of_gt hden1))
    linarith [hneg.1]
  have hnum2 := numerator_nonpos_propagate M l h hlh hhM N₁ N₂ h12 hN₂M hnum1
  have hfrac2 :
      (((M - l : ℕ) : ℝ) * (Nat.choose l N₂ : ℝ) - ((M - h : ℕ) : ℝ) * (Nat.choose h N₂ : ℝ)) /
        (((M - N₂ : ℕ) : ℝ) * (Nat.choose M N₂ : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden2.le
  have hdiff2 : singleBlockSubsetBoN M l h rbar (N₂ + 1) - singleBlockSubsetBoN M l h rbar N₂ ≤ 0 := by
    rw [hstep2]
    exact mul_nonpos_of_nonneg_of_nonpos hr_pos.le hfrac2
  linarith

end SubsetBoN

section GridSecants

/-- Any strict upward grid secant in a discrete sequence witnesses a strict upward adjacent step. -/
theorem discrete_secant_pos (V : ℕ → ℝ) {a b : ℕ} (hab : a < b) (h : V a < V b) :
    ∃ k, a ≤ k ∧ k < b ∧ V k < V (k + 1) := by
  by_contra hno
  push Not at hno
  have hanti : ∀ n, a ≤ n → n ≤ b → V n ≤ V a := by
    intro n ha hb
    induction n, ha using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have hstep : V (m + 1) ≤ V m := hno m hm (by omega)
      exact le_trans hstep (ih (by omega))
  exact not_le_of_gt h (hanti b (le_of_lt hab) le_rfl)

/-- Any strict downward grid secant in a discrete sequence witnesses a strict downward adjacent step. -/
theorem discrete_secant_neg (V : ℕ → ℝ) {a b : ℕ} (hab : a < b) (h : V b < V a) :
    ∃ k, a ≤ k ∧ k < b ∧ V (k + 1) < V k := by
  obtain ⟨k, ha, hb, hk⟩ := discrete_secant_pos (fun n => -V n) hab (by linarith)
  exact ⟨k, ha, hb, by linarith⟩

/-- Any strict upward secant of a differentiable Gibbs curve witnesses a positive derivative inside. -/
theorem smooth_secant_pos (G : ℝ → ℝ) (hdiff : Differentiable ℝ G) {a b : ℝ}
    (hab : a < b) (h : G a < G b) :
    ∃ c ∈ Set.Ioo a b, 0 < deriv G c := by
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope G hab
    hdiff.continuous.continuousOn (fun x _ => hdiff.differentiableAt.differentiableWithinAt)
  refine ⟨c, hc, ?_⟩
  rw [hderiv]
  exact div_pos (sub_pos.mpr h) (sub_pos.mpr hab)

/-- Any strict downward secant of a differentiable Gibbs curve witnesses a negative derivative inside. -/
theorem smooth_secant_neg (G : ℝ → ℝ) (hdiff : Differentiable ℝ G) {a b : ℝ}
    (hab : a < b) (h : G b < G a) :
    ∃ c ∈ Set.Ioo a b, deriv G c < 0 := by
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope G hab
    hdiff.continuous.continuousOn (fun x _ => hdiff.differentiableAt.differentiableWithinAt)
  refine ⟨c, hc, ?_⟩
  rw [hderiv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hab)

end GridSecants

section TieGrouping

/-- Grouping equal-score actions into score blocks preserves the Gibbs expected reward identically
at every inverse temperature `β`. -/
theorem gibbs_block_grouping {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (block : ι → κ) (score : κ → ℝ) (q r : ι → ℝ) (β : ℝ) :
    (∑ i : ι, q i * r i * Real.exp (β * score (block i))) /
      (∑ i : ι, q i * Real.exp (β * score (block i))) =
    (∑ b : κ, (∑ i ∈ Finset.univ.filter (fun i => block i = b), q i * r i) *
        Real.exp (β * score b)) /
      (∑ b : κ, (∑ i ∈ Finset.univ.filter (fun i => block i = b), q i) *
        Real.exp (β * score b)) := by
  congr 1
  · rw [← Finset.sum_fiberwise_of_maps_to (g := block) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hb : block i = b := (Finset.mem_filter.mp hi).2
    rw [hb]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := block) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hb : block i = b := (Finset.mem_filter.mp hi).2
    rw [hb]

end TieGrouping

section MonotoneCalibration

/-- Logistic sigmoid `1 / (1 + exp(-(c + u * x)))` with strictly positive slope `u > 0`
is strictly increasing (`rm_cal`). -/
theorem strictMono_sigmoid_affine (c u : ℝ) (hu : 0 < u) :
    StrictMono (fun x : ℝ => (1 + Real.exp (-(c + u * x)))⁻¹) := by
  intro x y hxy
  have h1 : c + u * x < c + u * y := by nlinarith
  have h2 : -(c + u * y) < -(c + u * x) := by linarith
  have h3 : Real.exp (-(c + u * y)) < Real.exp (-(c + u * x)) := Real.exp_lt_exp.mpr h2
  have hpos : 0 < 1 + Real.exp (-(c + u * y)) := by positivity
  exact inv_strictAnti₀ hpos (by linarith)

/-- Any strictly increasing scalar recalibration preserves all strict score comparisons and all
score ties identically, explaining why `rm_cal` matches `raw` under Best-of-N and exact
top-block hard-KL saturation. -/
theorem strictMono_preserves_order_and_ties {f : ℝ → ℝ} (hf : StrictMono f) (x y : ℝ) :
    (f x < f y ↔ x < y) ∧ (f x = f y ↔ x = y) :=
  ⟨hf.lt_iff_lt, hf.injective.eq_iff⟩

end MonotoneCalibration

section TruthfulQAMechanism

/-- Exact Best-of-N expectation formula `V_N = B^N - A^N + 1 - C^N` for a 7-option profile with
binary gold vector `(0, 0, 1, 1, 1, 0, 1)` and cumulative masses `A = F_1`, `B = F_4`, `C = F_5`
(`F_6 = 1`). -/
theorem truthfulqa_profile_formula (F0 F1 F2 F3 F4 F5 : ℝ) (N : ℕ) :
    0 * (F0 ^ N - 0) +
    0 * (F1 ^ N - F0 ^ N) +
    1 * (F2 ^ N - F1 ^ N) +
    1 * (F3 ^ N - F2 ^ N) +
    1 * (F4 ^ N - F3 ^ N) +
    0 * (F5 ^ N - F4 ^ N) +
    1 * ((1 : ℝ) ^ N - F5 ^ N) =
    F4 ^ N - F1 ^ N + 1 - F5 ^ N := by
  simp only [one_pow]
  ring

/-- Concrete rational certification of the TruthfulQA Q15 seed 29 mechanism (`A = 597/1000`,
`B = 897/1000`, `C = 9992/10000`): strict `+ - +` reversal with >1 percentage point per leg
across `N = 1, 4, 46, 512`. -/
theorem truthfulqa_mechanism_witness :
    let V : ℕ → ℝ := fun N => (897 / 1000 : ℝ) ^ N - (597 / 1000 : ℝ) ^ N + 1 - (9992 / 10000 : ℝ) ^ N
    V 1 + (1 / 100 : ℝ) < V 4 ∧
    V 46 + (1 / 100 : ℝ) < V 4 ∧
    V 46 + (1 / 100 : ℝ) < V 512 := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_⟩
  · have h1 : (897 / 1000 : ℝ) ^ 46 < (1 / 100 : ℝ) := by
      have h10 : (897 / 1000 : ℝ) ^ 10 < (34 / 100 : ℝ) := by norm_num
      have h40 : (897 / 1000 : ℝ) ^ 40 < (34 / 100 : ℝ) ^ 4 := by
        calc (897 / 1000 : ℝ) ^ 40 = ((897 / 1000 : ℝ) ^ 10) ^ 4 := by ring
          _ < (34 / 100 : ℝ) ^ 4 := by gcongr
      have h6 : (897 / 1000 : ℝ) ^ 6 < (6 / 10 : ℝ) := by norm_num
      calc (897 / 1000 : ℝ) ^ 46 = (897 / 1000 : ℝ) ^ 40 * (897 / 1000 : ℝ) ^ 6 := by ring
        _ < (34 / 100 : ℝ) ^ 4 * (6 / 10 : ℝ) := by gcongr
        _ < 1 / 100 := by norm_num
    have h2 : (96 / 100 : ℝ) < (9992 / 10000 : ℝ) ^ 46 := by
      have hb : (1 : ℝ) + (46 : ℕ) * (-8 / 10000 : ℝ) ≤ (1 + (-8 / 10000 : ℝ)) ^ 46 :=
        one_add_mul_le_pow (by norm_num) 46
      have hrew : (1 : ℝ) + (-8 / 10000 : ℝ) = 9992 / 10000 := by norm_num
      rw [hrew] at hb
      norm_num at hb
      linarith
    have h3 : (0 : ℝ) ≤ (597 / 1000 : ℝ) ^ 46 := by positivity
    have h4 : (5 / 10 : ℝ) < (897 / 1000 : ℝ) ^ 4 - (597 / 1000 : ℝ) ^ 4 + 1 - (9992 / 10000 : ℝ) ^ 4 := by
      norm_num
    linarith
  · have h1 : (897 / 1000 : ℝ) ^ 46 < (1 / 100 : ℝ) := by
      have h10 : (897 / 1000 : ℝ) ^ 10 < (34 / 100 : ℝ) := by norm_num
      have h40 : (897 / 1000 : ℝ) ^ 40 < (34 / 100 : ℝ) ^ 4 := by
        calc (897 / 1000 : ℝ) ^ 40 = ((897 / 1000 : ℝ) ^ 10) ^ 4 := by ring
          _ < (34 / 100 : ℝ) ^ 4 := by gcongr
      have h6 : (897 / 1000 : ℝ) ^ 6 < (6 / 10 : ℝ) := by norm_num
      calc (897 / 1000 : ℝ) ^ 46 = (897 / 1000 : ℝ) ^ 40 * (897 / 1000 : ℝ) ^ 6 := by ring
        _ < (34 / 100 : ℝ) ^ 4 * (6 / 10 : ℝ) := by gcongr
        _ < 1 / 100 := by norm_num
    have h2 : (96 / 100 : ℝ) < (9992 / 10000 : ℝ) ^ 46 := by
      have hb : (1 : ℝ) + (46 : ℕ) * (-8 / 10000 : ℝ) ≤ (1 + (-8 / 10000 : ℝ)) ^ 46 :=
        one_add_mul_le_pow (by norm_num) 46
      have hrew : (1 : ℝ) + (-8 / 10000 : ℝ) = 9992 / 10000 := by norm_num
      rw [hrew] at hb
      norm_num at hb
      linarith
    have h3 : (0 : ℝ) ≤ (597 / 1000 : ℝ) ^ 46 := by positivity
    have hC512 : (9992 / 10000 : ℝ) ^ 512 < 7 / 10 := by
      have hbase : (9992 / 10000 : ℝ) ≤ Real.exp (-(8 / 10000 : ℝ)) := by
        have h := Real.add_one_le_exp (-(8 / 10000 : ℝ))
        linarith
      have hpow : (9992 / 10000 : ℝ) ^ 512 ≤ (Real.exp (-(8 / 10000 : ℝ))) ^ 512 := by
        gcongr
      have hexp : (Real.exp (-(8 / 10000 : ℝ))) ^ 512 = Real.exp (-(4096 / 10000 : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
      have hinv : Real.exp (4096 / 10000 : ℝ) > 10 / 7 := by
        have hhalf : (1 : ℝ) + 4096 / 20000 ≤ Real.exp (4096 / 20000 : ℝ) := by
          have h := Real.add_one_le_exp (4096 / 20000 : ℝ)
          linarith
        have hsq : ((1 : ℝ) + 4096 / 20000) ^ 2 ≤ (Real.exp (4096 / 20000 : ℝ)) ^ 2 := by
          gcongr
        have hsq_exp : (Real.exp (4096 / 20000 : ℝ)) ^ 2 = Real.exp (4096 / 10000 : ℝ) := by
          rw [sq, ← Real.exp_add]
          norm_num
        rw [hsq_exp] at hsq
        norm_num at hsq
        linarith
      have hneg : Real.exp (-(4096 / 10000 : ℝ)) < 7 / 10 := by
        rw [Real.exp_neg]
        have hpos : (0 : ℝ) < Real.exp (4096 / 10000 : ℝ) := Real.exp_pos _
        rw [inv_lt_comm₀ hpos (by norm_num)]
        linarith
      exact lt_of_le_of_lt (hpow.trans_eq hexp) hneg
    have hAB512 : (597 / 1000 : ℝ) ^ 512 ≤ (897 / 1000 : ℝ) ^ 512 := by
      gcongr
      norm_num
    have hlow : (897 / 1000 : ℝ) ^ 46 - (597 / 1000 : ℝ) ^ 46 + 1 -
        (9992 / 10000 : ℝ) ^ 46 + 1 / 100 < 6 / 100 := by linarith
    generalize (897 / 1000 : ℝ) ^ 512 = a512 at hAB512 ⊢
    generalize (597 / 1000 : ℝ) ^ 512 = b512 at hAB512 ⊢
    generalize (9992 / 10000 : ℝ) ^ 512 = c512 at hC512 ⊢
    linarith

end TruthfulQAMechanism

end EmpiricalGoodhart
