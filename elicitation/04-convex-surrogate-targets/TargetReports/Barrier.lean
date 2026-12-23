import TargetReports.Spectra
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # A scale for arbitrarily large Bayes values

Use one open half-space and one loss on the whole class. The scale is
strongly identified at every law. A continuous inverse then gives value
calibration, without imposing a bound uniform over laws. -/

noncomputable section
open Set MeasureTheory
namespace ConvexReports.Targets.Barrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def scale (g : ℝ) := (√(g^2+4)-g)/2

def read (t : ℝ) := t⁻¹-t

theorem positive (g : ℝ) : 0 < scale g := by
  have h : |g| < √(g^2+4) := (Real.sqrt_sq_eq_abs g) ▸
    Real.sqrt_lt_sqrt (sq_nonneg g) (show g^2 < g^2+4 by linarith)
  exact half_pos (sub_pos.mpr ((le_abs_self _).trans_lt h))

theorem inverse (g : ℝ) : read (scale g) = g := by
  have h : 1 = (g+scale g)*scale g := by
    unfold scale
    linarith [Real.sq_sqrt (show 0 ≤ g^2+4 by positivity)]
  unfold read
  refine sub_eq_iff_eq_add.mpr ?_
  apply mul_right_cancel₀ (positive g).ne'
  rw [inv_mul_cancel₀ (positive g).ne',h]

def half (E : Type*) := {z : E × ℝ | 0 < z.2}

def lift (F : E × ℝ → ℝ) (z : E × ℝ) := Scale.lift 0 F z - Real.log z.2

theorem sections {Y : Type*} {L : Loss Y (E × ℝ)} (hL : ConvexLoss L) :
    Domain.Sections (half E) (fun y => lift (L y)) := by
  have hs := strictConcaveOn_log_Ioi.concaveOn.comp_linearMap (LinearMap.snd ℝ E ℝ)
  exact ⟨⟨(0,1),show (0:ℝ) < 1 from one_pos⟩,hs.1,fun y => ((Scale.convex 0 (hL y)).subset
    (subset_univ _) hs.1).sub hs⟩

theorem regret {F : E × ℝ → ℝ} (h : Scale.Extension F) {q : E}
    (hq : ∀ x, F (q,1) ≤ F (x,1)) (z : half E) :
    let t := scale (F (q,1))
    (z.val.2-t)^2/2 ≤ lift F z.val - lift F (t • q,t) := by
  intro t
  have ht := positive (F (q,1))
  have hz : 0 < z.val.2 := z.property
  have hl := Real.log_le_sub_one_of_pos (div_pos hz ht)
  rw [Real.log_div hz.ne' ht.ne',div_eq_mul_inv,show (scale (F (q,1)))⁻¹ = F (q,1) + t from
    sub_eq_iff_eq_add.mp (inverse _)] at hl
  have he := Scale.floor h hq z.val
  have hm := inv_mul_cancel₀ ht.ne'
  rw [show (scale (F (q,1)))⁻¹ = F (q,1) + t from sub_eq_iff_eq_add.mp (inverse _)] at hm
  simp only [lift,Scale.lift,sub_zero,h.scales q _ ht,t] at *
  linarith

variable {J : Type*} [Fintype J] (s : Spectrum J)
  {μ : Measure ℝ} [IsProbabilityMeasure μ]

open Spectrum

def score (y : ℝ) := lift (s.cost y)

theorem integrable (hi : Integrable (fun y => y) μ) (z : Report J) :
    Integrable (fun y => score s y z) μ := (s.score_integrable hi 0 z).sub (integrable_const _)

theorem integral (hi : Integrable (fun y => y) μ) (z : Report J) :
    (∫ y, score s y z ∂μ) = lift (s.base μ) z := by
  change (∫ y, s.score 0 y z - Real.log z.2 ∂μ) = _
  rw [integral_sub (s.score_integrable hi 0 z) (integrable_const _),s.score_integral hi,
    integral_const,probReal_univ,one_smul]; rfl

theorem upper (hi : Integrable (fun y => y) μ) :
    ∃ u : half (Vector J), ∀ z : half (Vector J), (z.val.2-scale (s.value μ))^2/2 ≤
      (∫ y, score s y z.val ∂μ) - ∫ y, score s y u.val ∂μ := by
  obtain ⟨q,he,hq⟩ := s.minimum hi
  rw [← he]
  let t := scale (s.base μ (q,1))
  refine ⟨⟨(t • q,t),positive _⟩,fun z => ?_⟩
  rw [integral s hi,integral s hi]
  exact regret (s.extension hi) hq z

end ConvexReports.Targets.Barrier
