import TargetReports.Spectra
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv

/-! # Richness certificates for real laws

Reduce a class of real laws to finite mixtures. The sections of any
competing loss can be integrated against the components of the experiment.
At a knot carrying zero probability, the quantile equation is an ordinary
first-order condition, including in the presence of a gap in the support. -/

noncomputable section
open Set MeasureTheory Module Filter Topology
open scoped Classical ENNReal
namespace ConvexReports.Targets

variable {Y J E : Type*} [Fintype Y] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Experiment (Y : Type*) where
  law : Y → Measure ℝ
  prob : ∀ i, IsProbabilityMeasure (law i)
  moment : ∀ i, Integrable (fun y => y) (law i)

attribute [instance] Experiment.prob

namespace Experiment
variable (M : Experiment Y)

def mix (p : Law Y) := ∑ i, ENNReal.ofReal (p.val i) • M.law i

instance probability (p : Law Y) : IsProbabilityMeasure (M.mix p) := by
  constructor
  simp only [mix,Measure.finsetSum_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.property.1 i),p.property.2,ENNReal.ofReal_one]

theorem integrable {f : ℝ → ℝ} (hf : ∀ i, Integrable f (M.law i)) (p : Law Y) :
    Integrable f (M.mix p) := integrable_finsetSum_measure.mpr fun i _ =>
  (hf i).smul_measure ENNReal.ofReal_ne_top

theorem integral {f : ℝ → ℝ} (hf : ∀ i, Integrable f (M.law i)) (p : Law Y) :
    (∫ y, f y ∂M.mix p) = ∑ i, p.val i * ∫ y, f y ∂M.law i := by
  unfold mix
  rw [integral_finsetSum_measure (fun i _ => (hf i).smul_measure ENNReal.ofReal_ne_top)]
  simp_rw [integral_smul_measure,ENNReal.toReal_ofReal (p.property.1 _),smul_eq_mul]

theorem finite (p : Law Y) : Integrable (fun y => y) (M.mix p) := M.integrable M.moment p

def integrate (L : ℝ → E → ℝ) : Loss Y E := fun i z => ∫ y, L y z ∂M.law i

omit [Fintype Y] in
theorem sections {S : Set E} {L : ℝ → E → ℝ} (hL : Domain.Sections S L)
    (hi : ∀ i, ∀ u ∈ S, Integrable (fun y => L y u) (M.law i)) :
    Domain.Sections S (M.integrate L) := by
  refine ⟨hL.inhabited,hL.convex,fun i => ⟨hL.convex,fun x hx z hz a b ha hb hab => ?_⟩⟩
  have hh := integral_mono (hi i _ (hL.convex hx hz ha hb hab))
    (((hi i x hx).const_mul a).add ((hi i z hz).const_mul b))
    (fun y => (hL.section_convex y).2 hx hz ha hb hab)
  simp only [Pi.add_apply,integral_add ((hi i x hx).const_mul a) ((hi i z hz).const_mul b),
    integral_const_mul] at hh
  exact hh

theorem upper (s : Spectrum J) {B : ℝ} (hb : ∀ p, s.value (M.mix p) < B) :
    Value.Fits obs (fun p => s.value (M.mix p)) (Coord (Fintype.card J + 1)) := by
  let e := LinearEquiv.ofFinrankEq (Coord (Fintype.card J + 1)) (Spectrum.Report J)
    ((dim_coord _).trans Spectrum.dim.symm)
  let L := M.integrate (s.score B)
  have hc : ConvexLoss L := (M.sections (S := univ) ⟨univ_nonempty,convex_univ,s.score_convex B⟩
    (fun i z _ => s.score_integrable (M.moment i) B z)).section_convex
  refine Value.squared (L := fun i => L i ∘ e) (ψ := Scale.decode B ∘ e)
    (fun i => (hc i).comp_linearMap e.toLinearMap) (fun p => ?_)
  obtain ⟨u,hu⟩ := s.upper (M.finite p) (hb p)
  refine ⟨e.symm u,fun z => ?_⟩
  have eq (z) : (∫ y, s.score B y z ∂M.mix p) = risk L p.val z :=
    M.integral (fun i => s.score_integrable (M.moment i) B z) p
  change _ ≤ risk L p.val (e z) - risk L p.val (e (e.symm u))
  rw [e.apply_symm_apply,← eq,← eq]
  exact hu _

end Experiment

namespace Knot
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {α x : ℝ}

def mass (μ : Measure ℝ) (x : ℝ) := μ.real (Iio x)

theorem derivative (hi : Integrable (fun y => y) μ) (hx : ∀ᵐ y ∂μ, y ≠ x) (α : ℝ) :
    HasDerivAt (Shortfall.pin α μ) (α⁻¹ * mass μ x - 1) x := by
  let H (z y : ℝ) := max (z-y) 0
  let G := (Iio x).indicator (1 : ℝ → ℝ)
  have hh (z : ℝ) : Integrable (H z) μ := ((integrable_const z).sub hi).pos_part
  have hd : ∀ᵐ y ∂μ, HasDerivAt (fun z => H z y) (G y) x := by
    filter_upwards [hx] with y hy
    rcases lt_or_gt_of_ne hy with h|h
    · rw [show G y = 1 by simp [G,h]]
      refine ((hasDerivAt_id' x).sub_const y).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with z hz using max_eq_left (sub_nonneg.mpr hz.le)
    rw [show G y = 0 by simp [G,not_lt.mpr h.le]]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with z hz using max_eq_right (sub_nonpos.mpr hz.le)
  have hl (y : ℝ) : LipschitzOnWith (Real.nnabs 1) (fun z => H z y) univ := by
    refine LipschitzWith.lipschitzOnWith (lipschitzWith_iff_norm_sub_le.mpr fun a b => ?_)
    simpa [H,Real.norm_eq_abs] using abs_max_sub_max_le_abs (a-y) (b-y) 0
  have he := (hasDerivAt_integral_of_dominated_loc_of_lip (F := H) (x₀ := x)
    (bound := fun _ => 1) univ_mem (Eventually.of_forall fun z => (hh z).aestronglyMeasurable)
    (hh x) (show Measurable G from measurable_const.indicator measurableSet_Iio).aestronglyMeasurable
    (Eventually.of_forall hl) (integrable_const _) hd).2
  rw [show (∫ y, G y ∂μ) = mass μ x from integral_indicator_one measurableSet_Iio] at he
  have hp : Shortfall.pin α μ = fun z => α⁻¹ * (∫ y, H z y ∂μ) - z := by
    ext z
    simp only [Shortfall.pin,Shortfall.base,Shortfall.hinge,one_mul]
    rw [integral_sub ((hh z).const_mul _) (integrable_const z),integral_const_mul,integral_const,
      probReal_univ,one_smul]
  rw [hp]
  exact (he.const_mul _).fun_sub (hasDerivAt_id' x)

theorem optimal (hi : Integrable (fun y => y) μ) (hx : ∀ᵐ y ∂μ, y ≠ x) (ha : 0 < α) :
    (∀ z, Shortfall.pin α μ x ≤ Shortfall.pin α μ z) ↔ mass μ x = α := by
  have hd := derivative hi hx α
  constructor
  · intro h
    have ht : IsLocalMin (Shortfall.pin α μ) x := Eventually.of_forall h
    exact ((inv_mul_eq_one₀ ha.ne').mp (sub_eq_zero.mp (ht.hasDerivAt_eq_zero hd))).symm
  intro h z
  rw [h,inv_mul_cancel₀ ha.ne',sub_self] at hd
  have hc : ConvexOn ℝ univ (Shortfall.pin α μ) := by
    refine ⟨convex_univ,fun u _ v _ a b ha' hb hab => ?_⟩
    have hh := (Shortfall.extension ha hi).convex.2 (mem_univ (u,1)) (mem_univ (v,1)) ha' hb hab
    simpa only [Shortfall.pin,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,hab] using hh
  rcases lt_trichotomy x z with h|rfl|h
  · have hh := hc.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h hd
    rw [slope_def_field] at hh
    linarith [(le_div_iff₀ (sub_pos.mpr h)).mp hh]
  · exact le_rfl
  have hh := hc.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h hd
  rw [slope_def_field] at hh
  linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hh]

end Knot
end ConvexReports.Targets
