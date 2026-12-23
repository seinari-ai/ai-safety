import TargetReports.Value

/-! # One common scale for all the knots of a spectrum

The laws here are Borel probability measures with finite first moment. No
regularity of the CDF or uniqueness of a quantile is required. -/

noncomputable section
open Set Module MeasureTheory
open scoped Classical
namespace ConvexReports.Targets

structure Spectrum (J : Type*) where
  α : J → ℝ
  w : J → ℝ
  pos : ∀ j, 0 < α j
  lt : ∀ j, α j < 1
  weight : ∀ j, 0 < w j

namespace Spectrum
variable {J Y : Type*} [Fintype J] [Fintype Y] (s : Spectrum J)
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}

abbrev Report (J : Type*) := Vector J × ℝ

theorem dim : finrank ℝ (Report J) = Fintype.card J + 1 := by
  simp [Report,finrank_prod]

def value (μ : Measure ℝ) := ∑ j, s.w j * Shortfall.cvar (s.α j) μ

def collect (f : J → Shortfall.Pair → ℝ) (z : Report J) :=
  ∑ j, s.w j * f j (z.1 j,z.2)

def cost (y : ℝ) : Report J → ℝ := s.collect fun j => Shortfall.hinge (s.α j) y

def base (μ : Measure ℝ) := s.collect fun j => Shortfall.base (s.α j) μ

theorem collect_convex {f : J → Shortfall.Pair → ℝ} (h : ∀ j, ConvexOn ℝ univ (f j)) :
    ConvexOn ℝ univ (s.collect f) := by
  refine ⟨convex_univ,fun x _ z _ a b ha hb hab => ?_⟩
  simp only [collect,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have he := (h j).2 (mem_univ (x.1 j,x.2)) (mem_univ (z.1 j,z.2)) ha hb hab
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Prod.mk_add_mk,Prod.smul_mk] at *
  linarith [mul_le_mul_of_nonneg_left he (s.weight j).le]

theorem convex (y : ℝ) : ConvexOn ℝ univ (s.cost y) :=
  s.collect_convex (fun j => Shortfall.hinge_convex (s.pos j) y)

theorem continuous : Continuous (fun r : Report J × ℝ => s.cost r.2 r.1) := by
  unfold cost collect Shortfall.hinge
  fun_prop

theorem integrable (hi : Integrable (fun y => y) μ) (z : Report J) :
    Integrable (fun y => s.cost y z) μ :=
  integrable_finsetSum _ fun j _ => (Shortfall.integrable hi _ _).const_mul (s.w j)

theorem integral (hi : Integrable (fun y => y) μ) (z : Report J) :
    (∫ y, s.cost y z ∂μ) = s.base μ z := by
  unfold cost base collect Shortfall.base
  rw [integral_finsetSum _ (fun j _ => (Shortfall.integrable hi _ _).const_mul _)]
  simp_rw [integral_const_mul]

theorem extension (hi : Integrable (fun y => y) μ) : Scale.Extension (s.base μ) := by
  refine ⟨s.collect_convex (fun j => (Shortfall.extension (s.pos j) hi).convex),fun x t ht => ?_⟩
  simp only [base,collect,Finset.mul_sum,Pi.smul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(Shortfall.extension (s.pos j) hi).scales _ t ht,mul_left_comm]

theorem minimum (hi : Integrable (fun y => y) μ) :
    ∃ q : Vector J, s.base μ (q,1) = s.value μ ∧ ∀ x, s.base μ (q,1) ≤ s.base μ (x,1) := by
  choose q he hq using fun j => Shortfall.attainment (s.pos j) (s.lt j) hi
  exact ⟨q,Finset.sum_congr rfl (fun j _ => congrArg (s.w j * ·) (he j)),fun x =>
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hq j (x j)) (s.weight j).le⟩

def score (B y : ℝ) := Scale.lift B (s.cost y)

theorem score_convex (B y : ℝ) : ConvexOn ℝ univ (s.score B y) := Scale.convex B (s.convex y)

theorem score_continuous (B : ℝ) : Continuous (fun r : Report J × ℝ => s.score B r.2 r.1) :=
  s.continuous.add (by fun_prop)

theorem score_integrable (hi : Integrable (fun y => y) μ) (B : ℝ) (z : Report J) :
    Integrable (fun y => s.score B y z) μ := (s.integrable hi z).add (integrable_const _)

theorem score_integral (hi : Integrable (fun y => y) μ) (B : ℝ) (z : Report J) :
    (∫ y, s.score B y z ∂μ) = Scale.lift B (s.base μ) z := by
  simp [score,Scale.lift,integral_add (s.integrable hi z) (integrable_const _),s.integral hi]

/-- One extra coordinate gives value calibration on the entire report space. -/
theorem upper (hi : Integrable (fun y => y) μ) (hB : s.value μ < B) :
    ∃ u : Report J, ∀ z, (Scale.decode B z - s.value μ)^2/2 ≤
      (∫ y, s.score B y z ∂μ) - ∫ y, s.score B y u ∂μ := by
  obtain ⟨q,he,hq⟩ := s.minimum hi
  rw [← he] at hB ⊢
  refine ⟨Scale.report B (s.base μ (q,1)) q,fun z => ?_⟩
  rw [s.score_integral hi,s.score_integral hi]
  exact Scale.regret (s.extension hi) hq hB z

theorem endpoint (hi : Integrable (fun y => y) μ) {a : ℝ} (hl : ∀ᵐ y ∂μ, a ≤ y) :
    s.value μ ≤ ∑ j, s.w j * -a := Finset.sum_le_sum fun j _ =>
  mul_le_mul_of_nonneg_left (Shortfall.endpoint (s.pos j) (s.lt j) hi hl) (s.weight j).le

end Spectrum
end ConvexReports.Targets
