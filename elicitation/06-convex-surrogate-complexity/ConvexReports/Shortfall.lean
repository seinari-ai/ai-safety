import ConvexReports.Perspective
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Convex indirect elicitation of expected shortfall in two coordinates

The sign is the Bayes-risk sign of the transformed pinball loss. We use actual
Borel probability measures on the real line, without a uniqueness condition
on the optimizing quantile. The bound B is on the value, not the observations.
-/

noncomputable section
open Set MeasureTheory
namespace ConvexReports.Shortfall

abbrev Pair := ℝ × ℝ

def hinge (α y : ℝ) (z : Pair) := α⁻¹ * max (z.1-z.2*y) 0 - z.1

def score (α B y : ℝ) := Scale.lift B (hinge α y)

def base (α : ℝ) (μ : Measure ℝ) (z : Pair) := ∫ y, hinge α y z ∂μ

def pin (α : ℝ) (μ : Measure ℝ) (x : ℝ) := base α μ (x,1)

def cvar (α : ℝ) (μ : Measure ℝ) := sInf (range (pin α μ))

def objective (α B : ℝ) (μ : Measure ℝ) (z : Pair) := ∫ y, score α B y z ∂μ

variable {α B : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem hinge_convex (ha : 0 < α) (y : ℝ) : ConvexOn ℝ univ (hinge α y) := by
  let f := LinearMap.fst ℝ ℝ ℝ
  let g := LinearMap.snd ℝ ℝ ℝ
  have h : ConvexOn ℝ univ (fun z : Pair => z.1-z.2*y) := by
    simp_rw [mul_comm _ y]
    exact (f-y • g).convexOn convex_univ
  exact ((h.sup (convexOn_const 0 convex_univ)).smul (inv_pos.mpr ha).le).sub
    (f.concaveOn convex_univ)

theorem convex (ha : 0 < α) (B y : ℝ) : ConvexOn ℝ univ (score α B y) :=
  Scale.convex _ (hinge_convex ha y)

theorem continuous (α B : ℝ) : Continuous (fun r : Pair × ℝ => score α B r.2 r.1) := by
  unfold score Scale.lift hinge
  fun_prop

theorem integrable (hi : Integrable (fun y => y) μ) (α : ℝ) (z : Pair) :
    Integrable (fun y => hinge α y z) μ :=
  ((((integrable_const z.1).sub (hi.const_mul z.2)).pos_part).const_mul α⁻¹).sub
    (integrable_const z.1)

theorem score_integrable (hi : Integrable (fun y => y) μ) (α B : ℝ) (z : Pair) :
    Integrable (fun y => score α B y z) μ :=
  (integrable hi α z).add (integrable_const _)

theorem integral_score (hi : Integrable (fun y => y) μ) (α B : ℝ) :
    objective α B μ = Scale.lift B (base α μ) := by
  ext z
  simp [objective,score,Scale.lift,integral_add (integrable hi α z) (integrable_const _),base]

theorem extension (ha : 0 < α) (hi : Integrable (fun y => y) μ) :
    Scale.Extension (base α μ) := by
  constructor
  · refine ⟨convex_univ,?_⟩
    intro x _ z _ a b ha' hb hab
    have hm := integral_mono (integrable hi α (a • x + b • z))
      (((integrable hi α x).const_mul a).add ((integrable hi α z).const_mul b))
      (fun y => (hinge_convex ha y).2 (mem_univ _) (mem_univ _) ha' hb hab)
    simp only [Pi.add_apply,integral_add ((integrable hi α x).const_mul a)
      ((integrable hi α z).const_mul b),integral_const_mul] at hm
    exact hm
  · intro x t ht
    unfold base
    rw [← integral_const_mul]
    congr 1
    ext y
    unfold hinge
    simp only [smul_eq_mul,one_mul,← mul_sub]
    rw [show max (t * (x - y)) 0 = t * max (x-y) 0 by
      rw [mul_max_of_nonneg _ _ ht.le,mul_zero]]
    ring

/-- Coercivity of the quantile slice by two affine lower bounds. -/
theorem bounds (ha : 0 < α) (hi : Integrable (fun y => y) μ) (x : ℝ) :
    -x ≤ pin α μ x ∧ (α⁻¹-1)*x-α⁻¹*(∫ y, y ∂μ) ≤ pin α μ x := by
  have hl := integral_mono (integrable_const (-x)) (integrable hi α (x,1)) (fun y => by
    change -x ≤ α⁻¹ * max (x-1*y) 0 - x
    linarith [mul_nonneg (inv_pos.mpr ha).le (le_max_right (x-1*y) 0)])
  have hr := integral_mono
    ((integrable_const ((α⁻¹-1)*x)).sub (hi.const_mul α⁻¹))
    (integrable hi α (x,1)) (fun y => by
      change (α⁻¹-1)*x-α⁻¹*y ≤ α⁻¹ * max (x-1*y) 0 - x
      linarith [mul_le_mul_of_nonneg_left (le_max_left (x-1*y) 0) (inv_pos.mpr ha).le])
  simp only [Pi.sub_apply,integral_sub (integrable_const _) (hi.const_mul _),integral_const,
    probReal_univ,one_smul] at hl hr
  rw [integral_const_mul α⁻¹ (fun y : ℝ => y)] at hr
  exact ⟨hl,hr⟩

theorem attainment (ha : 0 < α) (ha' : α < 1) (hi : Integrable (fun y => y) μ) :
    ∃ q : ℝ, pin α μ q = cvar α μ ∧ ∀ x, pin α μ q ≤ pin α μ x := by
  let f := pin α μ
  let r := (f 0 + α⁻¹*(∫ y, y ∂μ))/(α⁻¹-1)
  have hs := sub_pos.mpr ((one_lt_inv₀ ha).mpr ha')
  have hmem (x : ℝ) (hx : f x ≤ f 0) : x ∈ Icc (-(f 0)) r := by
    obtain ⟨hl,hr⟩ := bounds ha hi x
    refine ⟨neg_le.mp (hl.trans hx), (le_div_iff₀' hs).mpr ?_⟩
    exact sub_le_iff_le_add.mp (hr.trans hx)
  have hc : Continuous (base α μ) := continuousOn_univ.mp
    ((extension ha hi).convex.continuousOn isOpen_univ)
  have hf : Continuous f := hc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨q,_,hq⟩ := isCompact_Icc.exists_isMinOn ⟨0,hmem 0 le_rfl⟩ hf.continuousOn
  have hq' (x) : f q ≤ f x := (le_total (f x) (f 0)).elim (fun h => hq (hmem x h))
    (fun h => (hq (hmem 0 le_rfl)).trans h)
  have he : IsLeast (range f) (f q) := ⟨mem_range_self q,by
    rintro _ ⟨x,rfl⟩
    exact hq' x⟩
  exact ⟨q,he.csInf_eq.symm,hq'⟩

/-- The loss is finite on the full plane. Every minimizer decodes the value,
and all reports obey the transfer inequality, on every class with g < B. -/
theorem two (ha : 0 < α) (ha' : α < 1) (hi : Integrable (fun y => y) μ)
    (hB : cvar α μ < B) :
    ∃ z : Pair, (∀ w, objective α B μ z ≤ objective α B μ w) ∧
      (∀ w, (∀ v, objective α B μ w ≤ objective α B μ v) → Scale.decode B w = cvar α μ) ∧
      ∀ w, (Scale.decode B w - cvar α μ)^2/2 ≤ objective α B μ w - objective α B μ z := by
  obtain ⟨q,he,hq⟩ := attainment ha ha' hi
  rw [integral_score hi,← he]
  have hb : base α μ (q,1) < B := he.trans_lt hB
  refine ⟨Scale.report B (pin α μ q) q, (Scale.optimal (extension ha hi) hq hb _).mpr
    ⟨q,rfl,rfl⟩,fun w hw => ?_,Scale.regret (extension ha hi) hq hb⟩
  obtain ⟨x,_,rfl⟩ := (Scale.optimal (extension ha hi) hq hb w).mp hw
  simp [Scale.decode,Scale.report,pin]

/-- Uniform bound from a lower endpoint; there is no upper support condition. -/
theorem endpoint (ha : 0 < α) (ha' : α < 1) (hi : Integrable (fun y => y) μ)
    {a : ℝ} (hl : ∀ᵐ y ∂μ, a ≤ y) : cvar α μ ≤ -a := by
  obtain ⟨q,he,hq⟩ := attainment ha ha' hi
  rw [← he]
  apply (hq a).trans
  have hm := integral_mono_ae (integrable hi α (a,1)) (integrable_const (-a)) (by
    filter_upwards [hl] with y hy
    simp [hinge,max_eq_right (sub_nonpos.mpr hy)])
  simpa [pin,base] using hm

end ConvexReports.Shortfall
