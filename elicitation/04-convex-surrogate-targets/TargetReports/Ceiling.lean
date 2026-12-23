import TargetReports.Real

/-! # Full report space with unbounded tail risk

A common upper endpoint, opposite to the tail being measured, leaves the
oriented value unbounded above. Center at that endpoint, put t = exp(u),
and fit the scale with a quadratic in u. Each hinge now has a nonnegative
coefficient on the exponential. -/

noncomputable section
open Set MeasureTheory Module Real
open scoped Classical
namespace ConvexReports.Targets.Ceiling
open Spectrum Observation

variable {J : Type*} [Fintype J] (s : Spectrum J) {b : ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]

def hinge (α b y : ℝ) (z : Shortfall.Pair) :=
  α⁻¹ * max (z.1 + max (b-y) 0 * exp z.2) 0 - z.1

def cost (b y : ℝ) := s.collect (fun j => hinge (s.α j) b y)

def loss (b y : ℝ) := Scale.lift 0 (cost s b y)

def center (b : ℝ) := ∑ j, s.w j * b

def shift (b : ℝ) (z : Report J) : Report J := (fun j => z.1 j + exp z.2 * b,exp z.2)

theorem convex (b y : ℝ) : ConvexOn ℝ univ (loss s b y) := by
  apply Scale.convex
  apply s.collect_convex
  intro j
  let f := LinearMap.fst ℝ ℝ ℝ
  have h : ConvexOn ℝ univ (fun z : Shortfall.Pair => z.1 + max (b-y) 0 * exp z.2) :=
    (f.convexOn convex_univ).add ((convexOn_exp.comp_linearMap (LinearMap.snd ℝ ℝ ℝ)).smul
      (le_max_right (b-y) 0))
  exact ((h.sup (convexOn_const 0 convex_univ)).smul (inv_pos.mpr (s.pos j)).le).sub
    (f.concaveOn convex_univ)

theorem continuous (b : ℝ) : Continuous (fun z : Report J × ℝ => loss s b z.2 z.1) := by
  unfold loss Scale.lift cost collect hinge
  fun_prop

theorem formula {y : ℝ} (hy : y ≤ b) (z : Report J) :
    loss s b y z = s.cost y (shift b z) + (exp z.2 * center s b + z.2^2/2) := by
  unfold loss Scale.lift cost Spectrum.cost collect shift center hinge Shortfall.hinge
  simp only [sub_zero,max_eq_left (sub_nonneg.mpr hy),Finset.mul_sum,← add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show z.1 j+(b-y)*exp z.2 = z.1 j+exp z.2*b-exp z.2*y by ring]
  ring

theorem integrable (hi : Integrable (fun y => y) μ) (hb : ∀ᵐ y ∂μ, y ≤ b) (z : Report J) :
    Integrable (fun y => loss s b y z) μ :=
  ((s.integrable hi (shift b z)).add (integrable_const (exp z.2 * center s b + z.2^2/2))).congr
    (hb.mono fun _ hy => (formula s hy z).symm)

theorem integral (hi : Integrable (fun y => y) μ) (hb : ∀ᵐ y ∂μ, y ≤ b) (z : Report J) :
    (∫ y, loss s b y z ∂μ) = s.base μ (shift b z) + (exp z.2 * center s b + z.2^2/2) := by
  refine (integral_congr_ae (hb.mono fun y hy => formula s hy z)).trans ?_
  rw [integral_add (s.integrable hi _) (integrable_const _),s.integral hi,integral_const,
    probReal_univ,one_smul]

theorem nonnegative (hi : Integrable (fun y => y) μ) (hb : ∀ᵐ y ∂μ, y ≤ b) :
    0 ≤ s.value μ + center s b := by
  obtain ⟨q,hq,_⟩ := s.minimum hi
  rw [← hq,← s.integral hi,← show (∫ _ : ℝ, center s b ∂μ) = center s b by simp,
    ← integral_add (s.integrable hi _) (integrable_const _)]
  refine integral_nonneg_of_ae (hb.mono fun y hy => ?_)
  change 0 ≤ s.cost y (q,1) + center s b
  unfold Spectrum.cost collect center Shortfall.hinge
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun j _ => ?_
  simp only [← mul_add,one_mul]
  apply mul_nonneg (s.weight j).le
  have he := (one_lt_inv₀ (s.pos j)).mpr (s.lt j)
  linarith [le_max_left (q j-y) (0:ℝ),le_mul_of_one_le_left (le_max_right (q j-y) 0) he.le]

/-- A zero of the scalar first derivative; no special function is needed. -/
theorem root {g : ℝ} (hg : 0 ≤ g) : ∃ u : ℝ, u + g * exp u = 0 := by
  have h : Continuous (fun u : ℝ => u + g * exp u) := by fun_prop
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc (neg_nonpos.mpr hg) h.continuousOn
    (show (0:ℝ) ∈ Icc (-g + g * exp (-g)) (0 + g * exp 0) from
      ⟨by linarith [mul_le_of_le_one_right hg (exp_le_one_iff.mpr (neg_nonpos.mpr hg))],
       by positivity⟩)
  exact ⟨u,hu⟩

theorem tangent {g u : ℝ} (hg : 0 ≤ g) (hu : u + g * exp u = 0) (v : ℝ) :
    (v-u)^2/2 ≤ (exp v*g + v^2/2) - (exp u*g + u^2/2) := by
  have he := (le_div_iff₀ (exp_pos u)).mp ((exp_sub v u) ▸ add_one_le_exp (v-u) :
    v-u+1 ≤ exp v / exp u)
  linarith [mul_le_mul_of_nonneg_right he hg,congrArg (fun r => (v-u)*r) hu]

theorem regret (hi : Integrable (fun y => y) μ) (hb : ∀ᵐ y ∂μ, y ≤ b) {u : ℝ}
    (hu : u + (s.value μ + center s b) * exp u = 0) :
    ∃ r : Report J, ∀ z : Report J, (z.2-u)^2/2 ≤
      (∫ y, loss s b y z ∂μ) - ∫ y, loss s b y r ∂μ := by
  obtain ⟨q,hq,hm⟩ := s.minimum hi
  let r : Report J := (fun j => exp u * (q j - b),u)
  have hr : shift b r = (exp u • q,exp u) := by ext j <;> simp [shift,r]; ring
  refine ⟨r,fun z => ?_⟩
  rw [integral s hi hb,integral s hi hb,hr,(s.extension hi).scales _ _ (exp_pos u),hq]
  have hl := Scale.floor (s.extension hi) hm (shift b z)
  rw [hq] at hl
  change exp z.2 * s.value μ ≤ _ at hl
  have ht := tangent (nonnegative s hi hb) hu z.2
  simp only [r]
  linarith

variable {C : Class}

theorem full (hc : C ⊆ allLaws) (hb : ∀ μ ∈ C, ∀ᵐ y ∂μ, y ≤ b) :
    Fits C s.value (univ : Set (Report J)) := by
  have h (μ : Measure ℝ) (hm : μ ∈ C) : ∃ u : ℝ, u + (s.value μ + center s b)*exp u = 0 := by
    let _ := (hc hm).1
    exact root (nonnegative s (hc hm).2 (hb μ hm))
  choose! a ha using h
  refine transfer (L := loss s b) ⟨⟨univ_nonempty,convex_univ,convex s b⟩,?_⟩ (fun z => z.val.2)
    (fun u => -u / exp u - center s b) a (fun μ hm => ?_) (fun μ hm => ?_)
  · intro μ hm z _
    let _ := (hc hm).1
    exact integrable s (hc hm).2 (hb μ hm) z
  · refine ⟨by fun_prop (disch := exact (exp_pos _).ne'),sub_eq_iff_eq_add.mpr ?_⟩
    exact (div_eq_iff (exp_pos (a μ)).ne').mpr (by linarith [ha μ hm])
  let _ := (hc hm).1
  obtain ⟨r,hr⟩ := regret s (hc hm).2 (hb μ hm) (ha μ hm)
  exact ⟨⟨r,mem_univ _⟩,fun z => hr z.val⟩

end ConvexReports.Targets.Ceiling
