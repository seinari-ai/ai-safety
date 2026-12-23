import TargetReports.Separation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Comparing responses through an arbitrary increasing choice link

The report is shared over a fixed query design. The nonlinear statistical
model need not contain any open box of pairwise win probabilities. -/

noncomputable section
open Set Module MeasureTheory Filter Topology
open scoped Classical
namespace ConvexReports.Targets.Comparison

variable {B V A : Type*} [Fintype B] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Strictly increasing response curve; reversing a comparison reverses its probabilities. -/
structure Curve where
  f : ℝ → ℝ
  cont : Continuous f
  inc : StrictMono f
  nonneg : ∀ x, 0 ≤ f x
  reverse : ∀ x, f x + f (-x) = 1

def logistic : Curve where
  f x := 1 / (1 + Real.exp (-x))
  cont := by fun_prop (disch := intro; positivity)
  inc := by
    intro x y h
    exact one_div_lt_one_div_of_lt (by positivity)
      (add_lt_add_right (Real.exp_lt_exp.mpr (neg_lt_neg h)) _)
  nonneg _ := by positivity
  reverse x := by
    rw [neg_neg,Real.exp_neg]
    have hp := Real.exp_pos x
    field_simp
    ring

/-- Known independent flips at a rate less than one half. -/
def flip (g : Curve) (r : ℝ) (hr : 0 ≤ r) (h : 2*r < 1) : Curve where
  f x := r+(1-2*r)*g.f x
  cont := continuous_const.add (continuous_const.mul g.cont)
  inc := fun _ _ hxy => add_lt_add_right (mul_lt_mul_of_pos_left (g.inc hxy) (sub_pos.mpr h)) _
  nonneg x := add_nonneg hr (mul_nonneg (sub_nonneg.mpr h.le) (g.nonneg x))
  reverse x := by linarith [congrArg ((1-2*r)*·) (g.reverse x)]

namespace Curve
variable (g : Curve)

def primitive (x : ℝ) := ∫ z in (0:ℝ)..x, g.f z

theorem derivative (x : ℝ) : HasDerivAt g.primitive (g.f x) x :=
  intervalIntegral.integral_hasDerivAt_right (g.cont.intervalIntegrable _ _)
    g.cont.aestronglyMeasurable.stronglyMeasurableAtFilter g.cont.continuousAt

theorem strict : StrictConvexOn ℝ univ g.primitive := by
  apply StrictMono.strictConvexOn_univ_of_deriv (continuous_iff_continuousAt.mpr
    fun x => (g.derivative x).continuousAt)
  rw [show deriv g.primitive = g.f from funext fun x => (g.derivative x).deriv]
  exact g.inc

def mean (x u : ℝ) := g.primitive u - g.f x * u

theorem gap {x u : ℝ} (hx : u ≠ x) : g.mean x x < g.mean x u := by
  unfold mean
  rcases lt_or_gt_of_ne hx with hl|hl
  · have hh := g.strict.slope_lt_of_hasDerivAt (mem_univ _) (mem_univ _) hl (g.derivative x)
    rw [slope_def_field] at hh
    linarith [(div_lt_iff₀ (sub_pos.mpr hl)).mp hh]
  have hh := g.strict.lt_slope_of_hasDerivAt (mem_univ _) (mem_univ _) hl (g.derivative x)
  rw [slope_def_field] at hh
  linarith [(lt_div_iff₀ (sub_pos.mpr hl)).mp hh]

end Curve

/-- One conditional report, shared by all queries. Query weights need not sum to one. -/
structure Design (B V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  row : B → V →ₗ[ℝ] ℝ
  weight : Vector B
  positive : ∀ b, 0 < weight b
  link : B → Curve

namespace Design
variable (M : Design B V)

def law (x : V) (y : B × Bool) := M.weight y.1 * (M.link y.1).f
  (if y.2 then M.row y.1 x else -(M.row y.1 x))

def identifies := ∀ x z : V, (∀ b, M.row b x = M.row b z) → x = z

omit [Fintype B] [FiniteDimensional ℝ V] in
theorem nonneg (x : V) (y : B × Bool) : 0 ≤ M.law x y :=
  mul_nonneg (M.positive _).le ((M.link _).nonneg _)

omit [FiniteDimensional ℝ V] in
theorem total (x : V) : ∑ y, M.law x y = ∑ b, M.weight b := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool]
  simp [law,← mul_add,Curve.reverse]

omit [Fintype B] in
theorem continuous_law : Continuous M.law := by
  refine continuous_pi fun ⟨b,q⟩ => ?_
  have hc := (M.row b).continuous_of_finiteDimensional
  cases q
  · exact continuous_const.mul ((M.link b).cont.comp hc.neg)
  · exact continuous_const.mul ((M.link b).cont.comp hc)

omit [Fintype B] [FiniteDimensional ℝ V] in
theorem midway (x : V) : M.law 0 = (1/2:ℝ) • (M.law x + M.law (-x)) := by
  ext ⟨b,q⟩
  have hz := (M.link b).reverse 0
  simp only [neg_zero] at hz
  have hr := (M.link b).reverse (M.row b x)
  cases q <;> simp only [law,Pi.smul_apply,Pi.add_apply,smul_eq_mul,map_zero,map_neg,
    Bool.false_eq_true,if_false,if_true,neg_neg,neg_zero] <;>
    linarith [congrArg (M.weight b * ·) hz,congrArg (M.weight b * ·) hr]

/-- A convex primitive implements a strictly proper measurement of every margin. -/
def loss (y : B × Bool) (z : V) := (M.link y.1).primitive (M.row y.1 z) -
  if y.2 then M.row y.1 z else 0

omit [Fintype B] [FiniteDimensional ℝ V] in
theorem convex : ConvexLoss M.loss := by
  rintro ⟨b,q⟩
  have h := (M.link b).strict.convexOn.comp_linearMap (M.row b)
  cases q
  · unfold loss; simpa [Function.comp_def] using h
  · exact h.sub ((M.row b).concaveOn convex_univ)

omit [FiniteDimensional ℝ V] in
theorem expected (x u : V) : risk M.loss (M.law x) u =
    ∑ b, M.weight b * (M.link b).mean (M.row b x) (M.row b u) := by
  rw [risk,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool]
  simp only [law,loss,Curve.mean,Bool.false_eq_true,if_true,if_false,sub_zero]
  have hr := (M.link b).reverse (M.row b x)
  linarith [congrArg (fun t => M.weight b * t * (M.link b).primitive (M.row b u)) hr]

omit [FiniteDimensional ℝ V] in
theorem unique (hi : M.identifies) (x u : V) (hu : u ≠ x) :
    risk M.loss (M.law x) x < risk M.loss (M.law x) u := by
  rw [M.expected,M.expected]
  refine Finset.sum_lt_sum (fun b _ => ?_) ?_
  · apply mul_le_mul_of_nonneg_left _ (M.positive b).le
    rcases eq_or_ne (M.row b u) (M.row b x) with he|hne
    · rw [he]
    exact ((M.link b).gap hne).le
  obtain ⟨b,hb⟩ := not_forall.mp (mt (hi u x) hu)
  exact ⟨b,Finset.mem_univ _,mul_lt_mul_of_pos_left ((M.link b).gap hb) (M.positive _)⟩

end Design

/-- A unique attained optimum for a finite convex risk on the full space
has a strict excess gap outside every neighborhood, by compactness on one sphere. -/
theorem isolated {f : V → ℝ} (hc : ConvexOn ℝ univ f) (x : V)
    (hx : ∀ u, u ≠ x → f x < f u) {p : V → Prop} (hp : ∀ᶠ u in 𝓝 x, p u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u, f u - f x < ε → p u := by
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨b,hb,hb'⟩ := (isCompact_sphere x r).exists_forall_le'
    (continuousOn_univ.mp (hc.continuousOn isOpen_univ)).continuousOn (a := f x)
    (fun u hu => hx u fun he => by simp [he,hr.ne] at hu)
  refine ⟨b-f x,sub_pos.mpr hb,fun u hu => ha (lt_of_not_ge fun hn => ?_)⟩
  rw [dist_eq_norm] at hn
  let t := r / ‖u-x‖
  have hd := hr.trans_le hn
  have ht : 0 < t := div_pos hr hd
  have ht' : t ≤ 1 := (div_le_one hd).mpr hn
  let w := (1-t) • x + t • u
  have hw : w ∈ Metric.sphere x r := by
    rw [mem_sphere_iff_norm,show w-x=t • (u-x) by unfold w; rw [sub_smul,one_smul,smul_sub]; abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos ht,div_mul_cancel₀ _ hd.ne']
  have h : f w ≤ (1-t)*f x+t*f u := hc.2 (mem_univ _) (mem_univ _) (sub_nonneg.mpr ht') ht.le
    (by ring)
  linarith [hb' w hw,mul_lt_mul_of_pos_left (show f u < b by linarith) ht,
    mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hb.le)]

namespace Design
variable (M : Design B V) {G : V → Set A}

/-- Exact dimension for every locally decodable, antipodally incompatible decision. -/
theorem exact (hi : M.identifies) (ψ : V → A) (hψ : ∀ x, ∀ᶠ z in 𝓝 x, ψ z ∈ G x)
    (hd : ∀ x, x ≠ 0 → Disjoint (G x) (G (-x))) : Exact M.law G (finrank ℝ V) := by
  refine ⟨transport (E := V) ?_ (LinearEquiv.ofFinrankEq _ _ (dim_coord _)),fun d h => ?_⟩
  · refine both_of_excess ψ id M.convex (fun x z => ?_) (fun x => ?_)
    · rcases eq_or_ne z x with rfl|hz
      · exact le_rfl
      exact (M.unique hi x z hz).le
    exact isolated (risk_convex M.convex (M.nonneg x)) x (M.unique hi x) (hψ x)
  rw [← dim_coord d]
  refine Sphere.fixed_center (V := V) Subtype.val (M.continuous_law.comp continuous_subtype_val)
    (fun x => M.nonneg x.val) 0 (fun x => M.midway x.val) (fun x => hd x.val ?_) h
  exact norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp x.property).trans_ne one_ne_zero)

end Design
end ConvexReports.Targets.Comparison
