import Geometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Countably many laws: a closed cone test without panels, scales, or pointwise margins

The topology tests the report-labelled signed measures against every array of
common integrable sections. Here we combine weak witnesses using one positive
series converging in all active L¹ seminorms. `Continuum` handles open simplices.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal

namespace Elicitation

/-- A single sequence of positive weights works for all the rows of a countable array. -/
theorem damp {I : Type*} [Countable I] [Nonempty I] (M : I → ℕ → ℝ) :
    ∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧ ∀ i, Summable (fun n => w n * M i n) := by
  obtain ⟨a, ha⟩ := exists_surjective_nat I
  let d (n : ℕ) := 1 + ∑ k ∈ Finset.range (n+1), ‖M (a k) n‖
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  let w (n : ℕ) := (1/2 : ℝ)^n / d n
  have hw (n : ℕ) : 0 < w n := div_pos (by positivity) (hd _)
  refine ⟨w, hw, fun i => ?_⟩
  obtain ⟨k, rfl⟩ := ha i
  apply Summable.of_norm_bounded_eventually_nat summable_geometric_two
  filter_upwards [eventually_ge_atTop k] with n hn
  have h : ‖M (a k) n‖ ≤ d n :=
    (Finset.single_le_sum (f := fun j => ‖M (a j) n‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_add_of_nonneg_left zero_le_one)
  rw [norm_mul, Real.norm_eq_abs (w n), abs_of_pos (hw n)]
  exact (mul_le_mul_of_nonneg_left h (hw n).le).trans (div_mul_cancel₀ _ (hd n).ne').le

variable {Y R : Type*} [MeasurableSpace Y] {P : Set (ProbabilityMeasure Y)}

/-- The pointwise real series, extended by zero where it diverges, is integrable. -/
private theorem integrate_series {μ : Measure Y} (F : ℕ → Y → ℝ) (hm : ∀ n, Measurable (F n))
    (hi : ∀ n, Integrable (F n) μ) (hs : Summable (fun n => ∫ y, ‖F n y‖ ∂μ)) :
    Integrable (fun y => ∑' n, F n y) μ ∧
    HasSum (fun n => ∫ y, F n y ∂μ) (∫ y, ∑' n, F n y ∂μ) := by
  refine ⟨⟨(Measurable.tsum hm).aestronglyMeasurable, ?_⟩,
    hasSum_integral_of_summable_integral_norm hi hs⟩
  rw [hasFiniteIntegral_def]
  calc
    _ ≤ ∫⁻ y, ∑' n, ‖F n y‖ₑ ∂μ := lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = ∑' n, ENNReal.ofReal (∫ y, ‖F n y‖ ∂μ) := by
      rw [lintegral_tsum (fun n => (hm n).enorm.aemeasurable)]
      exact tsum_congr fun n => (ofReal_integral_norm_eq_lintegral_enorm (hi n)).symm
    _ < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hs]
      exact ENNReal.ofReal_lt_top

/-- Countably many section arrays can be summed with positive coefficients on the
active reports. For unoccupied reports we can independently assign zero. -/
private theorem positive_sum (Γ : P → R) [Countable P] [Nonempty P] (g : ℕ → R → Tests P) :
    ∃ (w : ℕ → ℝ) (G : R → Tests P), (∀ n, 0 < w n) ∧ ∀ p q : P,
      HasSum (fun n => w n * expect p (g n (Γ q))) (expect p (G (Γ q))) := by
  let M (i : P × P) (n : ℕ) := ∫ y, ‖(g n (Γ i.2)).val y‖ ∂i.1.val.toMeasure
  obtain ⟨w, hw, hs⟩ := damp M
  let F (r : R) (n : ℕ) (y : Y) := w n * (g n r).val y
  have hm (r : R) (n : ℕ) : Measurable (F r n) :=
    measurable_const.mul (g n r).property.1
  have sum (p q : P) := integrate_series (μ := p.val.toMeasure) (F (Γ q)) (hm _)
    (fun n => ((g n (Γ q)).property.2 p).const_mul _) (by
      convert hs (p, q) using 1
      funext n
      simp only [F, M, norm_mul, Real.norm_eq_abs (w n), abs_of_pos (hw n), integral_const_mul])
  let active (r : R) (h : r ∈ range Γ) : Tests P :=
    ⟨fun y => ∑' n, F r n y, Measurable.tsum (hm r), fun p => by
      obtain ⟨q, rfl⟩ := h
      exact (sum p q).1⟩
  let G (r : R) : Tests P := if h : r ∈ range Γ then active r h else 0
  refine ⟨w, G, hw, fun p q => ?_⟩
  rw [show G (Γ q) = active (Γ q) (mem_range_self q) from dif_pos (mem_range_self q)]
  simpa only [F, integral_const_mul, expect, LinearMap.coe_mk, AddHom.coe_mk, active] using
    (sum p q).2

/-- Coordinates of a report-labelled transfer in the weak pairing with integrable sections. -/
def weakDrift (Γ : P → R) (e : Pair Γ) (g : R → Tests P) : ℝ :=
  expect e.val.1 (g (Γ e.val.2)) - expect e.val.1 (g (Γ e.val.1))

/-- A continuous price in this topology reads finitely many coordinates. Their linear
combination is itself one array of measurable, integrable sections. -/
private theorem read_weak (Γ : P → R) (f : ((R → Tests P) → ℝ) →L[ℝ] ℝ) :
    ∃ g : R → Tests P, ∀ e, f (weakDrift Γ e) = weakDrift Γ e g := by
  let π (i : R → Tests P) : ((R → Tests P) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have hf : f.toLinearMap ∈ Submodule.span ℝ (range π) :=
    (LinearMap.mem_span_iff_continuous _).mpr f.continuous
  change ∃ g : R → Tests P, ∀ e, f.toLinearMap (weakDrift Γ e) = weakDrift Γ e g
  generalize f.toLinearMap = φ at hf ⊢
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact ⟨g, fun _ => rfl⟩
  | zero => exact ⟨0, by simp [weakDrift]⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, hg⟩ := hx
    obtain ⟨h, hh⟩ := hy
    refine ⟨g + h, fun e => ?_⟩
    rw [LinearMap.add_apply, hg, hh]
    simp only [weakDrift, Pi.add_apply, map_add, add_sub_add_comm]
  | smul a x _ hx =>
    obtain ⟨g, hg⟩ := hx
    refine ⟨a • g, fun e => ?_⟩
    rw [LinearMap.smul_apply, hg]
    simp only [weakDrift, Pi.smul_apply, map_smul, smul_sub]

theorem Elicitable.irreversible {Γ : P → R} (h : Elicitable Γ) : Irreversible (weakDrift Γ) := by
  obtain ⟨L, hL⟩ := h
  let g (r : R) : Tests P := ⟨L r, hL.1 r⟩
  apply strict_irreversible _ (ContinuousLinearMap.proj g)
  intro e
  exact sub_pos.mpr ((elicits_iff_transfers Γ g).mp hL ⟨_, _, _, rfl, e.property⟩)

/-- Individual moves can be exposed without assuming countability. -/
theorem expose {Γ : P → R} (e : Pair Γ)
    (h : -weakDrift Γ e ∉ closure (PointedCone.hull ℝ (range (weakDrift Γ)) :
      Set ((R → Tests P) → ℝ))) :
    ∃ g, (∀ j, 0 ≤ weakDrift Γ j g) ∧ 0 < weakDrift Γ e g := by
  let C : ProperCone ℝ ((R → Tests P) → ℝ) :=
    ⟨(PointedCone.hull ℝ (range (weakDrift Γ))).closure, isClosed_closure⟩
  obtain ⟨f, hf, hg⟩ := C.hyperplane_separation_point (x₀ := -weakDrift Γ e) h
  obtain ⟨g, he⟩ := read_weak Γ f
  rw [map_neg, neg_lt_zero] at hg
  refine ⟨g, fun j => ?_, hg.trans_eq (he e)⟩
  rw [← he]
  exact hf _ (subset_closure (PointedCone.subset_hull (mem_range_self j)))

/-- Weak inequalities on moves include every pair of occupied reports. -/
theorem weak_expect {Γ : P → R} {g : R → Tests P} (h : ∀ j, 0 ≤ weakDrift Γ j g)
    (p q : P) : expect p (g (Γ p)) ≤ expect p (g (Γ q)) := by
  rcases eq_or_ne (Γ p) (Γ q) with eq | ne
  · rw [eq]
  · exact sub_nonneg.mp (h ⟨(p,q),ne⟩)

/-- Combine weak witnesses if they jointly cover the moves and their positive
series can be realized by actual outcome sections. -/
theorem combine_witnesses (Γ : P → R) (g : ℕ → R → Tests P) (w : ℕ → ℝ) (G : R → Tests P)
    (hw : ∀ n, 0 < w n) (hn : ∀ n j, 0 ≤ weakDrift Γ j (g n))
    (hp : ∀ e, ∃ n, 0 < weakDrift Γ e (g n))
    (hs : ∀ p q : P, HasSum (fun n => w n * expect p (g n (Γ q))) (expect p (G (Γ q)))) :
    Elicitable Γ := by
  apply extend_active Γ G
  intro p q ne
  let e : Pair Γ := ⟨(p,q),ne⟩
  have hsum : HasSum (fun n => w n * weakDrift Γ e (g n)) (weakDrift Γ e G) := by
    simpa only [e, weakDrift, mul_sub] using (hs p q).sub (hs p p)
  obtain ⟨n, hpos⟩ := hp e
  apply sub_pos.mp
  change 0 < weakDrift Γ e G
  rw [← hsum.tsum_eq]
  exact hsum.summable.tsum_pos (fun k => mul_nonneg (hw k).le (hn k e)) n
    (mul_pos (hw n) hpos)

/-- **Countable law theorem.** No bound on outcome or report cardinalities, loss
magnitudes, positive gaps, or dimension. Closure is ordinary product closure. -/
theorem countable_laws (Γ : P → R) [Countable P] :
    Elicitable Γ ↔ Irreversible (weakDrift Γ) := by
  refine ⟨Elicitable.irreversible, fun h => ?_⟩
  rcases isEmpty_or_nonempty (Pair Γ) with hempty | hne
  · exact extend_active Γ 0 fun p q ne => isEmptyElim (⟨(p,q), ne⟩ : Pair Γ)
  have : Nonempty P := ⟨hne.some.val.1⟩
  obtain ⟨a, ha⟩ := exists_surjective_nat (Pair Γ)
  choose g hn hp using fun n => expose (a n) (h _)
  obtain ⟨w, G, hw, hs⟩ := positive_sum Γ g
  refine combine_witnesses Γ g w G hw hn (fun e => ?_) hs
  obtain ⟨n, rfl⟩ := ha e
  exact ⟨n, hp n⟩

end Elicitation
