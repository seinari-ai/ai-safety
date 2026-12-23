import Statement
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Lp.lpHolder

/-! # Characterization by cancellation of transfers between level sets -/

noncomputable section
open MeasureTheory Set Module
open scoped Classical lp

namespace Elicitation

section Separation
variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integer dilations turn pointwise positivity, with gaps arbitrarily close to zero,
into separation of one closed convex set. This works for uncountable index sets. -/
theorem unbalanced_iff (v : I → E) :
    Unbalanced v ↔ ∃ f : E →L[ℝ] ℝ, ∀ i, 0 < f (v i) := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ _).closure isClosed_closure hn
    rw [map_zero] at hu
    refine ⟨f, fun i => ?_⟩
    have h := hu.trans (hf _ (subset_closure (subset_convexHull ℝ _ (mem_range_self i))))
    rw [map_smul, smul_eq_mul] at h
    exact pos_of_mul_pos_right h (by positivity)
  · rintro ⟨f, hf⟩
    choose n hn using fun i => exists_nat_one_div_lt (hf i)
    refine ⟨n, fun h => ?_⟩
    have half : range (fun i => ((n i : ℝ) + 1) • v i) ⊆ {x | 1 ≤ f x} := by
      refine range_subset_iff.mpr fun i => ?_
      rw [mem_ofPred_eq, map_smul, smul_eq_mul, mul_comm]
      exact ((div_lt_iff₀ (by positivity)).mp (hn i)).le
    have hzero : (1 : ℝ) ≤ f 0 := closure_minimal
      (convexHull_min half (convex_halfSpace_ge f.toLinearMap.isLinear 1))
      (isClosed_le continuous_const f.continuous) h
    rw [map_zero] at hzero
    exact zero_lt_one.not_ge hzero

/-- A bounded array of coefficients gives a continuous functional with those values on
coordinate vectors, even for uncountably many coordinates. -/
private theorem read_axes (a : I → ℝ) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∃ f : ℓ¹(I, ℝ) →L[ℝ] ℝ, ∀ i, f (axis i) = a i := by
  let T (i : I) := a i • ContinuousLinearMap.id ℝ ℝ
  have hT (i : I) : ‖T i‖ ≤ 1 := by
    exact (norm_smul_le (a i) (ContinuousLinearMap.id ℝ ℝ)).trans
      (mul_le_one₀ (ha i) (norm_nonneg (ContinuousLinearMap.id ℝ ℝ))
        ContinuousLinearMap.norm_id_le)
  refine ⟨(lp.tsumCLM ℝ I ℝ).comp (lp.mapCLM 1 T zero_le_one hT), fun i => ?_⟩
  change (∑' j, a j • (axis i) j) = a i
  rw [tsum_eq_single i]
  · simp [axis]
  · intro j hji
    rw [axis, lp.single_apply_ne _ _ _ hji, smul_zero]

end Separation

variable {Y R ι : Type*} [MeasurableSpace Y] {P : Set (ProbabilityMeasure Y)}

/-- Expectation on actual measurable functions, before identifying any null directions. -/
def expect (p : P) : Tests P →ₗ[ℝ] ℝ where
  toFun g := ∫ y, g.val y ∂p.val.toMeasure
  map_add' f g := integral_add (f.property.2 p) (g.property.2 p)
  map_smul' a f := integral_smul a f.val

/-- Read a separator back as an outcome loss. Each sum consists of finitely many tests. -/
def realize (b : ι → Tests P) (A : Panel R ι) (f : ℓ¹(R × ι, ℝ) →L[ℝ] ℝ) (r : R) :
    Tests P :=
  ((A.scale r : ℝ) + 1) • ∑ i ∈ A.seen r, f (axis (r, i)) • b i

theorem expect_realize (b : ι → Tests P) (A : Panel R ι) (f : ℓ¹(R × ι, ℝ) →L[ℝ] ℝ)
    (p : P) (r : R) : expect p (realize b A f r) = f (block (moment b) A p r) := by
  simp only [realize, block, map_smul, map_sum, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Conversely every family of losses arises this way. The scales absorb unbounded
variation in coefficient sizes from report to report. -/
theorem represent (b : Basis ι ℝ (Tests P)) (g : R → Tests P) :
    ∃ (A : Panel R ι) (f : ℓ¹(R × ι, ℝ) →L[ℝ] ℝ), realize b A f = g := by
  let c (r : R) := b.repr (g r)
  choose k hk using fun r => exists_nat_gt (∑ i ∈ (c r).support, ‖c r i‖)
  let A : Panel R ι := ⟨fun r => (c r).support, k⟩
  let a (j : R × ι) := c j.1 j.2 / ((k j.1 : ℝ) + 1)
  have ha (j : R × ι) : ‖a j‖ ≤ 1 := by
    obtain ⟨r, i⟩ := j
    change ‖c r i / ((k r : ℝ) + 1)‖ ≤ 1
    rw [norm_div, Real.norm_eq_abs ((k r : ℝ) + 1), abs_of_pos (by positivity),
      div_le_one (by positivity)]
    by_cases h : i ∈ (c r).support
    · exact (Finset.single_le_sum (f := fun i => ‖c r i‖) (fun _ _ => norm_nonneg _) h).trans
        ((hk r).le.trans (le_add_of_nonneg_right zero_le_one))
    · rw [Finsupp.notMem_support_iff.mp h, norm_zero]
      positivity
  obtain ⟨f, hf⟩ := read_axes a ha
  refine ⟨A, f, funext fun r => ?_⟩
  have he : ∑ i ∈ (c r).support, c r i • b i = g r := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, c] using b.linearCombination_repr (g r)
  unfold realize
  rw [Finset.smul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  rw [hf, smul_smul]
  change (((k r : ℝ) + 1) * (c r i / ((k r : ℝ) + 1))) • b i = _
  rw [mul_div_cancel₀ _ (by positivity)]

/-- A singleton argmin is equivalent to strict superiority to every other report. -/
theorem singleton_min_iff (h : R → ℝ) (r : R) :
    {t | ∀ s, h t ≤ h s} = {r} ↔ ∀ s, r ≠ s → h r < h s := by
  constructor
  · intro eq s hrs
    have best : ∀ t, h r ≤ h t := (Set.ext_iff.mp eq r).mpr rfl
    exact lt_of_not_ge fun hsr => hrs ((Set.ext_iff.mp eq s).mp fun t => hsr.trans (best t)).symm
  · intro strict
    ext t
    constructor
    · intro ht
      change t = r
      by_contra h
      exact (strict t (Ne.symm h)).not_ge (ht r)
    · rintro (rfl : t = r) s
      rcases eq_or_ne t s with rfl | h
      · exact le_rfl
      · exact (strict s h).le

theorem elicits_iff_transfers (Γ : P → R) (g : R → Tests P) :
    Elicits Γ (fun r => (g r).val) ↔
      ∀ e : Move (cells Γ), expect e.law (g e.src) < expect e.law (g e.dst) := by
  constructor
  · rintro ⟨_, h⟩ e
    have he : Γ e.law = e.src := e.origin
    rw [← he]
    exact (singleton_min_iff (fun r => expect e.law (g r)) (Γ e.law)).mp (h e.law)
      e.dst (he ▸ e.different)
  · intro h
    refine ⟨fun r => (g r).property, fun p => ?_⟩
    exact (singleton_min_iff (fun r => expect p (g r)) (Γ p)).mpr fun s hs =>
      h ⟨p, Γ p, s, rfl, hs⟩

/-- Every eliciting loss, with its actual values on outcomes, can be obtained from a
separator. Conversely each such separator produces an eliciting loss. -/
theorem elicits_iff_separator (b : Basis ι ℝ (Tests P)) (Γ : P → R) (L : R → Y → ℝ) :
    Elicits Γ L ↔ ∃ (A : Panel R ι) (f : ℓ¹(R × ι, ℝ) →L[ℝ] ℝ),
      (∀ e : Move (cells Γ), 0 < f (transfer (moment b) A e)) ∧
      L = fun r => (realize b A f r).val := by
  have readout (A : Panel R ι) (f : ℓ¹(R × ι, ℝ) →L[ℝ] ℝ) :
      Elicits Γ (fun r => (realize b A f r).val) ↔
        ∀ e : Move (cells Γ), 0 < f (transfer (moment b) A e) := by
    simp only [elicits_iff_transfers, expect_realize, transfer, map_sub, sub_pos]
  constructor
  · intro h
    obtain ⟨A, f, hg⟩ := represent b fun r => ⟨L r, h.1 r⟩
    exact ⟨A, f, (readout A f).mp (by rw [hg]; exact h), by rw [hg]⟩
  · rintro ⟨A, f, hf, rfl⟩
    exact (readout A f).mpr hf

/-- The geometric test is valid for every preassigned algebraic basis. -/
theorem elicitable_iff_noCancellation (b : Basis ι ℝ (Tests P)) (Γ : P → R) :
    Elicitable Γ ↔ NoCancellation (moment b) (cells Γ) := by
  constructor
  · rintro ⟨L, h⟩
    obtain ⟨A, f, hf, _⟩ := (elicits_iff_separator b Γ L).mp h
    exact ⟨A, (unbalanced_iff _).mpr ⟨f, hf⟩⟩
  · rintro ⟨A, h⟩
    obtain ⟨f, hf⟩ := (unbalanced_iff _).mp h
    exact ⟨_, (elicits_iff_separator b Γ _).mpr ⟨A, f, hf, rfl⟩⟩

/-- This version allows all report sets and retains reports with empty cells. -/
theorem elicitable_iff_geometry (Γ : P → R) : Elicitable Γ ↔ Geometry P (cells Γ) :=
  elicitable_iff_noCancellation (Basis.ofVectorSpace ℝ (Tests P)) Γ

/-- Frongillo–Kash–Becker 2016, §4, Question 1. -/
theorem question_one (P : Set (ProbabilityMeasure Y)) (k : ℕ) : QuestionOne P k :=
  fun Γ => elicitable_iff_geometry Γ

end Elicitation
