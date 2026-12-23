import Proof
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Cancellation tests using event probabilities

Finite families of laws have a convex hull test. Arbitrary families whose transfers
span a finite-dimensional space have a closed cone test. Neither test requires a basis,
finite panels, scales or restrictions on the ambient measurable space.
-/

noncomputable section
open MeasureTheory Set Module
open scoped Classical ENNReal

namespace Elicitation

variable {Y R : Type*} [MeasurableSpace Y] {P : Set (ProbabilityMeasure Y)}

abbrev Event (Y : Type*) [MeasurableSpace Y] := {s : Set Y // MeasurableSet s}

/-- Put one copy of the law in the block for report `r`. -/
def placed (p : P) (r : R) (x : R × Event Y) : ℝ :=
  if r = x.1 then p.val.toMeasure.real x.2.val else 0

/-- It suffices to send mass to occupied cells. -/
abbrev Pair (Γ : P → R) := {z : P × P // Γ z.1 ≠ Γ z.2}

def drift (Γ : P → R) (e : Pair Γ) : R × Event Y → ℝ :=
  placed e.val.1 (Γ e.val.2) - placed e.val.1 (Γ e.val.1)

/-- No probability mixture of transfers leaves the measure at every report unchanged. -/
def NoExactBalance (Γ : P → R) : Prop := 0 ∉ convexHull ℝ (range (drift Γ))

section Mixtures
variable {I : Type*} [Fintype I] (p : I → P) (a : I → ℝ)

private def mix : Measure Y := ∑ i, ENNReal.ofReal (a i) • (p i).val.toMeasure

private theorem mix_apply (ha : ∀ i, 0 ≤ a i) (s : Set Y) :
    mix p a s = ENNReal.ofReal (∑ i, a i * (p i).val.toMeasure.real s) := by
  simp only [mix, Measure.finsetSum_apply, measureReal_def]
  rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
    (f := fun i => a i * ((p i).val.toMeasure s).toReal)
    (fun i _ => mul_nonneg (ha i) ENNReal.toReal_nonneg)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (ha i),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem mix_integral (ha : ∀ i, 0 ≤ a i) (g : Tests P) :
    (∫ y, g.val y ∂mix p a) = ∑ i, a i * expect (p i) g := by
  unfold mix
  rw [integral_finsetSum_measure
    (fun i _ => (g.property.2 (p i)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (ha i)]
  rfl

/-- Equality of incoming and outgoing measures implies equality of total expected scores. -/
private theorem equal_totals (ha : ∀ i, 0 ≤ a i) (u v : I → R) (g : R → Tests P)
    (h : ∑ i, a i • placed (p i) (u i) = ∑ i, a i • placed (p i) (v i)) :
    ∑ i, a i * expect (p i) (g (u i)) = ∑ i, a i * expect (p i) (g (v i)) := by
  let w (k : I → R) (r : R) (i : I) := if k i = r then a i else 0
  have hw (k : I → R) (r : R) (i : I) : 0 ≤ w k r i := by
    unfold w
    split <;> simp [ha]
  have same (r : R) : mix p (w u r) = mix p (w v r) := by
    apply Measure.ext
    intro s hs
    rw [mix_apply p _ (hw u r), mix_apply p _ (hw v r)]
    apply congrArg ENNReal.ofReal
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, placed, w,
      mul_ite, ite_mul, zero_mul, mul_zero] using congrFun h (r, ⟨s, hs⟩)
  let t := Finset.univ.image u ∪ Finset.univ.image v
  have total (k : I → R) (hk : ∀ i, k i ∈ t) :
      ∑ i, a i * expect (p i) (g (k i)) = ∑ r ∈ t, ∫ y, (g r).val y ∂mix p (w k r) := by
    simp_rw [fun r => mix_integral p _ (hw k r) (g r)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w, ite_mul, zero_mul, Finset.sum_ite_eq, if_pos (hk i)]
  rw [total u (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ i))),
      total v (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i)))]
  simp_rw [same]

private def parts (i : I ⊕ I) : ℝ := Sum.elim (fun j => (a j)⁺) (fun j => (a j)⁻) i

private theorem exchange {M : Type*} [AddCommGroup M] [Module ℝ M] (f : P → R → M)
    (u v : I → R) :
    (∑ i, parts a i • f (Sum.elim p p i) (Sum.elim u v i) =
      ∑ i, parts a i • f (Sum.elim p p i) (Sum.elim v u i)) ↔
    ∑ i, a i • (f (p i) (u i) - f (p i) (v i)) = 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← sub_eq_sub_iff_add_eq_add,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp only [parts, Sum.elim_inl, Sum.elim_inr, ← sub_smul, posPart_sub_negPart,
    smul_sub, Finset.sum_sub_distrib, sub_eq_zero]

/-- Splitting signed coefficients into two oppositely directed nonnegative shipments
extends the measure argument to every real linear relation among transfers. -/
private theorem signed_totals (u v : I → R) (g : R → Tests P)
    (h : ∑ i, a i • (placed (p i) (u i) - placed (p i) (v i)) = 0) :
    ∑ i, a i • (expect (p i) (g (u i)) - expect (p i) (g (v i))) = 0 := by
  have hw : ∀ i, 0 ≤ parts a i := by
    rintro (i | i)
    · exact posPart_nonneg _
    · exact negPart_nonneg _
  apply (exchange p a (fun q r => expect q (g r)) u v).mp
  exact equal_totals _ _ hw _ _ g ((exchange p a placed u v).mpr h)

end Mixtures

/-- Two successive weak and tie-breaking losses rule out every finite trade. A single
real-valued strictly eliciting loss need not exist on the original domain. -/
theorem lexicographic (Γ : P → R) (g h : R → Tests P)
    (weak : ∀ p q, expect p (g (Γ p)) ≤ expect p (g (Γ q)))
    (tie : ∀ p q, Γ p ≠ Γ q → expect p (g (Γ p)) = expect p (g (Γ q)) →
      expect p (h (Γ p)) < expect p (h (Γ q))) : NoExactBalance Γ := by
  intro hz
  obtain ⟨I, inst, a, z, ha, hsum, hz', hzero⟩ := mem_convexHull_iff_exists_fintype.mp hz
  choose e he using hz'
  let p (i : I) := (e i).val.1
  let u (i : I) := Γ (p i)
  let v (i : I) := Γ (e i).val.2
  simp_rw [← he, drift, smul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hzero
  have total (G : R → Tests P) :
      ∑ i, a i * (expect (p i) (G (v i)) - expect (p i) (G (u i))) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    exact equal_totals p a ha v u G hzero
  have hweak (i : I) : 0 ≤ a i * (expect (p i) (g (v i)) - expect (p i) (g (u i))) :=
    mul_nonneg (ha i) (sub_nonneg.mpr (weak _ _))
  have strict (i : I) (hi : 0 < a i) :
      0 < a i * (expect (p i) (h (v i)) - expect (p i) (h (u i))) := by
    have eq := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hweak i)).mp (total g) i
      (Finset.mem_univ i)
    exact mul_pos hi (sub_pos.mpr (tie _ _ (e i).property
      (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hi.ne')).symm))
  obtain ⟨j, hj, hj'⟩ := (Finset.sum_pos_iff_of_nonneg (s := Finset.univ)
    (fun i _ => ha i)).mp (hsum ▸ zero_lt_one : 0 < ∑ i, a i)
  refine (total h).not_gt (Finset.sum_pos' ?_ ⟨j, hj, strict j hj'⟩)
  intro i _
  rcases (ha i).eq_or_lt with eq | gt
  · rw [← eq, zero_mul]
  · exact (strict i gt).le

/-- A balanced finite trade rules out strict elicitation for any family of laws. -/
theorem Elicitable.noExactBalance {Γ : P → R} (h : Elicitable Γ) : NoExactBalance Γ := by
  obtain ⟨L, hL⟩ := h
  let g (r : R) : Tests P := ⟨L r, hL.1 r⟩
  exact lexicographic Γ 0 g (by simp) fun p q hne _ =>
    (elicits_iff_transfers Γ g).mp hL ⟨p, Γ p, Γ q, rfl, hne⟩

private def eventTest (P : Set (ProbabilityMeasure Y)) (s : Event Y) : Tests P :=
  ⟨s.val.indicator (fun _ => 1), measurable_const.indicator s.property,
    fun _ => (integrable_const _).indicator s.property⟩

private theorem eventTest_expect (p : P) (s : Event Y) :
    expect p (eventTest P s) = p.val.toMeasure.real s.val := by
  change (∫ y, s.val.indicator (fun _ => (1 : ℝ)) y ∂p.val.toMeasure) = _
  rw [integral_indicator_const _ s.property, smul_eq_mul, mul_one]

/-- A separator in the product topology uses a finite linear combination of event coordinates. -/
private theorem read_events (P : Set (ProbabilityMeasure Y))
    (f : (R × Event Y → ℝ) →L[ℝ] ℝ) :
    ∃ g : R → Tests P, ∀ (p : P) (r : R), f (placed p r) = expect p (g r) := by
  let π (i : R × Event Y) : (R × Event Y → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have hf : f.toLinearMap ∈ Submodule.span ℝ (range π) :=
    (LinearMap.mem_span_iff_continuous _).mpr f.continuous
  change ∃ g : R → Tests P, ∀ (p : P) (r : R), f.toLinearMap (placed p r) = expect p (g r)
  generalize f.toLinearMap = φ at hf ⊢
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨r, s⟩, rfl⟩ := hx
    refine ⟨fun t => if t = r then eventTest P s else 0, fun p t => ?_⟩
    change placed p t (r, s) = _
    by_cases h : t = r <;> simp [placed, h, eventTest_expect]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, hg⟩ := hx
    obtain ⟨h, hh⟩ := hy
    exact ⟨g + h, by simp [hg, hh]⟩
  | smul a x _ hx =>
    obtain ⟨g, hg⟩ := hx
    exact ⟨a • g, by simp [hg]⟩

/-- An unused report can be priced one unit above a fixed occupied report, even if
optimal risks across the law family are unbounded. -/
theorem extend_active (Γ : P → R) (g : R → Tests P)
    (h : ∀ p q, Γ p ≠ Γ q → expect p (g (Γ p)) < expect p (g (Γ q))) : Elicitable Γ := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨fun r => (g r).val, fun r => (g r).property, fun p => isEmptyElim p⟩
  obtain ⟨p₀⟩ := hP
  let one := eventTest P (⟨univ, MeasurableSet.univ⟩ : Event Y)
  let G (r : R) := if r ∈ range Γ then g r else g (Γ p₀) + one
  have active (p : P) : G (Γ p) = g (Γ p) := if_pos (mem_range_self p)
  refine ⟨_, (elicits_iff_transfers Γ G).mpr ?_⟩
  intro e
  have hsrc : Γ e.law = e.src := e.origin
  rw [← hsrc, active]
  by_cases hr : e.dst ∈ range Γ
  · obtain ⟨q, hq⟩ := hr
    rw [← hq, active]
    exact h e.law q (fun he => e.different (hsrc.symm.trans (he.trans hq)))
  · have hle : expect e.law (g (Γ e.law)) ≤ expect e.law (g (Γ p₀)) := by
      rcases eq_or_ne (Γ e.law) (Γ p₀) with eq | ne
      · rw [eq]
      · exact (h e.law p₀ ne).le
    rw [show G e.dst = g (Γ p₀) + one from if_neg hr, map_add, eventTest_expect, probReal_univ]
    exact hle.trans_lt (lt_add_one _)

/-- **Finite-family theorem.** An arbitrary outcome space and arbitrary report set are allowed.
The inputs to the convex-hull test are just the cell memberships and event probabilities. -/
theorem finite_laws (Γ : P → R) [Finite P] : Elicitable Γ ↔ NoExactBalance Γ := by
  refine ⟨Elicitable.noExactBalance, fun hz => ?_⟩
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((finite_range (drift Γ)).isClosed_convexHull ℝ) hz
  rw [map_zero] at hu
  obtain ⟨g, hg⟩ := read_events P f
  apply extend_active Γ g
  intro p q hne
  let e : Pair Γ := ⟨(p, q), hne⟩
  have h := hu.trans (hf _ (subset_convexHull ℝ _ (mem_range_self e)))
  rw [drift, map_sub, hg, hg, sub_pos] at h
  exact h

section Cone

variable {I E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A move is reversible in the limit if its negative lies in the closed cone of moves. -/
def Irreversible (v : I → E) : Prop :=
  ∀ i, -v i ∉ closure (PointedCone.hull ℝ (range v) : Set E)

/-- A strict linear price gives the closed-cone obstruction even in infinite rank. -/
theorem strict_irreversible (v : I → E) (f : E →L[ℝ] ℝ) (hf : ∀ i, 0 < f (v i)) :
    Irreversible v := by
  have hs : (PointedCone.hull ℝ (range v) : Set E) ⊆ {x | 0 ≤ f x} := by
    intro x hx
    obtain ⟨a, ha, hpos, rfl⟩ := PointedCone.mem_hull_set.mp hx
    change 0 ≤ f _
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun y hy => ?_
    obtain ⟨i, rfl⟩ := ha hy
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (hpos _) (hf i).le
  intro i hi
  have hn : 0 ≤ f (-v i) := closure_minimal hs (isClosed_le continuous_const f.continuous) hi
  rw [map_neg, neg_nonneg] at hn
  exact (hf i).not_ge hn

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- In finite rank a finite sum of weak prices suffices, even with uncountably many
moves. The selected prices span the restrictions of all the individual witnesses. -/
private theorem strict_of_irreversible (v : I → E)
    [FiniteDimensional ℝ (Submodule.span ℝ (range v))] (h : Irreversible v) :
    ∃ f : E →L[ℝ] ℝ, ∀ i, 0 < f (v i) := by
  let C : ProperCone ℝ E := ⟨(PointedCone.hull ℝ (range v)).closure, isClosed_closure⟩
  choose f hf hg using fun i => C.hyperplane_separation_point (x₀ := -v i) (h i)
  have hn (i j : I) : 0 ≤ f i (v j) :=
    hf i _ (subset_closure (PointedCone.subset_hull (mem_range_self j)))
  let U := Submodule.span ℝ (range v)
  let b (i : I) := (f i).toLinearMap.domRestrict U
  obtain ⟨t, ht, _, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (range b)
  choose k hk using fun x : t => ht x.property
  refine ⟨∑ x : t, f (k x), fun i => ?_⟩
  rw [sum_apply]
  refine Finset.sum_pos' (fun x _ => hn _ _) ?_
  by_contra! hzero
  let u : U := ⟨v i, Submodule.subset_span (mem_range_self i)⟩
  have zero : (t : Set (U →ₗ[ℝ] ℝ)) ⊆ (LinearMap.applyₗ u : (U →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ).ker := by
    intro x hx
    let y : t := ⟨x, hx⟩
    change y.val u = 0
    rw [← hk y]
    exact (hzero y (Finset.mem_univ _)).antisymm (hn _ _)
  have bi : b i ∈ Submodule.span ℝ (t : Set (U →ₗ[ℝ] ℝ)) := by
    rw [hspan]
    exact Submodule.subset_span (mem_range_self _)
  have he : f i (v i) = 0 := Submodule.span_le.mpr zero bi
  have hi := hg i
  rw [map_neg, he, neg_zero] at hi
  exact lt_irrefl _ hi

end Cone

/-- A vector of prices preserves real linear relations between transfers, hence factors
through their span. In finite rank this linear functional extends continuously. -/
private theorem price_transfers (Γ : P → R) (g : R → Tests P)
    [FiniteDimensional ℝ (Submodule.span ℝ (range (drift Γ)))] :
    ∃ f : (R × Event Y → ℝ) →L[ℝ] ℝ, ∀ e : Pair Γ, f (drift Γ e) =
      expect e.val.1 (g (Γ e.val.2)) - expect e.val.1 (g (Γ e.val.1)) := by
  let cost (e : Pair Γ) := expect e.val.1 (g (Γ e.val.2)) - expect e.val.1 (g (Γ e.val.1))
  let A := Finsupp.linearCombination ℝ (drift Γ)
  let B := Finsupp.linearCombination ℝ cost
  have ker : A.ker ≤ B.ker := by
    intro a ha
    simp only [LinearMap.mem_ker, A, B, Finsupp.linearCombination_apply, Finsupp.sum] at ha ⊢
    rw [← Finset.sum_coe_sort] at ha ⊢
    exact signed_totals (fun i : a.support => i.val.val.1) (fun i => a i.val)
      (fun i => Γ i.val.val.2) (fun i => Γ i.val.val.1) g ha
  have : FiniteDimensional ℝ A.range := by
    unfold A
    rw [Finsupp.range_linearCombination]
    infer_instance
  let b := (A.ker.liftQ B ker).comp A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨f, hf⟩ := StrongDual.exists_extension A.range (LinearMap.toContinuousLinearMap b)
  have he (a : Pair Γ →₀ ℝ) : f (A a) = B a := by
    have h := hf ⟨A a, LinearMap.mem_range_self A a⟩
    change f (A a) = (A.ker.liftQ B ker) (A.quotKerEquivRange.symm ⟨A a, _⟩) at h
    rw [LinearMap.quotKerEquivRange_symm_apply_image] at h
    exact h
  refine ⟨f, fun e => ?_⟩
  simpa only [A, B, Finsupp.linearCombination_single, one_smul] using he (Finsupp.single e 1)

/-- **Finite-rank theorem.** The condition uses just the law at each source cell,
the other occupied cells and the ordinary product closure of their conic hull. -/
theorem finite_rank (Γ : P → R) [FiniteDimensional ℝ (Submodule.span ℝ (range (drift Γ)))] :
    Elicitable Γ ↔ Irreversible (drift Γ) := by
  constructor
  · rintro ⟨L, hL⟩
    let g (r : R) : Tests P := ⟨L r, hL.1 r⟩
    obtain ⟨f, hf⟩ := price_transfers Γ g
    apply strict_irreversible _ f
    intro e
    rw [hf, sub_pos]
    exact (elicits_iff_transfers Γ g).mp hL ⟨_, _, _, rfl, e.property⟩
  · intro h
    obtain ⟨f, hf⟩ := strict_of_irreversible _ h
    obtain ⟨g, hg⟩ := read_events P f
    apply extend_active Γ g
    intro p q hpq
    have hpos := hf ⟨(p, q), hpq⟩
    rw [drift, map_sub, hg, hg, sub_pos] at hpos
    exact hpos

/-- The cone criterion applies to arbitrary sets of laws on finite alphabets. -/
theorem finite_alphabets [Finite Y] [Finite R] (Γ : P → R) :
    Elicitable Γ ↔ Irreversible (drift Γ) := finite_rank Γ

end Elicitation
