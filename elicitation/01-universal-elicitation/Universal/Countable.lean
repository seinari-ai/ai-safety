import Universal.Series
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Countable detection and countably many occupied cells
A countable part of the law family enforces integrability. A second countable
price space lets us keep a countable part of the weak inequalities. A countable
family of L¹ controls then suffices to add the exposing prices. These hypotheses
include arbitrary subfamilies of a finite simplex, with all boundary faces.
-/
noncomputable section
open Filter Set MeasureTheory Elicitation TopologicalSpace
open scoped Classical ENNReal Topology
namespace Universal

variable {Y R : Type*} [MeasurableSpace Y] {P : Set (ProbabilityMeasure Y)}

/-- On the indicated subfamily, the requirement that a measurable function be
integrable under every law already enforces integrability under the full family. -/
def Determines (A : Set P) := ∀ f : Y → ℝ, Measurable f →
  (∀ a ∈ A, Integrable f a.val.toMeasure) → ∀ p : P, Integrable f p.val.toMeasure

section Detection
variable (Γ : P → R)

abbrev Active (Γ : P → R) := range Γ → Tests P

def active (p : P) : range Γ := ⟨Γ p,mem_range_self p⟩

def violation (e : Pair Γ) : Set (Active Γ) :=
  {g | expect e.val.1 (g (active Γ e.val.2)) < expect e.val.1 (g (active Γ e.val.1))}

/-- The topology here is on active rows, so the cardinality of unoccupied reports
is irrelevant. -/
theorem detect [TopologicalSpace (Active Γ)] [SecondCountableTopology (Active Γ)]
    (op : ∀ e, IsOpen (violation Γ e)) {A : Set P} (hc : A.Countable) (ha : Determines A) :
    AllCountable Γ ↔ Irreversible (weakDrift Γ) := by
  refine ⟨?_,allCountable_of_irreversible⟩
  intro h
  obtain ⟨B,hB,hU⟩ := isOpen_iUnion_countable _ op
  apply (no_reverse_iff Γ).mpr
  intro p q ne
  let C := insert p (insert q (A ∪ B.image (fun e => e.val.1) ∪ B.image (fun e => e.val.2)))
  have hC : C.Countable := (((hc.union (hB.image _)).union (hB.image _)).insert q).insert p
  let Q : Set (ProbabilityMeasure Y) := Subtype.val '' C
  have sub : Q ⊆ P := by rintro _ ⟨a,_,rfl⟩; exact a.property
  obtain ⟨L,hl⟩ := h Q sub (hC.image _)
  let inc (a : P) (h : a ∈ C) : Q := ⟨a.val,a,h,rfl⟩
  let g (r : R) : Tests P := ⟨L r,(hl.1 r).1,ha _ (hl.1 r).1 fun a h =>
    (hl.1 r).2 (inc a <| Or.inr <| Or.inr <| Or.inl <| Or.inl h)⟩
  have pos (a b : P) (aa : a ∈ C) (bb : b ∈ C) (n : Γ a ≠ Γ b) :
      expect a (g (Γ a)) < expect a (g (Γ b)) :=
    (singleton_min_iff _ _).mp (hl.2 (inc a aa)) (restrict Γ sub (inc b bb)) n
  refine ⟨g,?_,pos p q (Or.inl rfl) (Or.inr (Or.inl rfl)) ne⟩
  intro a b
  by_contra! hn
  have nab : Γ a ≠ Γ b := fun e => by rw [e] at hn; exact lt_irrefl _ hn
  have bad : (fun r : range Γ => g r.val) ∈ ⋃ e, violation Γ e :=
    mem_iUnion.mpr ⟨⟨(a,b),nab⟩,hn⟩
  rw [← hU] at bad
  obtain ⟨e,he⟩ := mem_iUnion.mp bad
  obtain ⟨be,he⟩ := mem_iUnion.mp he
  exact (pos _ _ (Or.inr (Or.inr (Or.inl (Or.inr ⟨e,be,rfl⟩))))
    (Or.inr (Or.inr (Or.inr ⟨e,be,rfl⟩))) e.property).asymm he

/-- Pull a topology on active rows back to weak witnesses, ignoring unused reports. -/
theorem cover_active [TopologicalSpace (Active Γ)] [SecondCountableTopology (Active Γ)]
    (cont : ∀ p r, Continuous (fun g : Active Γ => expect p (g r)))
    (ir : Irreversible (weakDrift Γ)) : ∃ g : ℕ → Witness Γ, Covers g := by
  let res (f : Witness Γ) : Active Γ := fun r => f.val r.val
  let : TopologicalSpace (Witness Γ) := induced res inferInstance
  let : SecondCountableTopology (Witness Γ) := secondCountableTopology_induced _ _ res
  have hd : Continuous res := continuous_induced_dom
  apply dense_cover Γ _ ir
  intro e
  exact ((cont e.val.1 (active Γ e.val.2)).comp hd).sub
    ((cont e.val.1 (active Γ e.val.1)).comp hd)
end Detection

/-- Norm controls need not be laws in the family. In a countably generated
measurable space any sequence of finite measures is separable. -/
structure Controls (P : Set (ProbabilityMeasure Y)) where
  μ : ℕ → Measure Y
  sep : ∀ k, IsSeparable (μ k)
  int : ∀ f : Tests P, ∀ k, Integrable f.val (μ k)
  dom : ∀ p : P, ∃ k c, c ≠ (∞ : ℝ≥0∞) ∧ p.val.toMeasure ≤ c • μ k

namespace Controls
variable (D : Controls P)

def l1 (f : Tests P) (k : ℕ) := (D.int f k).toL1 f.val

theorem norm_eq (f : Tests P) (k : ℕ) : ‖D.l1 f k‖ = ∫ y, ‖f.val y‖ ∂D.μ k := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((D.int f k).coeFn_toL1.mono fun _ h => congrArg norm h)

theorem bound (f : Tests P) (p : P) (k : ℕ) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hd : p.val.toMeasure ≤ c • D.μ k) :
    expect p (normTest f) ≤ c.toReal * ‖D.l1 f k‖ := by
  rw [D.norm_eq,← smul_eq_mul,← integral_smul_measure]
  exact integral_mono_measure hd (Eventually.of_forall fun _ => norm_nonneg _)
    ((D.int f k).norm.smul_measure hc)

theorem cont {X : Type*} [TopologicalSpace X] {f : X → Tests P}
    (h : ∀ k, Continuous fun x => D.l1 (f x) k) (p : P) :
    Continuous (fun x => expect p (f x)) := by
  obtain ⟨k,c,hc,hd⟩ := D.dom p
  rw [continuous_iff_continuousAt]
  intro a
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp ((h k).tendsto a)).const_mul c.toReal
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) ht
  unfold l1
  rw [← map_sub,← Integrable.toL1_sub]
  exact (norm_integral_le_integral_norm (μ := p.val.toMeasure) (f x - f a).val).trans
    (D.bound (f x - f a) p k c hc hd)

include D in
theorem combine {Γ : P → R} (hr : (range Γ).Countable) {g : ℕ → Witness Γ}
    (h : Covers g) : Elicitable Γ := by
  rcases isEmpty_or_nonempty P with empty | has
  · exact extend_active Γ (fun _ => 0) fun p => isEmptyElim p
  let := hr.to_subtype
  obtain ⟨p⟩ := has
  let : Nonempty (range Γ) := ⟨active Γ p⟩
  obtain ⟨w,hw,hs⟩ := damp (fun i : ℕ × range Γ => fun n => ‖D.l1 ((g n).val i.2.val) i.1‖)
  apply h.combine w hw
  intro i
  obtain ⟨k,c,hc,hd⟩ := D.dom i.1
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n).le (cost_nonneg g i n))
    (fun n => ?_) ((hs (k,i.2)).mul_left c.toReal)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (D.bound _ _ k c hc hd) (hw n).le

include D in
theorem equivalences (Γ : P → R) (hr : (range Γ).Countable) :
    (Elicitable Γ ↔ Irreversible (weakDrift Γ)) ∧
    (∀ A : Set P, A.Countable → Determines A → (Elicitable Γ ↔ AllCountable Γ)) := by
  let := hr.to_subtype
  let : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  let := D.sep
  let F := range Γ → ∀ k, Lp ℝ 1 (D.μ k)
  let rows (g : Active Γ) : F := fun r => D.l1 (g r)
  let : TopologicalSpace (Active Γ) := induced rows inferInstance
  let : SecondCountableTopology (Active Γ) := secondCountableTopology_induced _ _ rows
  have hh : Continuous rows := continuous_induced_dom
  have cont (p : P) (r : range Γ) : Continuous (fun g : Active Γ => expect p (g r)) :=
    D.cont (f := fun g : Active Γ => g r)
      (fun k => (continuous_apply k).comp ((continuous_apply r).comp hh)) p
  have eq : Elicitable Γ ↔ Irreversible (weakDrift Γ) := by
    refine ⟨Elicitable.irreversible,fun ir => ?_⟩
    obtain ⟨g,hg⟩ := cover_active Γ cont ir
    exact D.combine hr hg
  refine ⟨eq,fun A hc ha => eq.trans (detect Γ (fun e => ?_) hc ha).symm⟩
  exact isOpen_lt (cont e.val.1 (active Γ e.val.2)) (cont e.val.1 (active Γ e.val.1))
end Controls

/-- All subfamilies, convex or not, including all faces of the closed simplex. -/
theorem finite_alphabet [Finite Y] [MeasurableSingletonClass Y] (Γ : P → R)
    (hr : (range Γ).Countable) : (Elicitable Γ ↔ Irreversible (weakDrift Γ)) ∧
    (Elicitable Γ ↔ AllCountable Γ) := by
  let D : Controls P := {
    μ := fun _ => Measure.count
    sep := fun _ => inferInstance
    int := fun _ _ => Integrable.of_finite
    dom := fun p => ⟨0,1,ENNReal.one_ne_top,by
      rw [one_smul,Measure.le_iff]
      intro s _
      rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · simp
      · exact prob_le_one.trans ((Measure.count_singleton x).symm.le.trans
          (measure_mono (singleton_subset_iff.mpr hx)))⟩ }
  obtain ⟨eq,h⟩ := D.equivalences Γ hr
  exact ⟨eq,h ∅ countable_empty fun _ _ _ _ => Integrable.of_finite⟩

/-- Bounded density relative to one of countably many reference laws in the family.
The density bound and the reference law may depend on the input. -/
theorem dominated [MeasurableSpace.CountablyGenerated Y] (Γ : P → R)
    (hr : (range Γ).Countable) (q : ℕ → P)
    (dom : ∀ p : P, ∃ k c, c ≠ (∞ : ℝ≥0∞) ∧ p.val.toMeasure ≤ c • (q k).val.toMeasure) :
    (Elicitable Γ ↔ Irreversible (weakDrift Γ)) ∧ (Elicitable Γ ↔ AllCountable Γ) := by
  let D : Controls P := ⟨fun k => (q k).val.toMeasure,fun _ => inferInstance,
    fun f k => f.property.2 (q k),dom⟩
  obtain ⟨eq,h⟩ := D.equivalences Γ hr
  refine ⟨eq,h _ (countable_range q) fun f _ hi p => ?_⟩
  obtain ⟨k,c,hc,hd⟩ := dom p
  exact ((hi _ (mem_range_self k)).smul_measure hc).mono_measure hd

end Universal
