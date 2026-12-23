import ConvexReports.Mixture
import ConvexReports.Envelope
import Mathlib.Analysis.Convex.Radon
import Mathlib.Data.Fintype.Powerset

/-!
# A sparse geometric characterization of calibration dimension

There are two hypergraphs on the laws. Forbidden families have no correct
common decision. A cut need not be forbidden: it is a family whose good
surrogate sublevels we choose to make disjoint. Every forbidden family must
contain a cut. Helly's theorem bounds cut size by dimension plus one.
-/

noncomputable section
open Set Module
open scoped Classical
namespace ConvexReports

variable {I A Y E : Type*}

/-- Failure of a common decision is witnessed by finitely many laws. -/
def FiniteWitness (Γ : I → Set A) : Prop := ∀ s : Set I,
  (¬∃ a, ∀ i ∈ s, a ∈ Γ i) → ∃ t : Finset I, ↑t ⊆ s ∧ ¬∃ a, ∀ i ∈ t, a ∈ Γ i

theorem finiteWitness_laws [Finite I] (Γ : I → Set A) : FiniteWitness Γ := by
  intro s h
  exact ⟨s.toFinite.toFinset, by simp, by simpa using h⟩

theorem finiteWitness_actions [Finite A] (Γ : I → Set A) : FiniteWitness Γ := by
  intro s h
  push Not at h
  choose i hi hb using h
  refine ⟨(finite_range i).toFinset, ?_, ?_⟩
  · rw [Finite.coe_toFinset]
    exact range_subset_iff.mpr hi
  · rintro ⟨a,ha⟩
    exact hb a (ha (i a) (by simp))

variable [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A certificate consists of points, heights and thresholds; one panel per
law; and one mixture and one panel per selected small family of laws. -/
structure Design (P : I → Vector Y) (Γ : I → Set A) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  marks : Marks Y I E
  b : Vector I
  gap : ∀ i, marks.cost P i < b i
  floors : Floors P marks
  cuts : Set (Finset I)
  size : ∀ t ∈ cuts, t.card ≤ finrank ℝ E + 1
  covers : ∀ s : Finset I, (¬∃ a, ∀ i ∈ s, a ∈ Γ i) → ∃ t ∈ cuts, t ⊆ s
  cert : ∀ t : cuts, Barrier (fun i : t.val => P i) (fun i => b i) E
  valid : ∀ t, marks.admits (cert t).plane

variable {P : I → Vector Y} {Γ : I → Set A} {L : Loss Y E} {ψ : E → A}

namespace Design
variable (D : Design P Γ E)

def panels : I ⊕ D.cuts → Panel Y E := Sum.elim D.floors.atLaw (fun t => (D.cert t).plane)

theorem valid_all (j : I ⊕ D.cuts) : D.marks.admits (D.panels j) := by
  cases j with
  | inl i => exact D.floors.valid i
  | inr t => exact D.valid t

/-- If every cut is excluded, all subthreshold laws at a report have a
common decision. The link takes that decision, with no continuity hypothesis. -/
theorem decode (hf : FiniteWitness Γ) (hp : ∀ i y, 0 ≤ P i y)
    (hu : ∀ j, (D.panels j).Under L) (u : E) :
    ∃ a, ∀ i, risk L (P i) u < D.b i → a ∈ Γ i := by
  let s := {i | risk L (P i) u < D.b i}
  change ∃ a, ∀ i ∈ s, a ∈ Γ i
  by_contra h
  obtain ⟨r,hr,hbad⟩ := hf s h
  obtain ⟨t,ht,htr⟩ := D.covers r hbad
  exact (D.cert ⟨t,ht⟩).excludes (fun i => hp i) (hu (.inr ⟨t,ht⟩)) u
    (fun i => hr (htr i.property))

variable [Nonempty I]

theorem realize (hf : FiniteWitness Γ) (hp : ∀ i y, 0 ≤ P i y)
    (hb : Panel.Bounded D.panels) :
    ∃ ψ, Calibrated P Γ (Panel.roof D.panels) ψ := by
  have hu := Panel.under_roof hb
  choose ψ hψ using D.decode hf hp hu
  refine ⟨ψ,fun i => ⟨?_,D.marks.site i, D.b i - D.marks.cost P i,
    sub_pos.mpr (D.gap i), fun u hi => ?_⟩⟩
  · refine ⟨(D.floors.atLaw i).value (P i), ?_⟩
    rintro _ ⟨u,rfl⟩
    exact (D.floors.atLaw i).lower (hu (.inl i)) (hp i) (D.floors.balance i) u
  · have h := le_of_not_gt fun hlt => hi (hψ u i hlt)
    linarith [D.marks.anchored hp D.valid_all i]

end Design

variable [FiniteDimensional ℝ E]

/-- Extract one cut of at most `d + 1` laws from an incompatible family. -/
theorem small_core {F : I → E → ℝ} (hc : ∀ i, ConvexOn ℝ univ (F i))
    (b : Vector I) (s : Finset I) (hs : ∀ u, ¬∀ i ∈ s, F i u < b i) :
    ∃ t ⊆ s, t.card ≤ finrank ℝ E + 1 ∧ ∀ u, ¬∀ i ∈ t, F i u < b i := by
  let U := fun i => {u | u ∈ (univ : Set E) ∧ F i u < b i}
  by_contra! h
  have hc' : ∀ i ∈ s, Convex ℝ (U i) := fun i _ => (hc i).convex_lt (b i)
  have hi (t : Finset I) (ht : t ⊆ s) (hn : t.card ≤ finrank ℝ E + 1) :
      (⋂ i ∈ t, U i).Nonempty := by
    obtain ⟨u,hu⟩ := h t ht hn
    exact ⟨u,mem_iInter₂.mpr fun i hi => ⟨mem_univ _,hu i hi⟩⟩
  obtain ⟨u,hu⟩ := Convex.helly_theorem' hc' hi
  exact hs u (fun i hi => (mem_iInter₂.mp hu i hi).2)

/-- The original loss interpolates the marked sites. This identity matters
for imposing additional regularity on a realization. -/
theorem extract_design_at_sites (hp : ∀ i y, 0 ≤ P i y) (hL : ConvexLoss L)
    (h : Calibrated P Γ L ψ) :
    ∃ D : Design P Γ E, (∀ j, (D.panels j).Under L) ∧
      ∀ i y, L y (D.marks.site i) = D.marks.height i y := by
  choose v ε hε he using fun i => (h i).2
  let M : Marks Y I E := ⟨v, fun i y => L y (v i)⟩
  let b (i : I) := risk L (P i) (v i) + ε i
  obtain ⟨F,hF,_⟩ := extract_floors hp hL (fun i => (h i).1) v
  let cuts : Set (Finset I) := {t | t.card ≤ finrank ℝ E + 1 ∧
    ∀ u, ¬∀ i ∈ t, risk L (P i) u < b i}
  have covers (s : Finset I) (hs : ¬∃ a, ∀ i ∈ s, a ∈ Γ i) : ∃ t ∈ cuts, t ⊆ s := by
    have hx (u : E) : ¬∀ i ∈ s, risk L (P i) u < b i := by
      intro hu
      exact hs ⟨ψ u,fun i hi => by_contra fun hn => (hu i hi).not_ge (he i u hn)⟩
    obtain ⟨t,ht,hc⟩ := small_core (fun i => risk_convex hL (hp i)) b s hx
    exact ⟨t,hc,ht⟩
  have existsCert (t : cuts) :
      ∃ D : Barrier (fun i : t.val => P i) (fun i => b i) E, D.plane.Under L := by
    apply (barrier_iff (fun i : t.val => hp i) hL).mp
    exact fun u hu => t.property.2 u (fun i hi => hu ⟨i,hi⟩)
  choose cert hcert using existsCert
  let D : Design P Γ E := ⟨M,b,fun i => lt_add_of_pos_right _ (hε i),F,cuts,
    fun _ ht => ht.1,covers,cert,fun t i y => hcert t y (v i)⟩
  refine ⟨D,?_,fun _ _ => rfl⟩
  rintro (i|t)
  · exact hF i
  exact hcert t

theorem extract_design (hp : ∀ i y, 0 ≤ P i y) (hL : ConvexLoss L)
    (h : Calibrated P Γ L ψ) :
    ∃ D : Design P Γ E, ∀ j, (D.panels j).Under L := by
  obtain ⟨D,hD,_⟩ := extract_design_at_sites hp hL h
  exact ⟨D,hD⟩

variable [Nonempty I]

/-- The geometric characterization. There are no loss functions or links
in the right side: just affine data and pointwise boundedness. -/
theorem calibration_iff_design (hf : FiniteWitness Γ) (hp : ∀ i y, 0 ≤ P i y) :
    CalibratesVia P Γ E ↔ ∃ D : Design P Γ E, Panel.Bounded D.panels := by
  constructor
  · rintro ⟨L,ψ,hL,h⟩
    obtain ⟨D,hD⟩ := extract_design hp hL h
    exact ⟨D,Panel.bounded_of_under hD⟩
  · rintro ⟨D,hD⟩
    obtain ⟨ψ,hψ⟩ := D.realize hf hp hD
    exact ⟨_,ψ,Panel.roof_convex hD,hψ⟩

variable [Fintype I]

/-- Finite experiments: every quantifier in a design ranges over finite
arrays or real coordinates. No boundedness condition is necessary. -/
theorem finite_calibration_iff (hp : ∀ i y, 0 ≤ P i y) :
    CalibratesVia P Γ E ↔ Nonempty (Design P Γ E) := by
  rw [calibration_iff_design (finiteWitness_laws _) hp]
  exact ⟨fun ⟨D,_⟩ => ⟨D⟩,fun ⟨D⟩ => ⟨D,Panel.bounded_finite _⟩⟩

/-- The enumerated panel family witnesses the piece bound: at most one per
law and one per nonempty subset of size at most `d+1`. -/
theorem finite_polyhedral (hp : ∀ i y, 0 ≤ P i y) (h : CalibratesVia P Γ E) :
    ∃ (D : Design P Γ E) (ψ : E → A), ConvexLoss (Panel.roof D.panels) ∧
      Calibrated P Γ (Panel.roof D.panels) ψ ∧
      Nonempty ((I ⊕ D.cuts) ↪ (I ⊕ {t : Finset I // t.Nonempty ∧ t.card ≤ finrank ℝ E + 1})) := by
  obtain ⟨D⟩ := (finite_calibration_iff hp).mp h
  have hb := Panel.bounded_finite D.panels
  obtain ⟨ψ,hψ⟩ := D.realize (finiteWitness_laws _) hp hb
  have hne (t : D.cuts) : t.val.Nonempty := by
    obtain ⟨i,_⟩ := (D.cert t).m.pos
    exact ⟨i.val,i.property⟩
  have e : D.cuts ↪ {t : Finset I // t.Nonempty ∧ t.card ≤ finrank ℝ E + 1} :=
    ⟨fun t => ⟨t.val,hne t,D.size _ t.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun s : {t : Finset I // t.Nonempty ∧ t.card ≤ finrank ℝ E + 1} => s.val) h)⟩
  exact ⟨D,ψ,Panel.roof_convex hb,hψ,⟨Function.Embedding.sumMap (.refl _) e⟩⟩

end ConvexReports
