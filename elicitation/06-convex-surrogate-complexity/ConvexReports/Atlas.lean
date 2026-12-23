import ConvexReports.Calibration

/-!
# Arbitrary target correspondences: one test for both notions

A forbidden family can now be infinite with no forbidden finite subfamily.
On every bounded ball its common region must be empty. An empty region has a
witness of at most d+1 panel inequalities by compact Helly. The witnesses can
vary with the ball. For exact elicitation we force the floor at every site;
for calibration we instead put each site strictly below its threshold.
-/

noncomputable section
open Set Module
open scoped Classical
namespace ConvexReports

variable {Y I A E : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A portfolio of affine supports with one marked point and one floor per law. -/
structure Portfolio (P : I → Vector Y) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  marks : Marks Y I E
  floors : Floors P marks
  book : Set (Panel Y E)
  includes : ∀ i, floors.atLaw i ∈ book
  valid : ∀ D ∈ book, marks.admits D
  bounded : Panel.Bounded (fun D : book => D.val)

variable {P : I → Vector Y} {Γ : I → Set A} {L : Loss Y E}

namespace Portfolio
variable (B : Portfolio P E)

/-- Infeasibility on each integer ball is witnessed by at most `d+1` affine
inequalities. The book can be infinite; each witness is finite. -/
def Separates (Γ : I → Set A) (b : Vector I) : Prop :=
  ∀ s : Set I, (¬∃ a, ∀ i ∈ s, a ∈ Γ i) → ∀ n : ℕ,
    ∃ t : Finset (s × B.book), t.card ≤ finrank ℝ E + 1 ∧
      ∀ u ∈ Metric.closedBall (0 : E) (n : ℝ),
        ∃ z ∈ t, b z.1.val < z.2.val.value (P z.1.val) + z.2.val.price (P z.1.val) u

def Touches : Prop := ∀ i, B.marks.cost P i ≤ (B.floors.atLaw i).value (P i)

def loss := Panel.roof (fun D : B.book => D.val)

theorem under (D : B.book) : D.val.Under B.loss := Panel.under_roof B.bounded D

theorem floor (hp : ∀ i y, 0 ≤ P i y) (i : I) (u : E) :
    (B.floors.atLaw i).value (P i) ≤ risk B.loss (P i) u :=
  (B.floors.atLaw i).lower (B.under ⟨_,B.includes i⟩) (hp i) (B.floors.balance i) u

theorem decode (hp : ∀ i y, 0 ≤ P i y) {b : Vector I} (hs : B.Separates Γ b) (u : E) :
    ∃ a, ∀ i, risk B.loss (P i) u ≤ b i → a ∈ Γ i := by
  let s := {i | risk B.loss (P i) u ≤ b i}
  change ∃ a, ∀ i ∈ s, a ∈ Γ i
  by_contra hn
  obtain ⟨n,hnorm⟩ := exists_nat_ge ‖u‖
  obtain ⟨t,_,ht⟩ := hs s hn n
  obtain ⟨⟨i,D⟩,_,hD⟩ := ht u (by simpa [Metric.mem_closedBall])
  have hu : risk D.val.eval (P i) u ≤ risk B.loss (P i) u :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (B.under D y u) (hp i y)
  rw [Panel.risk_eval] at hu
  exact hD.not_ge (hu.trans i.property)

variable [Nonempty I]

theorem nonempty : Nonempty B.book :=
  ⟨⟨_, B.includes (Classical.arbitrary I)⟩⟩

theorem convex : ConvexLoss B.loss := by
  have := B.nonempty
  exact Panel.roof_convex B.bounded

theorem anchor (hp : ∀ i y, 0 ≤ P i y) (i : I) :
    risk B.loss (P i) (B.marks.site i) ≤ B.marks.cost P i := by
  have := B.nonempty
  exact B.marks.anchored (D := fun D : B.book => D.val) hp (fun D => B.valid D D.property) i

theorem elicits (hp : ∀ i y, 0 ≤ P i y) (ht : B.Touches) (hs : B.Separates Γ (B.marks.cost P)) :
    ElicitsVia P Γ E := by
  choose ψ hψ using B.decode hp hs
  refine ⟨B.loss,ψ,B.convex,fun i => ⟨⟨B.marks.site i,fun v => ?_⟩,fun u hu => ?_⟩⟩
  · exact (B.anchor hp i).trans ((ht i).trans (B.floor hp i v))
  · exact hψ u i ((hu _).trans (B.anchor hp i))

theorem calibrates (hp : ∀ i y, 0 ≤ P i y) {b : Vector I}
    (hb : ∀ i, B.marks.cost P i < b i) (hs : B.Separates Γ b) : CalibratesVia P Γ E := by
  choose ψ hψ using B.decode hp hs
  refine ⟨B.loss,ψ,B.convex,fun i => ⟨?_,B.marks.site i, b i - B.marks.cost P i,
    sub_pos.mpr (hb i), fun u hbad => ?_⟩⟩
  · refine ⟨(B.floors.atLaw i).value (P i), ?_⟩
    rintro _ ⟨u,rfl⟩
    exact B.floor hp i u
  · have h := lt_of_not_ge fun hle => hbad (hψ u i hle)
    linarith [B.anchor hp i]

end Portfolio

variable [FiniteDimensional ℝ E]

/-- Every finite convex loss has a portfolio touching at any prescribed reports. -/
theorem portfolio_of_loss (hp : ∀ i y, 0 ≤ P i y) (hL : ConvexLoss L)
    (hfin : ∀ i, FiniteRisk L (P i)) (v : I → E) :
    ∃ B : Portfolio P E, (∀ i, B.marks.cost P i = risk L (P i) (v i)) ∧
      (∀ i, Best L (P i) (v i) → B.marks.cost P i ≤ (B.floors.atLaw i).value (P i)) ∧
      ∀ u, ∃ D : B.book, ∀ y, D.val.eval y u = L y u := by
  obtain ⟨F,hF,he⟩ := extract_floors hp hL hfin v
  let B : Portfolio P E := ⟨⟨v, fun i y => L y (v i)⟩, F, {D | D.Under L}, hF,
    fun _ hD i y => hD y (v i), Panel.bounded_of_under (L := L) (fun D => D.property)⟩
  refine ⟨B,fun _ => rfl,he,fun u => ?_⟩
  choose g c hh hc using fun y => outcome_support (hL y) u
  exact ⟨⟨⟨g,c⟩,hh⟩,hc⟩

/-- Helly on the closed halfspaces of the affine panels intersected with a
ball. No compactness of the action space or of the optimizer sets is assumed. -/
theorem compact_halfspaces {K : Type*} {F : K → E → ℝ} (hc : ∀ k, ConvexOn ℝ univ (F k))
    (b : K → ℝ) (n : ℕ) (h : ∀ u, ∃ k, b k < F k u) :
    ∃ t : Finset K, t.card ≤ finrank ℝ E + 1 ∧
      ∀ u ∈ Metric.closedBall (0 : E) (n : ℝ), ∃ k ∈ t, b k < F k u := by
  have := FiniteDimensional.proper_real E
  let S := Metric.closedBall (0 : E) (n : ℝ)
  let H (k : K) := S ∩ {u | u ∈ (univ : Set E) ∧ F k u ≤ b k}
  have hv (k : K) : Convex ℝ (H k) := (convex_closedBall _ _).inter ((hc k).convex_le _)
  have hk (k : K) : IsCompact (H k) := by
    have hf := continuousOn_univ.mp ((hc k).continuousOn isOpen_univ)
    exact (isCompact_closedBall _ _).inter_right (isClosed_univ.inter (isClosed_le hf continuous_const))
  by_contra! hn
  have hi (t : Finset K) (ht : t.card ≤ finrank ℝ E + 1) : (⋂ k ∈ t, H k).Nonempty := by
    obtain ⟨u,hu,hle⟩ := hn t ht
    exact ⟨u,mem_iInter₂.mpr fun k hkt => ⟨hu,mem_univ _,hle k hkt⟩⟩
  obtain ⟨u,hu⟩ := Convex.helly_theorem_compact' hv hk hi
  obtain ⟨k,hk⟩ := h u
  exact hk.not_ge (mem_iInter.mp hu k).2.2

theorem Portfolio.separates_of_contacts (B : Portfolio P E) {b : Vector I}
    (hB : ∀ u, ∃ D : B.book, ∀ y, D.val.eval y u = L y u)
    (ψ : E → A) (hψ : ∀ u i, risk L (P i) u ≤ b i → ψ u ∈ Γ i) : B.Separates Γ b := by
  intro s hs n
  let f (z : s × B.book) (u : E) := z.2.val.value (P z.1.val) + z.2.val.price (P z.1.val) u
  have hc (z : s × B.book) : ConvexOn ℝ univ (f z) := by
    refine ⟨convex_univ,fun x _ u _ a b _ _ hab => ?_⟩
    simp only [f,map_add,map_smul,smul_eq_mul]
    linarith [congrArg (fun t => t * z.2.val.value (P z.1.val)) hab]
  apply compact_halfspaces hc (fun z => b z.1.val) n
  intro u
  obtain ⟨D,hD⟩ := hB u
  by_contra! h
  refine hs ⟨ψ u,fun i hi => hψ u i ?_⟩
  have he : risk D.val.eval (P i) u = risk L (P i) u := by simp [risk,hD]
  rw [← he, Panel.risk_eval]
  exact h (⟨i,hi⟩,D)

variable [Nonempty I]

/-- Attained convex elicitation, arbitrary experiment and arbitrary target sets. -/
theorem elicitation_iff_portfolio (hp : ∀ i y, 0 ≤ P i y) :
    ElicitsVia P Γ E ↔ ∃ B : Portfolio P E, B.Touches ∧ B.Separates Γ (B.marks.cost P) := by
  refine ⟨?_,fun ⟨B,ht,hs⟩ => B.elicits hp ht hs⟩
  rintro ⟨L,ψ,hL,h⟩
  choose v hv using fun i => (h i).1
  obtain ⟨B,hc,ht,hB⟩ := portfolio_of_loss hp hL (fun i => (hv i).finiteRisk) v
  refine ⟨B,fun i => ht i (hv i), B.separates_of_contacts hB ψ (fun u i hu => ?_)⟩
  rw [hc] at hu
  exact (h i).2 u (fun x => hu.trans (hv i x))

/-- Calibration in the same test, replacing exact contact with a strict gap. -/
theorem calibration_iff_portfolio (hp : ∀ i y, 0 ≤ P i y) :
    CalibratesVia P Γ E ↔ ∃ (B : Portfolio P E) (b : Vector I),
      (∀ i, B.marks.cost P i < b i) ∧ B.Separates Γ b := by
  refine ⟨?_,fun ⟨B,_,hb,hs⟩ => B.calibrates hp hb hs⟩
  rintro ⟨L,ψ,hL,h⟩
  choose v ε hε he using fun i => (h i).2
  obtain ⟨B,hc,_,hB⟩ := portfolio_of_loss hp hL (fun i => (h i).1) v
  refine ⟨B,fun i => B.marks.cost P i + ε i / 2, fun i => lt_add_of_pos_right _ (half_pos (hε i)),
    B.separates_of_contacts hB ψ (fun u i hu => ?_)⟩
  by_contra hn
  rw [hc] at hu
  linarith [he i u hn,hε i]

end ConvexReports
