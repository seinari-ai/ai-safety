import ConvexReports.Restricted
import ConvexReports.Envelope

/-!
# A mark per law suffices on variable convex report domains

The maximal admissible loss on the minimal admissible domain is read from
vertical fibers of lifted convex hulls. There is no closure in the report
coordinate. This matters on a partially open set and at points of upward
jump. Different outcomes can use different mixtures of the marked sites.
-/

noncomputable section
open Set Module
open scoped Classical
namespace ConvexReports.Marks

variable {Y E I A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Marks Y I E)

def base : Set E := convexHull ℝ (range M.site)

def fiber (y : Y) (x : E) : Set ℝ :=
  {t | (x,t) ∈ convexHull ℝ (range fun i => (M.site i,M.height i y))}

def regular := ∀ y, ∀ x ∈ M.base, BddBelow (M.fiber y x)

def top (y : Y) (x : E) := sInf (M.fiber y x)

theorem site_mem (i : I) : M.site i ∈ M.base := subset_convexHull ℝ _ (mem_range_self i)

theorem mark_mem (i : I) (y : Y) : M.height i y ∈ M.fiber y (M.site i) :=
  subset_convexHull ℝ _ (mem_range_self i)

theorem convex : Convex ℝ M.base := convex_convexHull _ _

theorem nonempty (y : Y) {x : E} (hx : x ∈ M.base) : (M.fiber y x).Nonempty := by
  let f := LinearMap.fst ℝ E ℝ
  let z (i : I) := (M.site i,M.height i y)
  have h : x ∈ f '' (convexHull ℝ (range z)) := by
    rw [LinearMap.image_convexHull,← range_comp]
    exact hx
  obtain ⟨⟨u,t⟩,hu,he⟩ := h
  change u = x at he
  exact ⟨t,he ▸ hu⟩

theorem under {S : Set E} {L : Loss Y E} (hL : Domain.Sections S L)
    (hs : ∀ i, M.site i ∈ S) (hh : ∀ i y, L y (M.site i) ≤ M.height i y) :
    M.base ⊆ S ∧ M.regular ∧ ∀ y, ∀ x ∈ M.base, L y x ≤ M.top y x := by
  have hl (y : Y) (x : E) : L y x ∈ lowerBounds (M.fiber y x) := by
    intro t ht
    have hc := (hL.section_convex y).convex_epigraph
    exact (convexHull_min (s := range fun i => (M.site i,M.height i y)) (by
      rintro _ ⟨i,rfl⟩; exact ⟨hs i,hh i y⟩) hc ht).2
  exact ⟨convexHull_min (range_subset_iff.mpr hs) hL.convex,fun y x _ => ⟨_,hl y x⟩,
    fun y x hx => le_csInf (M.nonempty y hx) (hl y x)⟩

theorem sections [Nonempty I] (hr : M.regular) : Domain.Sections M.base M.top := by
  refine ⟨⟨_,M.site_mem (Classical.arbitrary I)⟩,M.convex,fun y => ⟨M.convex,?_⟩⟩
  intro x hx z hz a b ha hb hab
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨u,hu,he⟩ := exists_lt_of_csInf_lt (M.nonempty y hx)
    (show M.top y x < M.top y x + ε from lt_add_of_pos_right _ hε)
  obtain ⟨v,hv,hf⟩ := exists_lt_of_csInf_lt (M.nonempty y hz)
    (show M.top y z < M.top y z + ε from lt_add_of_pos_right _ hε)
  have hmem : a*u + b*v ∈ M.fiber y (a • x + b • z) :=
    convex_convexHull ℝ _ (x := (x,u)) (y := (z,v)) hu hv ha hb hab
  refine (csInf_le (hr y _ (M.convex hx hz ha hb hab)) hmem).trans_lt ?_
  simp only [smul_eq_mul]
  by_cases h : a = 0
  · have : b = 1 := by linarith
    simpa [h,this] using hf
  linarith [mul_lt_mul_of_pos_left he (ha.lt_of_ne (Ne.symm h)),
    mul_le_mul_of_nonneg_left hf.le hb,congrArg (fun t => t*ε) hab]

variable [Fintype Y] {P : I → Vector Y} {Γ : I → Set A}

def bill (P : I → Vector Y) (i : I) (x : E) := ∑ y, P i y * M.top y x

theorem anchored_hull (hp : ∀ i y, 0 ≤ P i y) (hr : M.regular) (i : I) :
    M.bill P i (M.site i) ≤ M.cost P i := Finset.sum_le_sum fun y _ =>
  mul_le_mul_of_nonneg_left (csInf_le (hr y _ (M.site_mem i)) (M.mark_mem i y)) (hp i y)

/-- The incidence condition on lower faces, including limiting vertical
heights over a fixed site. -/
def covers (P : I → Vector Y) (Γ : I → Set A) (t : Vector I) :=
  ∀ x ∈ M.base, ∃ a, ∀ i, M.bill P i x ≤ t i → a ∈ Γ i

/-- The height of each mark is minimal under its own law. -/
def exactData (P : I → Vector Y) (Γ : I → Set A) :=
  M.regular ∧ (∀ i, ∀ x ∈ M.base, M.cost P i ≤ M.bill P i x) ∧ M.covers P Γ (M.cost P)

/-- Two horizontal levels per law: a global floor and a decoding threshold. -/
def gapData (P : I → Vector Y) (Γ : I → Set A) :=
  M.regular ∧ ∃ a t : Vector I, (∀ i, ∀ x ∈ M.base, a i ≤ M.bill P i x) ∧
    (∀ i, M.cost P i < t i) ∧ M.covers P Γ t

end ConvexReports.Marks
