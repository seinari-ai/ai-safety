import Universal.Series

/-! # Countable exposure on countably generated convex families
A witness strict against the common midpoint report also beats every competing
row on the sum of the two laws. Local domination of their barycentric weights
preserves that gap nearby. There is no continuity assumption on the labels.
-/
noncomputable section
open Set Filter MeasureTheory Elicitation TopologicalSpace
open scoped Classical Topology ENNReal
namespace Universal

variable {Y R ι : Type*} [MeasurableSpace Y] {P : Set (ProbabilityMeasure Y)}

def Midpoints (P : Set (ProbabilityMeasure Y)) := ∀ p q : P, ∃ m : P, ∀ f : Tests P,
  expect p f + expect q f = 2 * expect m f

/-- Every law is a finite mixture of laws in one fixed set of generators. -/
structure Generated (P : Set (ProbabilityMeasure Y)) (ι : Type*) where
  atom : ι → P
  s : P → Finset ι
  w : P → ι → ℝ
  nonneg : ∀ p i, 0 ≤ w p i
  rep : ∀ p f, expect p f = ∑ i ∈ s p, w p i * expect (atom i) f

namespace Generated
variable {Γ : P → R} (G : Generated P ι)

def price (g : Witness Γ) (p q : P) :=
  ∑ i ∈ G.s p, G.w p i * (expect (G.atom i) (g.val (Γ q)) - expect (G.atom i) (g.val (Γ (G.atom i))))

theorem price_eq (g : Witness Γ) (p q : P) : G.price g p q = expect p (g.val (Γ q)) -
    ∑ i ∈ G.s p, G.w p i * expect (G.atom i) (g.val (Γ (G.atom i))) := by
  simp only [price,mul_sub,Finset.sum_sub_distrib,G.rep p]

theorem diff (g : Witness Γ) (p q a : P) : G.price g p q - G.price g p a =
    expect p (g.val (Γ q)) - expect p (g.val (Γ a)) := by rw [price_eq,price_eq]; ring

theorem weak (g : Witness Γ) (p q : P) : G.price g p p ≤ G.price g p q := by
  rw [price_eq,price_eq]
  exact sub_le_sub (weak_expect g.property p q) le_rfl

theorem bend (mid : Midpoints P) (ir : Irreversible (weakDrift Γ)) (e : Pair Γ) :
    ∃ (g : Witness Γ) (m : P),
      G.price g e.val.1 e.val.1 + G.price g e.val.2 e.val.2 < G.price g e.val.1 m + G.price g e.val.2 m ∧
      ∀ r, G.price g e.val.1 m + G.price g e.val.2 m ≤ G.price g e.val.1 r + G.price g e.val.2 r := by
  let p := e.val.1
  let q := e.val.2
  obtain ⟨m,hm⟩ := mid p q
  have strict (a : P) (ne : Γ a ≠ Γ m) : ∃ g : Witness Γ, G.price g a a < G.price g a m := by
    obtain ⟨g,hg,h⟩ := expose ⟨(a,m),ne⟩ (ir _)
    refine ⟨⟨g,hg⟩,?_⟩
    rw [← sub_pos,G.diff]
    exact h
  have hl : ∃ g : Witness Γ, G.price g p p + G.price g q q < G.price g p m + G.price g q m := by
    by_cases ne : Γ p = Γ m
    · obtain ⟨g,hg⟩ := strict q (fun h => e.property (ne.trans h.symm))
      exact ⟨g,add_lt_add_of_le_of_lt (G.weak g p m) hg⟩
    obtain ⟨g,hg⟩ := strict p ne
    exact ⟨g,add_lt_add_of_lt_of_le hg (G.weak g q m)⟩
  obtain ⟨g,hg⟩ := hl
  refine ⟨g,m,hg,fun r => ?_⟩
  change G.price g p m + G.price g q m ≤ G.price g p r + G.price g q r
  simp only [price_eq]
  linarith only [hm (g.val (Γ m)),hm (g.val (Γ r)),weak_expect g.property m r]

section Local
variable [TopologicalSpace P]

def Regular := (∀ p, ∀ᶠ u in 𝓝 p, G.s u = G.s p) ∧ ∀ i, Continuous fun p => G.w p i

theorem cont (reg : G.Regular) (g : Witness Γ) (q : P) : Continuous fun p => G.price g p q := by
  rw [continuous_iff_continuousAt]
  intro p
  let v (i : ι) := expect (G.atom i) (g.val (Γ q)) - expect (G.atom i) (g.val (Γ (G.atom i)))
  have hc : Continuous (fun u => ∑ i ∈ G.s p, G.w u i * v i) :=
    continuous_finsetSum _ fun i _ => (reg.2 i).mul continuous_const
  apply hc.continuousAt.congr
  filter_upwards [reg.1 p] with u hu
  unfold price; rw [hu]

theorem control (reg : G.Regular) (g : Witness Γ) (p : P) {t : ℝ} (ht : t < 1) :
    ∀ᶠ u in 𝓝 p, ∀ r, t * G.price g p r ≤ G.price g u r := by
  have ev : ∀ᶠ u in 𝓝 p, ∀ i ∈ G.s p, t * G.w p i ≤ G.w u i := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    rcases (G.nonneg p i).eq_or_lt with e | hp
    · exact Eventually.of_forall fun u => by rw [← e,mul_zero]; exact G.nonneg _ _
    exact (((reg.2 i).tendsto p).eventually_const_lt (mul_lt_of_lt_one_left hp ht)).mono
      fun _ h => h.le
  filter_upwards [reg.1 p,ev] with u hu hw
  intro r
  rw [price,price,hu,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw i hi) (sub_nonneg.mpr (weak_expect g.property _ _))

def wins (g : Witness Γ) : Set (P × P) :=
  {z | expect z.1 (g.val (Γ z.1)) < expect z.1 (g.val (Γ z.2))}

theorem neighborhood (reg : G.Regular) (mid : Midpoints P) (ir : Irreversible (weakDrift Γ))
    (e : Pair Γ) : ∃ g : Witness Γ, e.val ∈ interior (wins g) := by
  let p := e.val.1
  let q := e.val.2
  obtain ⟨g,m,h,low⟩ := G.bend mid ir e
  let A := G.price g p m + G.price g q m
  let B (z : P × P) := G.price g z.1 p + G.price g z.2 q
  have gap : B e.val < A := h
  have h₁ : ∀ᶠ t : ℝ in 𝓝 (1:ℝ), B e.val < t * A ∧ 0 < t := by
    have hh := (continuous_id.mul (continuous_const (y := A))).tendsto (1:ℝ)
    exact (hh.eventually_const_lt (by simpa using gap)).and (lt_mem_nhds zero_lt_one)
  obtain ⟨t,⟨ht,pos⟩,hl⟩ := (h₁.filter_mono (nhdsWithin_le_nhds (s := Iio (1:ℝ)))).and
    eventually_mem_nhdsWithin |>.exists
  have hb : Continuous B := ((G.cont reg g p).comp continuous_fst).add ((G.cont reg g q).comp continuous_snd)
  refine ⟨g,mem_interior_iff_mem_nhds.mpr ?_⟩
  have cp := (continuous_fst.tendsto e.val).eventually (G.control reg g p hl)
  have cq := (continuous_snd.tendsto e.val).eventually (G.control reg g q hl)
  filter_upwards [(hb.tendsto e.val).eventually_lt_const ht,cp,cq] with z hz h₁ h₂
  have hlt : G.price g z.1 z.1 < G.price g z.1 z.2 := by
    have hlow : t*A ≤ t*(G.price g p z.2 + G.price g q z.2) :=
      mul_le_mul_of_nonneg_left (low z.2) pos.le
    unfold B at hz
    linarith only [hz,G.weak g z.1 p,G.weak g z.2 q,h₁ z.2,h₂ z.2,hlow]
  exact sub_pos.mp ((sub_pos.mpr hlt).trans_eq (G.diff _ _ _ _))

include G in
theorem extract [SecondCountableTopology P] (reg : G.Regular) (mid : Midpoints P)
    (ir : Irreversible (weakDrift Γ)) : ∃ g : ℕ → Witness Γ, Covers g := by
  obtain ⟨T,hT,he⟩ := isOpen_iUnion_countable (fun g : Witness Γ => interior (wins g))
    (fun _ => isOpen_interior)
  let z : Witness Γ := ⟨0,by simp [weakDrift]⟩
  obtain ⟨g,hg⟩ := (hT.insert z).exists_eq_range (insert_nonempty _ _)
  refine ⟨g,fun e => ?_⟩
  have h : e.val ∈ ⋃ i ∈ T, interior (wins i) := by
    rw [he,mem_iUnion]
    exact G.neighborhood reg mid ir e
  obtain ⟨a,ha,h₁⟩ := mem_iUnion₂.mp h
  have hm : a ∈ range g := hg ▸ (show a ∈ insert z T from Or.inr ha)
  obtain ⟨n,rfl⟩ := hm
  exact ⟨n,sub_pos.mpr (show e.val ∈ wins (g n) from interior_subset h₁)⟩
end Local

include G in
theorem cover [Countable ι] (mid : Midpoints P) (ir : Irreversible (weakDrift Γ)) :
    ∃ g : ℕ → Witness Γ, Covers g := by
  let : TopologicalSpace (Finset ι) := ⊥
  let : DiscreteTopology (Finset ι) := discreteTopology_bot _
  let code (p : P) := (G.s p,G.w p)
  let : TopologicalSpace P := induced code inferInstance
  let : SecondCountableTopology P := secondCountableTopology_induced _ _ code
  have hc : Continuous code := continuous_induced_dom
  refine G.extract ⟨fun p => ?_,fun i => (continuous_apply i).comp hc.snd⟩ mid ir
  exact (hc.fst.tendsto p).eventually_mem ((isOpen_discrete {G.s p}).mem_nhds (mem_singleton _))

end Generated
end Universal
