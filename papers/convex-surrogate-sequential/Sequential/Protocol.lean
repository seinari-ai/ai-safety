import ConvexReports.Marking
import ConvexReports.Feedback

/-!
# Released feedback and adaptive convex reports. A slot allows any of a set of
queries. The next query, domain and convex sections can depend on every earlier
report. One accuracy budget tests the entire reached path.
-/

noncomputable section
open ConvexReports ConvexReports.Domain Set
open scoped Classical
namespace Sequential

structure Slot (Q : Type) where
  width : ℕ
  menu : Set Q

variable {Q I Y A : Type} [Fintype Y]

def total (ss : List (Slot Q)) := (ss.map Slot.width).sum

@[simp] theorem total_cons (s : Slot Q) (ss : List (Slot Q)) :
    total (s :: ss) = s.width + total ss := rfl

@[simp] theorem total_nil : total ([] : List (Slot Q)) = 0 := rfl

/-- The observation law for each possible query is part of the experiment. -/
structure Test (P : Q → I → Vector Y) (s : Slot Q) where
  query : Q
  available : query ∈ s.menu
  domain : Set (Coord s.width)
  loss : Loss Y (Coord s.width)
  convex : Sections domain loss
  bounded : ∀ i, FiniteRisk (within domain loss) (P query i)

variable {P : Q → I → Vector Y} {s : Slot Q} {ss : List (Slot Q)}

inductive Plan (P : Q → I → Vector Y) (A : Type) : List (Slot Q) → Type
  | done (a : A) : Plan P A []
  | ask {s : Slot Q} {ss : List (Slot Q)} (t : Test P s) (k : t.domain → Plan P A ss) :
      Plan P A (s :: ss)

def Test.near (t : Test P s) (i : I) (δ : ℝ) (u : t.domain) :=
  ∀ v : t.domain, risk t.loss (P t.query i) u ≤ risk t.loss (P t.query i) v + δ

theorem Test.exists_near (t : Test P s) (i : I) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u, t.near i δ u := by
  have : Nonempty t.domain := t.convex.inhabited.to_subtype
  let f := risk (within t.domain t.loss) (P t.query i)
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := exists_lt_of_csInf_lt (range_nonempty f)
    (lt_add_of_pos_right _ hδ)
  exact ⟨u,fun v => hu.le.trans (add_le_add_left (csInf_le (t.bounded i) (mem_range_self v)) _)⟩

namespace Plan

def reaches : {ss : List (Slot Q)} → Plan P A ss → I → ℝ → A → Prop
  | _, .done a, _, _, b => a = b
  | _, .ask t k, i, δ, b => ∃ u, t.near i δ u ∧ (k u).reaches i δ b

/-- Attainment at every node in the tree, including off-path histories. -/
def attained : {ss : List (Slot Q)} → Plan P A ss → I → Prop
  | _, .done _, _ => True
  | _, .ask t k, i => (∃ u, t.near i 0 u) ∧ ∀ u, (k u).attained i

/-- Attainment along some zero-tolerance path at environment `i`. -/
def attainedOnPath : {ss : List (Slot Q)} → Plan P A ss → I → Prop
  | _, .done _, _ => True
  | _, .ask t k, i => ∃ u, t.near i 0 u ∧ (k u).attainedOnPath i

theorem attained.onPath {p : Plan P A ss} {i : I} (h : p.attained i) :
    p.attainedOnPath i := by
  induction p with
  | done => trivial
  | ask t k ih =>
    obtain ⟨⟨u,hu⟩,hk⟩ := h
    exact ⟨u,hu,ih u (hk u)⟩

theorem reaches_mono (p : Plan P A ss) {i : I} {a : A} {δ ε : ℝ} (h : δ ≤ ε)
    (hr : p.reaches i δ a) : p.reaches i ε a := by
  induction p with
  | done => exact hr
  | ask t k ih =>
    obtain ⟨u,hu,he⟩ := hr
    exact ⟨u,fun v => (hu v).trans (by gcongr),ih u he⟩

theorem live (p : Plan P A ss) (i : I) {δ : ℝ} (hδ : 0 < δ) : ∃ a, p.reaches i δ a := by
  induction p with
  | done a => exact ⟨a,rfl⟩
  | ask t k ih =>
    obtain ⟨u,hu⟩ := t.exists_near i hδ
    obtain ⟨a,ha⟩ := ih u
    exact ⟨a,u,hu,ha⟩

def calibrates (p : Plan P A ss) (Γ : I → Set A) :=
  ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ a, p.reaches i δ a → a ∈ Γ i

def elicits (p : Plan P A ss) (Γ : I → Set A) :=
  ∀ i, p.attainedOnPath i ∧ ∀ a, p.reaches i 0 a → a ∈ Γ i

end Plan

/-- A purely geometric decision recursion. One mark per law at each internal
node; rules for surviving hypotheses use vertical fibers of convex hulls. -/
def Faces (P : Q → I → Vector Y) (δ : I → ℝ) : List (Slot Q) → (I → Set A) → Prop
  | [], Γ => ∃ a, ∀ i, a ∈ Γ i
  | s :: ss, Γ => ∃ q ∈ s.menu, ∃ m : Marks Y I (Coord s.width), m.regular ∧
      (∀ i, ∃ b : ℝ, ∀ x ∈ m.base, b ≤ m.bill (P q) i x) ∧
      ∀ x ∈ m.base, Faces P δ ss fun i =>
        {a | m.bill (P q) i x ≤ m.cost (P q) i + δ i → a ∈ Γ i}

variable {Γ : I → Set A} {δ : I → ℝ}

/-- Replacing every conditional loss by its marked hull spends at most half
the path tolerance, regardless of depth. -/
theorem faces_of_plan (hp : ∀ q i y, 0 ≤ P q i y) (hd : ∀ i, 0 < δ i) (p : Plan P A ss)
    (h : ∀ i a, p.reaches i (δ i) a → a ∈ Γ i) :
    Faces P (fun i => δ i / 2) ss Γ := by
  induction p generalizing Γ with
  | done a => exact ⟨a,fun i => h i a rfl⟩
  | @ask s ss t k ih =>
    choose v hv using fun i => t.exists_near i (half_pos (hd i))
    let m := record t.loss v
    obtain ⟨hr,hs,hb⟩ := recorded (hp t.query) t.convex v
    refine ⟨t.query,t.available,m,hr,fun i => ?_,fun x hx => ih ⟨x,hs hx⟩ ?_⟩
    · obtain ⟨b,hb'⟩ := t.bounded i
      exact ⟨b,fun x hx => (hb' (mem_range_self (⟨x,hs hx⟩ : t.domain))).trans (hb i x hx)⟩
    · intro i a ha hi
      refine h i a ⟨⟨x,hs hx⟩,fun w => ?_,ha⟩
      have hl : m.cost (P t.query) i ≤ risk t.loss (P t.query i) w + δ i / 2 := hv i w
      exact (hb i x hx).trans (hi.trans (by linarith))

variable [Nonempty I]

theorem plan_of_faces (hp : ∀ q i y, 0 ≤ P q i y) (h : Faces P δ ss Γ) :
    ∃ p : Plan P A ss, ∀ i a, p.reaches i (δ i) a → a ∈ Γ i := by
  induction ss generalizing Γ with
  | nil =>
    obtain ⟨a,ha⟩ := h
    exact ⟨.done a,fun i b (he : a = b) => he ▸ ha i⟩
  | cons s ss ih =>
    obtain ⟨q,hq,m,hr,hb,he⟩ := h
    have hf (i : I) : FiniteRisk (within m.base m.top) (P q i) := by
      obtain ⟨b,hb'⟩ := hb i
      refine ⟨b,?_⟩
      rintro _ ⟨u,rfl⟩
      exact hb' u u.property
    let t : Test P s := ⟨q,hq,m.base,m.top,m.sections hr,hf⟩
    choose k hk using fun x : m.base => ih (he x x.property)
    refine ⟨.ask t k,fun i a ha => ?_⟩
    obtain ⟨u,hu,ha'⟩ := ha
    exact hk u i a ha' ((hu ⟨m.site i,m.site_mem i⟩).trans
      (add_le_add_left (m.anchored_hull (hp q) hr i) _))

theorem calibration_iff_faces (hp : ∀ q i y, 0 ≤ P q i y) :
    (∃ p : Plan P A ss, p.calibrates Γ) ↔ ∃ δ, (∀ i, 0 < δ i) ∧ Faces P δ ss Γ := by
  constructor
  · rintro ⟨p,hp'⟩
    choose d hd h using hp'
    exact ⟨_,fun i => half_pos (hd i),faces_of_plan hp hd p h⟩
  · rintro ⟨d,hd,h⟩
    obtain ⟨p,hp'⟩ := plan_of_faces hp h
    exact ⟨p,fun i => ⟨d i,hd i,hp' i⟩⟩

end Sequential
