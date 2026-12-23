import Sequential.Protocol

/-!
# The finite case is an ordinary decision tree

Assume finitely many environments and feedback of fixed positive mass for
any one query. At a positive-width slot the complete feedback law can be
identified with a single scalar and a strict gap. At width zero all laws
continue together. Thus the pathwise criterion has an exact finite recursion.
-/

noncomputable section
open ConvexReports ConvexReports.Domain Set
open scoped Classical
namespace Sequential

variable {Q I Y A : Type} [Fintype Y] {P : Q → I → Vector Y}
    {s : Slot Q} {ss : List (Slot Q)} {Γ : I → Set A}

def FixedMass (P : Q → I → Vector Y) := ∀ q, ∃ m : ℝ, 0 < m ∧ ∀ i, ∑ y, P q i y = m

def same (P : Q → I → Vector Y) (s : Slot Q) (q : Q) (i j : I) :=
  s.width = 0 ∨ P q i = P q j

def branch (P : Q → I → Vector Y) (s : Slot Q) (q : Q) (i : I) (Γ : I → Set A) : I → Set A :=
  fun j => {a | same P s q i j → a ∈ Γ j}

def Tree (P : Q → I → Vector Y) : List (Slot Q) → (I → Set A) → Prop
  | [], Γ => ∃ a, ∀ i, a ∈ Γ i
  | s::ss, Γ => ∃ q ∈ s.menu, ∀ i, Tree P ss (branch P s q i Γ)

variable [Finite I] [Nonempty I]

/-- Finite sets of local correct-decision gaps have a common positive bound. -/
theorem together {B : Type} [Finite B] (d : B → ℝ) (h : ∀ i, 0 < d i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ d i := by
  obtain ⟨δ,hd,ha⟩ := (finite_range d).isCompact.exists_forall_le' continuous_id.continuousOn
    (a := (0 : ℝ)) (by rintro _ ⟨i,rfl⟩; exact h i)
  exact ⟨δ,hd,fun i => ha _ (mem_range_self i)⟩

omit [Nonempty I] in
theorem Plan.calibrates.common {p : Plan P A ss} (h : p.calibrates Γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i a, p.reaches i δ a → a ∈ Γ i := by
  choose d hd he using h
  obtain ⟨δ,hδ,hh⟩ := together d hd
  exact ⟨δ,hδ,fun i a ha => he i a (p.reaches_mono (hh i) ha)⟩

omit [Finite I] [Nonempty I] in
theorem tree_of_path (p : Plan P A ss) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ i a, p.reaches i δ a → a ∈ Γ i) : Tree P ss Γ := by
  induction p generalizing Γ with
  | done a => exact ⟨a,fun i => h i a rfl⟩
  | @ask s ss t k ih =>
    refine ⟨t.query,t.available,fun i => ?_⟩
    obtain ⟨u,hu⟩ := t.exists_near i hd
    refine ih u (fun j a ha he => h j a ⟨u,?_,ha⟩)
    rcases he with hz|he
    · intro v
      have huv : u = v := Subtype.ext (funext fun n => by have := n.isLt; omega)
      rw [huv]; exact le_add_of_nonneg_right hd.le
    · unfold Test.near at *
      rwa [← he]

/-- The report identifies the correct branch, including zero-width slots. -/
theorem reader (hm : FixedMass P) {q : Q} (hq : q ∈ s.menu) :
    ∃ t : Test P s, ∃ f : t.domain → I, (∀ i, ∃ u, t.near i 0 u) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ i u, t.near i δ u → same P s q (f u) i := by
  by_cases hz : s.width = 0
  · let t : Test P s := ⟨q,hq,univ,fun _ _ => 0,⟨univ_nonempty,convex_univ,
        fun _ => convexOn_const _ convex_univ⟩,fun i => ⟨0,by rintro _ ⟨u,rfl⟩; simp [risk,within]⟩⟩
    refine ⟨t,fun _ => Classical.arbitrary I,fun i => ⟨⟨0,mem_univ _⟩,?_⟩,
      1,one_pos,fun _ _ _ => .inl hz⟩
    intro v; simp [t,risk]
  obtain ⟨m,h₁,h₂⟩ := hm q
  let T := fun i => {j | P q j = P q i}
  obtain ⟨L,ψ,hc,he,hg⟩ := finite_scalar (P := P q) (Γ := T) h₁ h₂
    (fun i => ⟨i,fun _ h => h⟩)
  let n : Fin s.width := ⟨0,Nat.pos_of_ne_zero hz⟩
  let H : Loss Y (Coord s.width) := fun y u => L y (u n)
  have hh : Sections univ H := by
    refine ⟨univ_nonempty,convex_univ,fun y => ⟨convex_univ,fun x _ v _ a b ha hb hab => ?_⟩⟩
    exact (hc y).2 (mem_univ (x n)) (mem_univ (v n)) ha hb hab
  have hb (i) : FiniteRisk (within univ H) (P q i) := by
    obtain ⟨c,ht⟩ := (hg i).1
    refine ⟨c,?_⟩
    rintro _ ⟨v,rfl⟩
    exact ht (mem_range_self (v.val n))
  let t : Test P s := ⟨q,hq,univ,H,hh,hb⟩
  let put (r : ℝ) : t.domain := ⟨fun _ => r,mem_univ _⟩
  refine ⟨t,fun u => ψ (u.val n),fun i => ?_,?_⟩
  · obtain ⟨v,hv⟩ := (he i).1
    exact ⟨put v,fun u => (hv (u.val n)).trans (le_add_of_nonneg_right le_rfl)⟩
  choose v d hd hh' using fun i => (hg i).2
  obtain ⟨δ,hδ,hm'⟩ := together d hd
  refine ⟨δ/2,half_pos hδ,fun i u hu => .inr ?_⟩
  by_contra hn
  have h : risk L (P q i) (u.val n) ≤ risk L (P q i) (v i) + δ/2 := hu (put (v i))
  linarith [hh' i (u.val n) hn,hm' i]

/-- The same tree realizes pointwise calibration and everywhere-attained
elicitation. Select continuations by the decoded class, a finite set. -/
theorem Tree.protocol (hm : FixedMass P) (h : Tree P ss Γ) :
    ∃ p : Plan P A ss, (∀ i, p.attained i) ∧ p.calibrates Γ := by
  induction ss generalizing Γ with
  | nil =>
    obtain ⟨a,ha⟩ := h
    exact ⟨.done a,fun _ => trivial,fun i => ⟨1,one_pos,fun b (hb : a = b) => hb ▸ ha i⟩⟩
  | cons s ss ih =>
    obtain ⟨q,hq,hk⟩ := h
    obtain ⟨t,f,ht,δ,hd,hf⟩ := reader hm hq
    choose k ha hc using fun j => ih (hk j)
    choose d hp he using fun j => (hc j).common
    obtain ⟨ε,hε,hle⟩ := together d hp
    let p := Plan.ask t (fun u => k (f u))
    refine ⟨p,fun i => ⟨ht i,fun u => ha (f u) i⟩,fun i => ⟨min δ ε,lt_min hd hε,?_⟩⟩
    rintro a ⟨u,hu,hk'⟩
    refine he (f u) i a ((k (f u)).reaches_mono ((min_le_right ..).trans (hle _)) hk')
      (hf i u fun v => (hu v).trans ?_)
    exact add_le_add_right (min_le_left ..) _

theorem finite_iff (hm : FixedMass P) :
    (∃ p : Plan P A ss, p.calibrates Γ) ↔ Tree P ss Γ := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨_,hd,he⟩ := h.common
    exact tree_of_path p hd he
  · intro h; obtain ⟨p,_,hc⟩ := h.protocol hm; exact ⟨p,hc⟩

omit [Fintype Y] [Finite I] [Nonempty I] in
theorem Tree.mono (h : Tree P ss Γ) {Λ : I → Set A} (hl : ∀ i, Γ i ⊆ Λ i) : Tree P ss Λ := by
  induction ss generalizing Γ Λ with
  | nil => obtain ⟨a,ha⟩ := h; exact ⟨a,fun i => hl i (ha i)⟩
  | cons s ss ih =>
    obtain ⟨q,hq,he⟩ := h
    exact ⟨q,hq,fun i => ih (he i) fun j _ hv hh => hl j (hv hh)⟩

end Sequential
