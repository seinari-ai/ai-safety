import Grounding.Site
import Mathlib.Algebra.Group.Basic

/-! Natural translations and their characterization by matching on intervention trials. -/

open CategoryTheory Opposite
namespace Grounding
open WorldModelSite

variable {I O G : Type} {X Y : WorldModelSite I O}

/-- Adequacy relative to the protocol: exactly the same feasible readings and trials. -/
def Adequate (X Y : WorldModelSite I O) : Prop := X.Refines Y ∧ Y.Refines X

theorem Adequate.refl (X : WorldModelSite I O) : Adequate X X := ⟨le_refl X, le_refl X⟩

/-- An actual coarse-graining carries states and trials onto the target. This is
stronger than an arrow of the empirical site and contains computational data. -/
structure Projection (Y Z : WorldModelSite I O) where
  map : Y.State → Z.State
  onto : Function.Surjective map
  reads : ∀ s, Z.obs (map s) = Y.obs s
  sends : ∀ ⦃s a t⦄, Y.step s a t → Z.step (map s) a (map t)
  lifts : ∀ ⦃u a v⦄, Z.step u a v → ∃ s t, Y.step s a t ∧ map s = u ∧ map t = v

/-- The empirical quotient is itself an admissible causal model. -/
def record (X : WorldModelSite I O) : WorldModelSite I O where
  State := X.Point
  obs x := x.val
  step x a y := X.Trial x.val a y.val

theorem record_adequate (X : WorldModelSite I O) : Adequate X (record X) := by
  constructor <;> constructor
  · rintro _ ⟨s, rfl⟩; exact ⟨X.view s, rfl⟩
  · rintro _ a _ ⟨s, t, h, rfl, rfl⟩
    exact ⟨X.view s, X.view t, ⟨s, t, h, rfl, rfl⟩, rfl, rfl⟩
  · rintro _ ⟨s, rfl⟩; exact s.property
  · rintro _ a _ ⟨s, t, h, rfl, rfl⟩; exact h

def collapse (h : Adequate X Y) : Projection Y (record X) where
  map s := ⟨Y.obs s, h.2.sees ⟨s, rfl⟩⟩
  onto x := by
    obtain ⟨s, hs⟩ := h.1.sees x.property
    exact ⟨s, Subtype.ext hs⟩
  reads _ := rfl
  sends s a t e := h.2.trial ⟨s, t, e, rfl, rfl⟩
  lifts u a v e := by
    obtain ⟨s, t, he, hs, ht⟩ := h.1.trial (x := u.val) (y := v.val) (a := a) e
    exact ⟨s, t, he, Subtype.ext hs, Subtype.ext ht⟩

/-- No consistency or factoring condition is imposed on the latent target. Pins are
trusted absolute values. They can be sparse: one per weak component suffices. -/
structure Latent (X : WorldModelSite I O) (G : Type) where
  value : X.State → G
  pin : X.State → Prop
  reaches : ∀ t, ∃ s, pin s ∧ Relation.EqvGen (fun u v => ∃ a, X.step u a v) s t

abbrev Translator (X : WorldModelSite I O) (G : Type) :=
  ∀ Y : WorldModelSite I O, Adequate X Y → Y.State → G

/-- The semantic specification uses true values on the entire reference ontology
and commutation with every actual quotient of every adequate model. -/
structure Translates (P : Latent X G) (T : Translator X G) : Prop where
  faithful : ∀ s, T X (.refl X) s = P.value s
  natural : ∀ (Y Z) (h : Adequate X Y) (k : Adequate X Z) (q : Projection Y Z) (s : Y.State),
    T Y h s = T Z k (q.map s)

def UniquelyTranslatableAcrossModels (P : Latent X G) : Prop := ∃! T, Translates P T

namespace Latent
variable (P : Latent X G)

def Factors : Prop := ∃ f : X.Point → G, ∀ s, f (X.view s) = P.value s

def FibreConstant : Prop := ∀ s t, X.obs s = X.obs t → P.value s = P.value t

theorem factors_iff : P.Factors ↔ P.FibreConstant := by
  constructor
  · rintro ⟨f, h⟩ s t e
    exact (h s).symm.trans ((congrArg f (Subtype.ext e)).trans (h t))
  · intro h
    refine ⟨fun x => P.value (Classical.choose x.property), fun s => ?_⟩
    exact h _ _ (Classical.choose_spec (X.view s).property)

/-- A rival model need not be related to the reference by a state map.
Both have canonical projections to the same empirical quotient. -/
theorem natural_iff_factors : UniquelyTranslatableAcrossModels P ↔ P.Factors := by
  constructor
  · rintro ⟨T, hT, -⟩
    exact ⟨T (record X) (record_adequate X), fun s =>
      (hT.natural X _ (.refl X) (record_adequate X) (collapse (.refl X)) s).symm.trans
        (hT.faithful s)⟩
  · rintro ⟨f, hf⟩
    let T : Translator X G := fun _ h s => f ((collapse h).map s)
    refine ⟨T, ⟨hf, fun Y Z h k q s => congrArg f (Subtype.ext (q.reads s).symm)⟩, ?_⟩
    intro U hu
    funext Y h s
    obtain ⟨t, ht⟩ := h.2.sees (x := Y.obs s) ⟨s, rfl⟩
    have eq : (collapse h).map s = (collapse (.refl X)).map t := Subtype.ext ht.symm
    calc
      U Y h s = U (record X) (record_adequate X) ((collapse h).map s) := hu.natural _ _ _ _ _ _
      _ = U X (.refl X) t := by rw [eq]; exact (hu.natural _ _ _ _ (collapse (.refl X)) t).symm
      _ = P.value t := hu.faithful t
      _ = T Y h s := (hf t).symm.trans (congrArg f eq.symm)

variable [Group G]

/-- The local problem sees pinned values and *relative* changes, including every
latent realization of a displayed trial. It never queries other absolute values. -/
def law : Rule I O G where
  vertex x g := ∀ s, P.pin s → X.obs s = x → g = P.value s
  edge x a y g k := X.Trial x a y ∧ ∀ s t, X.step s a t → X.obs s = x → X.obs t = y →
    g * ((P.value s)⁻¹ * P.value t) = k

abbrev Solution (Y : WorldModelSite I O) := P.law.Section Y

theorem valid_of_factor {f : X.Point → G} (h : ∀ s, f (X.view s) = P.value s) :
    P.law.Valid X f := by
  constructor
  · intro x s _ hs
    exact (congrArg f (show x = X.view s from Subtype.ext hs.symm)).trans (h s)
  · intro x y a e
    refine ⟨e, ?_⟩
    intro s t _ hs ht
    rw [show x = X.view s from Subtype.ext hs.symm, show y = X.view t from Subtype.ext ht.symm,
      h s, h t, mul_inv_cancel_left]

/-- The left calibration error is constant on each latent intervention component. -/
theorem error_constant (f : P.Solution X) {s t : X.State}
    (h : Relation.EqvGen (fun u v => ∃ a, X.step u a v) s t) :
    f.val (X.view s) * (P.value s)⁻¹ = f.val (X.view t) * (P.value t)⁻¹ := by
  induction h with
  | rel s t e =>
    obtain ⟨a, ha⟩ := e
    have ht := (f.property.2 (X.view s) (X.view t) a ⟨s, t, ha, rfl, rfl⟩).2 s t ha rfl rfl
    rw [← ht, ← mul_assoc, mul_inv_cancel_right]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk

theorem recovers (f : P.Solution X) (t : X.State) : f.val (X.view t) = P.value t := by
  obtain ⟨s, hs, hst⟩ := P.reaches t
  have h := P.error_constant f hst
  rw [f.property.1 (X.view s) s hs rfl, mul_inv_cancel] at h
  exact mul_inv_eq_one.mp h.symm

theorem solutions_unique (f g : P.Solution X) : f = g := by
  apply Subtype.ext
  funext x
  obtain ⟨s, hs⟩ := x.property
  rw [show x = X.view s from Subtype.ext hs.symm, P.recovers, P.recovers]

theorem solution_iff : Nonempty (P.Solution X) ↔ UniquelyTranslatableAcrossModels P := by
  rw [P.natural_iff_factors]
  exact ⟨fun ⟨f⟩ => ⟨f.val, P.recovers f⟩, fun ⟨f, h⟩ => ⟨⟨f, P.valid_of_factor h⟩⟩⟩

end Latent

variable [Group G]

/-- Effectivity for this semantic problem: on each observational cover there
is exactly one matching family of local trial solutions. The usual sheaf condition
says nothing about whether any such family exists. -/
def SatisfiesGrothendieckDescent (K : CausalCoverage I O) (P : Latent X G) : Prop :=
  ∀ S : Sieve X, S ∈ K X → ∃! u : S.arrows.FamilyOfElements P.law.sections, u.Compatible

/-- Even one arbitrarily prescribed covering sieve is a complete test. -/
theorem translation_iff_matching (P : Latent X G) (S : Sieve X) (hS : S ∈ J X) :
    UniquelyTranslatableAcrossModels P ↔
      ∃! u : S.arrows.FamilyOfElements P.law.sections, u.Compatible := by
  rw [← P.solution_iff]
  constructor
  · rintro ⟨f⟩
    refine ⟨fun _ g _ => P.law.restrict g f, fun _ _ _ _ _ _ _ _ _ _ => rfl, ?_⟩
    intro v hv
    obtain ⟨g, hg, -⟩ := P.law.isSheaf S hS v hv
    have e : g = f := P.solutions_unique g f
    subst g
    exact Presieve.FamilyOfElements.ext fun a ha => (hg a ha).symm
  · rintro ⟨u, hu, -⟩
    exact ⟨(P.law.isSheaf S hS u hu).choose⟩

/-- Ontology invariance iff Grothendieck descent. -/
theorem ontologyInvariance_iff_descent (P : Latent X G) :
    UniquelyTranslatableAcrossModels P ↔ SatisfiesGrothendieckDescent J P := by
  constructor
  · exact fun h S hS => (translation_iff_matching P S hS).mp h
  · intro h
    exact (translation_iff_matching P ⊤ (J.top_mem X)).mpr (h ⊤ (J.top_mem X))

end Grounding
