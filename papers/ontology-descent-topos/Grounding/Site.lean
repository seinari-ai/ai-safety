import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Mathlib.CategoryTheory.Category.Preorder

/-! A site of relational causal models. The empirical protocol records single
intervention trials including both endpoints, not just their marginal supports. -/

open CategoryTheory Opposite
namespace Grounding

/-- A trial `step s a t` records an allowed outcome of applying `a` in state `s`.
A state may have zero, one or many outcomes for an intervention. -/
structure WorldModelSite (I O : Type) where
  State : Type
  obs : State → O
  step : State → I → State → Prop

variable {I O : Type}
namespace WorldModelSite

variable (X : WorldModelSite I O)

def Sees (x : O) : Prop := ∃ s, X.obs s = x

def Trial (x : O) (a : I) (y : O) : Prop :=
  ∃ s t, X.step s a t ∧ X.obs s = x ∧ X.obs t = y

abbrev Point := {x : O // X.Sees x}

def view (s : X.State) : X.Point := ⟨X.obs s, s, rfl⟩

/-- Empirical inclusion forgets which latent states witnessed each trial. -/
structure Refines (Y : WorldModelSite I O) : Prop where
  sees : ∀ ⦃x⦄, X.Sees x → Y.Sees x
  trial : ∀ ⦃x a y⦄, X.Trial x a y → Y.Trial x a y

instance : Preorder (WorldModelSite I O) where
  le := Refines
  le_refl _ := ⟨fun _ h => h, fun _ _ _ h => h⟩
  le_trans _ _ _ f g := ⟨fun _ h => g.sees (f.sees h), fun _ _ _ h => g.trial (f.trial h)⟩

variable {X} {Y Z : WorldModelSite I O}

def push (f : X ⟶ Y) (x : X.Point) : Y.Point := ⟨x.val, (leOfHom f).sees x.property⟩

def point (x : O) : WorldModelSite I O := ⟨Unit, fun _ => x, fun _ _ _ => False⟩

def arc (x : O) (a : I) (y : O) : WorldModelSite I O :=
  ⟨Bool, fun b => if b then y else x, fun u i v => u = false ∧ i = a ∧ v = true⟩

variable {x y : O} {a : I}

theorem arc_trial (x y : O) (a : I) : (arc x a y).Trial x a y :=
  ⟨false, true, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

def pointIn (h : X.Sees x) : point x ⟶ X := homOfLE (by
  constructor
  · rintro _ ⟨s, rfl⟩; exact h
  · rintro _ _ _ ⟨s, t, hst, -, -⟩; exact False.elim hst)

def arcIn (h : X.Trial x a y) : arc x a y ⟶ X := homOfLE (by
  constructor
  · obtain ⟨s, t, -, hs, ht⟩ := h
    rintro _ ⟨b, rfl⟩
    cases b
    · exact ⟨s, hs⟩
    · exact ⟨t, ht⟩
  · rintro _ _ _ ⟨u, v, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩; exact h)

end WorldModelSite
open WorldModelSite

abbrev CausalCoverage (I O : Type) := GrothendieckTopology (WorldModelSite I O)

/-- A covering sieve contains all the vertex and labelled-edge tests into its target. -/
def J : CausalCoverage I O where
  sieves _ := {S | (∀ x h, S (pointIn (x := x) h)) ∧ ∀ x a y h, S (arcIn (x := x) (a := a) (y := y) h)}
  top_mem' _ := ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩
  pullback_stable' _ _ _ f h :=
    ⟨fun x hx => h.1 x ((leOfHom f).sees hx), fun x a y he => h.2 x a y ((leOfHom f).trial he)⟩
  transitive' _ _ h _ k :=
    ⟨fun x hx => (k (h.1 x hx)).1 x ⟨(), rfl⟩,
     fun x a y he => (k (h.2 x a y he)).2 x a y (arc_trial x y a)⟩

variable {X Y : WorldModelSite I O}

/-- Operational form of coverage for a family of arbitrary models, not necessarily submodels. -/
theorem covering_iff {K : Type*} {U : K → WorldModelSite I O} (π : ∀ i, U i ⟶ X) :
    Sieve.ofArrows U π ∈ J X ↔
      (∀ x, X.Sees x → ∃ i, (U i).Sees x) ∧
      (∀ x a y, X.Trial x a y → ∃ i, (U i).Trial x a y) := by
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨i, g, -⟩ := Sieve.ofArrows.exists (h.1 x hx)
      exact ⟨i, (leOfHom g).sees ⟨(), rfl⟩⟩
    · intro x a y he
      obtain ⟨i, g, -⟩ := Sieve.ofArrows.exists (h.2 x a y he)
      exact ⟨i, (leOfHom g).trial (arc_trial x y a)⟩
  · rintro ⟨hv, he⟩
    constructor
    · intro x hx
      obtain ⟨i, hi⟩ := hv x hx
      exact (Sieve.ofArrows U π).downward_closed (Sieve.ofArrows_mk U π i) (pointIn hi)
    · intro x a y h
      obtain ⟨i, hi⟩ := he x a y h
      exact (Sieve.ofArrows U π).downward_closed (Sieve.ofArrows_mk U π i) (arcIn hi)

/-- Local constraints need not be functional, invertible or deterministic. -/
structure Rule (I O A : Type) where
  vertex : O → A → Prop
  edge : O → I → O → A → A → Prop

namespace Rule
variable {A : Type} (R : Rule I O A)

def Valid (X : WorldModelSite I O) (f : X.Point → A) : Prop :=
  (∀ x, R.vertex x.val (f x)) ∧
    ∀ (x y : X.Point) (a : I), X.Trial x.val a y.val → R.edge x.val a y.val (f x) (f y)

abbrev Section (X : WorldModelSite I O) := {f : X.Point → A // Valid R X f}

def restrict (g : Y ⟶ X) (f : Section R X) : Section R Y :=
  ⟨fun x => f.val (push g x), fun x => f.property.1 (push g x),
    fun x y a h => f.property.2 (push g x) (push g y) a ((leOfHom g).trial h)⟩

def sections : (WorldModelSite I O)ᵒᵖ ⥤ Type where
  obj X := Section R X.unop
  map g := TypeCat.ofHom (restrict R g.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- All trial-local constraint systems are genuine sheaves, even the unsatisfiable ones.
The proof reads values at point tests and checks constraints at arc tests. -/
theorem isSheaf : Presieve.IsSheaf J (sections R) := by
  intro X S hS u hu
  let f : X.Point → A := fun x =>
    (u (pointIn x.property) (hS.1 x.val x.property)).val ((point x.val).view ())
  have hf {Y : WorldModelSite I O} (g : Y ⟶ X) (hg : S g) (x : Y.Point) :
      f (push g x) = (u g hg).val x := by
    have he := hu (𝟙 (point x.val)) (pointIn x.property)
      (hS.1 x.val ((leOfHom g).sees x.property)) hg (Subsingleton.elim _ _)
    exact congrArg (fun t : Section R (point x.val) => t.val ((point x.val).view ())) he
  have valid : Valid R X f := by
    constructor
    · intro x
      exact (u (pointIn x.property) (hS.1 x.val x.property)).property.1 ((point x.val).view ())
    intro x y a e
    let g := arcIn e
    have hg : S g := hS.2 _ _ _ e
    let s := (arc x.val a y.val).view false
    let t := (arc x.val a y.val).view true
    change R.edge x.val a y.val (f (push g s)) (f (push g t))
    rw [hf g hg s, hf g hg t]
    exact (u g hg).property.2 s t a (arc_trial _ _ _)
  refine ⟨⟨f, valid⟩, ?_, ?_⟩
  · intro Y g hg
    exact Subtype.ext (funext (hf g hg))
  · intro v hv
    apply Subtype.ext
    funext x
    exact congrArg (fun t : Section R (point x.val) => t.val ((point x.val).view ()))
      (hv (pointIn x.property) (hS.1 x.val x.property))

end Rule
end Grounding
