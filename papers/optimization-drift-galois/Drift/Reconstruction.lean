import Drift.Action
import Mathlib.CategoryTheory.Endomorphism

/-! # Reconstructing the transformation group as actual natural automorphisms

Objects are stable relations on the allowed powers. Morphisms are functions
induced by renaming or repeating coordinates. Neither the maps nor the fibre
functor take group elements as input. The same construction at restricted
arities computes the observable enlargement of the group. -/

open CategoryTheory Equiv
namespace Drift

variable {X : Type} {S : Ops X} {A : Type → Prop}

/-- All operations compatible with the invariant relations at the chosen arities. -/
def hull (S : Ops X) (A : Type → Prop) : Subgroup (Perm X) where
  carrier := {g | ∀ (I : Type), A I → ∀ P : (I → X) → Prop, Stable S P →
    ∀ t, P (g ∘ t) ↔ P t}
  one_mem' := fun _ _ _ _ _ => Iff.rfl
  mul_mem' := fun {f g} hf hg I a P hp t => (hf I a P hp (g ∘ t)).trans (hg I a P hp t)
  inv_mem' := by
    intro g hg I a P hp t
    have e : g ∘ (g.symm ∘ t) = t := funext fun i => g.apply_symm_apply _
    exact (hg I a P hp (g.symm ∘ t)).symm.trans (iff_of_eq (congrArg P e))

def width (k : ℕ) (I : Type) : Prop := ∃ f : Fintype I, @Fintype.card I f ≤ k

theorem mem_width {g : Perm X} {k : ℕ} : g ∈ hull S (width k) ↔ Respects S k g := by
  refine ⟨fun h I f hi => h I ⟨f, hi⟩, ?_⟩
  rintro h I ⟨f, hi⟩
  exact @h I f hi

theorem hull_full (S : Ops X) : hull S (fun _ => True) = Programs S := by
  apply le_antisymm
  · intro g hg
    obtain ⟨a, ha, e⟩ := (hg X trivial _ (orbit_stable S id) id).mpr (Orbit.refl _ _)
    exact (Perm.ext (fun x => congrFun e x) : a = g) ▸ ha
  exact fun _ h _ _ _ hp => hp.program h

/-- A stable subobject of an allowed power. -/
structure View (S : Ops X) (A : Type → Prop) where
  I : Type
  arity : A I
  test : (I → X) → Prop
  stable : Stable S test

namespace View

def Point (V : View S A) := {t // V.test t}

/-- Extensionally equal substitutions give the same arrow. -/
def Arrow (V W : View S A) :=
  {f : V.Point → W.Point // ∃ j : W.I → V.I, ∀ t, (f t).val = t.val ∘ j}

instance : Category.{0} (View S A) where
  Hom := Arrow
  id _ := ⟨id, id, fun _ => rfl⟩
  comp f g := ⟨g.val ∘ f.val, by
    obtain ⟨i, hi⟩ := f.property
    obtain ⟨j, hj⟩ := g.property
    exact ⟨i ∘ j, fun t => by rw [Function.comp_apply, hj, hi]; rfl⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def fibre (S : Ops X) (A : Type → Prop) : View S A ⥤ Type where
  obj V := V.Point
  map f := TypeCat.ofHom f.val
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (fibre S A).Faithful where
  map_injective h := Subtype.ext (funext (ConcreteCategory.congr_hom h))

/-- Each compatible permutation acts componentwise on every fibre. -/
def onPoints (g : hull S A) (V : View S A) : Perm V.Point where
  toFun t := ⟨g.val ∘ t.val, (g.property V.I V.arity V.test V.stable t.val).mpr t.property⟩
  invFun t := ⟨g.val.symm ∘ t.val,
    ((g⁻¹ : hull S A).property V.I V.arity V.test V.stable t.val).mpr t.property⟩
  left_inv _ := Subtype.ext (funext fun _ => g.val.symm_apply_apply _)
  right_inv _ := Subtype.ext (funext fun _ => g.val.apply_symm_apply _)

def act (S : Ops X) (A : Type → Prop) : hull S A →* Aut (fibre S A) where
  toFun g := NatIso.ofComponents (fun V => (onPoints g V).toIso) (by
    intro V W f
    obtain ⟨j, hj⟩ := f.property
    apply ConcreteCategory.hom_ext
    intro t
    apply Subtype.ext
    change g.val ∘ (f.val t).val = (f.val (onPoints g V t)).val
    exact (congrArg (fun z => g.val ∘ z) (hj t)).trans (hj (onPoints g V t)).symm)
  map_one' := Aut.ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
  map_mul' _ _ := Aut.ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

/-- Projections to a single unconditioned coordinate detect every component. -/
def base (S : Ops X) (h : A Unit) : View S A :=
  ⟨Unit, h, fun _ => True, fun _ _ _ => Iff.rfl⟩

def point (S : Ops X) (h : A Unit) (x : X) : (base S h).Point := ⟨fun _ => x, trivial⟩

def project (V : View S A) (h : A Unit) (i : V.I) : V ⟶ base S h :=
  ⟨fun t => point S h (t.val i), fun _ => i, fun _ => rfl⟩

def read (h : A Unit) (a : Aut (fibre S A)) (x : X) : X :=
  (a.hom.app (base S h) (point S h x)).val ()

theorem coordinate (h : A Unit) (a : Aut (fibre S A)) (V : View S A) (t : V.Point) (i : V.I) :
    read h a (t.val i) = (a.hom.app V t).val i := by
  exact congrArg (fun z : (base S h).Point => z.val ()) (a.hom.naturality_apply (project V h i) t)

theorem read_inv (h : A Unit) (a : Aut (fibre S A)) (x : X) :
    read h a⁻¹ (read h a x) = x := by
  have e := coordinate h a⁻¹ (base S h) (a.hom.app (base S h) (point S h x)) ()
  have k := ConcreteCategory.congr_hom (congrArg (fun f => NatTrans.app f (base S h))
    a.hom_inv_id) (point S h x)
  exact e.trans (congrArg (fun z : (base S h).Point => z.val ()) k)

def underlying (h : A Unit) (a : Aut (fibre S A)) : Perm X where
  toFun := read h a
  invFun := read h a⁻¹
  left_inv := read_inv h a
  right_inv x := by simpa only [inv_inv] using read_inv h a⁻¹ x

theorem maps_view (h : A Unit) (a : Aut (fibre S A)) (V : View S A)
    (t : V.I → X) (ht : V.test t) : V.test (read h a ∘ t) := by
  have e : read h a ∘ t = (a.hom.app V ⟨t, ht⟩).val := funext (coordinate h a V ⟨t, ht⟩)
  rw [e]
  exact (a.hom.app V ⟨t, ht⟩).property

theorem underlying_mem (h : A Unit) (a : Aut (fibre S A)) : underlying h a ∈ hull S A := by
  intro I hi P hp t
  let V : View S A := ⟨I, hi, P, hp⟩
  refine ⟨fun ht => ?_, maps_view h a V t⟩
  have he : read h a⁻¹ ∘ (read h a ∘ t) = t := funext fun _ => read_inv h a _
  exact he ▸ (maps_view h a⁻¹ V (read h a ∘ t) ht : P (read h a⁻¹ ∘ (read h a ∘ t)))

/-- Genuine group isomorphism, for any choice of arities containing the singleton. -/
def reconstruction (S : Ops X) (h : A Unit) : hull S A ≃* Aut (fibre S A) where
  toFun := act S A
  invFun a := ⟨underlying h a, underlying_mem h a⟩
  left_inv _ := rfl
  right_inv a := by
    apply Aut.ext
    apply NatTrans.ext
    funext V
    apply ConcreteCategory.hom_ext
    intro t
    exact Subtype.ext (funext (coordinate h a V t))
  map_mul' := map_mul (act S A)

/-- All subobjects recover actual programs, with their multiplication. -/
def fullReconstruction (S : Ops X) : Programs S ≃* Aut (fibre S (fun _ => True)) :=
  (MulEquiv.subgroupCongr (hull_full S).symm).trans (reconstruction S trivial)

end View
end Drift
