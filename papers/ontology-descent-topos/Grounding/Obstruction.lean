import Grounding.Descent
import Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Pi.Basic

/-! The obstruction lives in Mathlib's pointed nonabelian Čech H¹ for the
specified covering family. No commutativity or finiteness is required. -/

open CategoryTheory Opposite CategoryTheory.PresheafOfGroups
namespace Grounding
open WorldModelSite

variable {I O G : Type} {X Y Z : WorldModelSite I O} {K : Type*}

structure Atlas (X : WorldModelSite I O) (K : Type*) where
  U : K → WorldModelSite I O
  π : ∀ i, U i ⟶ X
  covers : Sieve.ofArrows U π ∈ J X

variable [Group G]
namespace Latent
variable (P : Latent X G)

/-- Change of calibration may vary between components, but must fix every
trusted reading and must be constant along every intervention. -/
def calibration : Rule I O G where
  vertex x g := ∀ s, P.pin s → X.obs s = x → g = 1
  edge _ _ _ g k := g = k

def gauge (Y : WorldModelSite I O) : Subgroup (Y.Point → G) where
  carrier := P.calibration.Valid Y
  one_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  mul_mem' := by
    intro f g hf hg
    constructor
    · intro x s hs hx
      change f x * g x = 1
      rw [hf.1 x s hs hx, hg.1 x s hs hx, one_mul]
    · intro x y a h
      exact congrArg₂ (· * ·) (hf.2 x y a h) (hg.2 x y a h)
  inv_mem' := by
    intro f hf
    constructor
    · intro x s hs hx
      change (f x)⁻¹ = 1
      rw [hf.1 x s hs hx, inv_one]
    · intro x y a h
      exact congrArg Inv.inv (hf.2 x y a h)

def pull (g : Y ⟶ Z) : P.gauge Z →* P.gauge Y where
  toFun := P.calibration.restrict g
  map_one' := rfl
  map_mul' _ _ := rfl

def gauges : (WorldModelSite I O)ᵒᵖ ⥤ GrpCat where
  obj Y := GrpCat.of (P.gauge Y.unop)
  map g := GrpCat.ofHom (P.pull g.unop)
  map_id _ := GrpCat.ext fun _ => rfl
  map_comp _ _ := GrpCat.ext fun _ => rfl

theorem gauges_isSheaf : Presieve.IsSheaf J (P.gauges ⋙ forget GrpCat) :=
  P.calibration.isSheaf

/-- Left translation preserves the relative changes even in noncommutative groups. -/
def adjust (c : P.gauge Y) (f : P.Solution Y) : P.Solution Y := by
  refine ⟨fun x => c.val x * f.val x, ?_, ?_⟩
  · intro x s hs he
    change c.val x * f.val x = P.value s
    rw [c.property.1 x s hs he, one_mul, f.property.1 x s hs he]
  · intro x y a e
    refine ⟨(f.property.2 x y a e).1, ?_⟩
    intro s t h hs ht
    rw [mul_assoc, (f.property.2 x y a e).2 s t h hs ht, c.property.2 x y a e]

/-- Two solutions always differ by a *section* of the coefficient sheaf. -/
def difference (f g : P.Solution Y) : P.gauge Y := by
  refine ⟨fun x => f.val x * (g.val x)⁻¹, ?_, ?_⟩
  · intro x s hs he
    change f.val x * (g.val x)⁻¹ = 1
    rw [f.property.1 x s hs he, g.property.1 x s hs he, mul_inv_cancel]
  · intro x y a e
    obtain ⟨s, t, h, hs, ht⟩ := (f.property.2 x y a e).1
    change f.val x * (g.val x)⁻¹ = f.val y * (g.val y)⁻¹
    rw [← (f.property.2 x y a e).2 s t h hs ht, ← (g.property.2 x y a e).2 s t h hs ht,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

theorem torsor (f g : P.Solution Y) : ∃! c : P.gauge Y, P.adjust c g = f := by
  refine ⟨P.difference f g, ?_, ?_⟩
  · exact Subtype.ext (funext fun x => inv_mul_cancel_right (f.val x) (g.val x))
  · intro c hc
    subst f
    exact Subtype.ext (funext fun x => (mul_inv_cancel_right (c.val x) (g.val x)).symm)

variable (A : Atlas X K)

abbrev Frames := ∀ i, P.Solution (A.U i)

/-- On an arbitrary test model mapping to both charts, compare their restricted
solutions. This defines a natural cochain without choosing fibre products. -/
def transition (p : P.Frames A) : OneCocycle P.gauges A.U where
  ev i j _ a b := P.difference (P.law.restrict a (p i)) (P.law.restrict b (p j))
  ev_precomp _ _ _ _ _ _ _ := rfl
  ev_trans i j k T a b c := by
    apply Subtype.ext
    funext x
    let u := (p i).val (push a x)
    let v := (p j).val (push b x)
    let w := (p k).val (push c x)
    change u * v⁻¹ * (v * w⁻¹) = u * w⁻¹
    rw [← mul_assoc, inv_mul_cancel_right]

def obstruction (p : P.Frames A) : H1 P.gauges A.U := (P.transition A p).class

/-- The class does not depend on the choice of any local solutions. -/
theorem frame_independence (p q : P.Frames A) : P.obstruction A p = P.obstruction A q := by
  apply OneCocycle.IsCohomologous.class_eq
  refine ⟨fun i => P.difference (q i) (p i), ?_⟩
  intro i j T a b
  apply Subtype.ext
  funext x
  let u := (p i).val (push a x)
  let v := (p j).val (push b x)
  let w := (q i).val (push a x)
  let z := (q j).val (push b x)
  change w * u⁻¹ * (u * v⁻¹) = w * z⁻¹ * (z * v⁻¹)
  rw [← mul_assoc, inv_mul_cancel_right, ← mul_assoc, inv_mul_cancel_right]

/-- A zero-cochain trivializes the cocycle exactly when its adjustments match on
all overlaps in the sense of Mathlib's sheaf condition. -/
theorem trivialization_iff (p : P.Frames A) (c : ZeroCochain P.gauges A.U) :
    OneCohomologyRelation (P.transition A p).toOneCochain 1 c ↔
      Presieve.Arrows.Compatible P.law.sections A.π (fun i => P.adjust (c i) (p i)) := by
  constructor
  · intro h i j T a b _
    apply Subtype.ext
    funext x
    have e := congrArg (fun z : P.gauge T => z.val x) (h i j a b)
    let u := (p i).val (push a x)
    let v := (p j).val (push b x)
    let l := (c i).val (push a x)
    let r := (c j).val (push b x)
    change l * (u * v⁻¹) = 1 * r at e
    rw [one_mul, ← mul_assoc] at e
    exact mul_inv_eq_iff_eq_mul.mp e
  · intro h i j T a b
    apply Subtype.ext
    funext x
    have e := congrArg (fun z : P.Solution T => z.val x) (h i j T a b (Subsingleton.elim _ _))
    let u := (p i).val (push a x)
    let v := (p j).val (push b x)
    let l := (c i).val (push a x)
    let r := (c j).val (push b x)
    change l * (u * v⁻¹) = 1 * r
    rw [one_mul, ← mul_assoc]
    exact mul_inv_eq_iff_eq_mul.mpr e

/-- Exact obstruction, in both directions. The gluing step uses the covering
hypothesis and the sheaf theorem, not a postulated choice of global frames. -/
theorem obstruction_iff_solution (p : P.Frames A) :
    P.obstruction A p = 1 ↔ Nonempty (P.Solution X) := by
  change (P.transition A p).class = (1 : OneCocycle P.gauges A.U).class ↔ _
  rw [OneCocycle.class_eq_iff]
  constructor
  · rintro ⟨c, hc⟩
    have match' := (P.trivialization_iff A p c).mp hc
    have sheaf := P.law.isSheaf.isSheafFor (Presieve.ofArrows A.U A.π) A.covers
    obtain ⟨f, -, -⟩ := (Presieve.isSheafFor_arrows_iff _ A.π).mp sheaf _ match'
    exact ⟨f⟩
  · rintro ⟨f⟩
    choose c hc using fun i => (P.torsor (P.law.restrict (A.π i) f) (p i)).exists
    refine ⟨c, (P.trivialization_iff A p c).mpr ?_⟩
    intro i j T a b _
    change P.law.restrict a (P.adjust (c i) (p i)) = P.law.restrict b (P.adjust (c j) (p j))
    rw [hc i, hc j]
    rfl

theorem translation_iff_H1 (p : P.Frames A) :
    UniquelyTranslatableAcrossModels P ↔ P.obstruction A p = 1 :=
  P.solution_iff.symm.trans (P.obstruction_iff_solution A p).symm

theorem descent_iff_H1 (p : P.Frames A) :
    SatisfiesGrothendieckDescent J P ↔ P.obstruction A p = 1 :=
  (ontologyInvariance_iff_descent P).symm.trans (P.translation_iff_H1 A p)

/-- Every other locally soluble covering family gives the same verdict, even
when neither family refines the other. -/
theorem cover_independence {L : Type*} (B : Atlas X L) (p : P.Frames A) (q : P.Frames B) :
    P.obstruction A p = 1 ↔ P.obstruction B q = 1 :=
  (P.obstruction_iff_solution A p).trans (P.obstruction_iff_solution B q).symm

end Latent

/-- There is a canonical test cover, including isolated vertices. -/
abbrev Test (X : WorldModelSite I O) :=
  X.Point ⊕ {e : O × I × O // X.Trial e.1 e.2.1 e.2.2}

def probe : Test X → WorldModelSite I O
  | .inl x => point x.val
  | .inr e => arc e.val.1 e.val.2.1 e.val.2.2

def probeMap : ∀ t : Test X, probe t ⟶ X
  | .inl x => pointIn x.property
  | .inr e => arcIn e.property

def elementary (X : WorldModelSite I O) : Atlas X (Test X) where
  U := probe
  π := probeMap
  covers := by
    rw [covering_iff]
    exact ⟨fun x h => ⟨.inl ⟨x, h⟩, (), rfl⟩,
      fun x a y h => ⟨.inr ⟨(x, a, y), h⟩, arc_trial x y a⟩⟩

/-- Failure of even one elementary test precludes local frames on *any* cover. -/
theorem elementary_of_frames (P : Latent X G) (A : Atlas X K) (p : P.Frames A) :
    Nonempty (P.Frames (elementary X)) := by
  have h := (covering_iff A.π).mp A.covers
  refine ⟨fun t => ?_⟩
  cases t with
  | inl x =>
    let w := h.1 _ x.property
    exact P.law.restrict (pointIn w.choose_spec) (p w.choose)
  | inr e =>
    let w := h.2 _ _ _ e.property
    exact P.law.restrict (arcIn w.choose_spec) (p w.choose)

/-- Unconditional two-stage form: first solve each point and trial, then test
its class. No local-solubility hypothesis is implicit in this statement. -/
theorem translation_iff_elementary (P : Latent X G) :
    UniquelyTranslatableAcrossModels P ↔
      ∃ p : P.Frames (elementary X), P.obstruction (elementary X) p = 1 := by
  constructor
  · intro h
    obtain ⟨f⟩ := P.solution_iff.mpr h
    let p : P.Frames (elementary X) := fun i => P.law.restrict (probeMap i) f
    exact ⟨p, (P.translation_iff_H1 _ p).mp h⟩
  · rintro ⟨p, h⟩
    exact (P.translation_iff_H1 _ p).mpr h

end Grounding
