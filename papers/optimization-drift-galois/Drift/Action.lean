import Mathlib.CategoryTheory.Action
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Card

/-! # Directed optimization, its group completion inside permutations, and simultaneous goals

The generators are *functions*, not a relation specifying reachable endpoints.
The groupoid remembers which function was used. A tuple is always moved by one
common program, even when its index type is infinite. -/

open Equiv CategoryTheory
namespace Drift

abbrev Ops (X : Type) := Set (Perm X)
variable {X I B : Type} {S : Ops X}

abbrev Forward (S : Ops X) := Submonoid.closure S
abbrev Programs (S : Ops X) := Subgroup.closure S
abbrev DriftGroupoid (S : Ops X) := ActionCategory (Programs S) X

def Run (S : Ops X) (x y : X) : Prop := ∃ g ∈ Forward S, g x = y

def PreservedUnder (S : Ops X) (P : X → B) : Prop := ∀ x y, Run S x y → P y = P x

def FixedBy (G : Type) [Category.{0} G] (P : G → B) : Prop :=
  ∀ a b : G, (a ⟶ b) → P b = P a

theorem forward_le (S : Ops X) : Forward S ≤ (Programs S).toSubmonoid :=
  Submonoid.closure_le.mpr fun _ h => Subgroup.subset_closure h

/-- A criterion for when formal inverses are themselves executable. -/
theorem reversible (hinv : ∀ g ∈ S, g⁻¹ ∈ S) : (Programs S).toSubmonoid = Forward S := by
  refine le_antisymm ?_ (forward_le S)
  rw [Programs, Subgroup.closure_toSubmonoid]
  exact Submonoid.closure_le.mpr fun g h => Submonoid.subset_closure
    (h.elim id fun h' => by simpa using hinv g⁻¹ h')

theorem preserved_iff_steps (P : X → B) :
    PreservedUnder S P ↔ ∀ g ∈ S, ∀ x, P (g x) = P x := by
  constructor
  · exact fun h g hg x => h x _ ⟨g, Submonoid.subset_closure hg, rfl⟩
  rintro h x _ ⟨g, hg, rfl⟩
  revert x
  induction hg using Submonoid.closure_induction with
  | mem a ha => exact h a ha
  | one => exact fun _ => rfl
  | mul a b _ _ ia ib => exact fun x => (ia (b x)).trans (ib x)

theorem preserved_iff_programs (P : X → B) :
    PreservedUnder S P ↔ ∀ g ∈ Programs S, ∀ x, P (g x) = P x := by
  rw [preserved_iff_steps]
  refine ⟨?_, fun h g hg => h g (Subgroup.subset_closure hg)⟩
  intro h g hg
  induction hg using Subgroup.closure_induction with
  | mem a ha => exact h a ha
  | one => exact fun _ => rfl
  | mul a b _ _ ia ib => exact fun x => (ia (b x)).trans (ib x)
  | inv a _ ih =>
    intro x
    simpa only [Perm.inv_def, Equiv.apply_symm_apply] using (ih (a⁻¹ x)).symm

/-- Exact-value preservation. This also applies to `Prop`; forward implication
alone need not be constant along an action-groupoid arrow. -/
theorem galois (S : Ops X) (P : X → B) :
    PreservedUnder S P ↔ FixedBy (DriftGroupoid S) (fun a => P a.back) := by
  rw [preserved_iff_programs]
  constructor
  · intro h a b f
    have hf : f.val.val a.back = b.back := f.property
    exact (congrArg P hf.symm).trans (h _ f.val.property _)
  · intro h g hg x
    exact h (x : ActionCategory (Programs S) X) (g x : ActionCategory (Programs S) X)
      ⟨⟨g, hg⟩, rfl⟩

/-- A complete statistic gives both directions of a preservation test. -/
theorem factor {Y : Type} (key : X → Y)
    (complete : ∀ x y, (∃ g ∈ Programs S, g x = y) ↔ key x = key y) (P : X → B) :
    PreservedUnder S P ↔ ∀ x y, key x = key y → P x = P y := by
  rw [preserved_iff_programs]
  constructor
  · intro h x y e
    obtain ⟨g, hg, rfl⟩ := (complete x y).mpr e
    exact (h g hg x).symm
  exact fun h g hg x => (h x _ ((complete x _).mp ⟨g, hg, rfl⟩)).symm

/-- Subobjects of the `I`th power, specified entirely with primitive updates. -/
def Stable (S : Ops X) (P : (I → X) → Prop) : Prop :=
  ∀ g ∈ S, ∀ x, P (g ∘ x) ↔ P x

theorem Stable.program {P : (I → X) → Prop} (h : Stable S P)
    {g : Perm X} (hg : g ∈ Programs S) : ∀ x, P (g ∘ x) ↔ P x := by
  induction hg using Subgroup.closure_induction with
  | mem a ha => exact h a ha
  | one => exact fun _ => Iff.rfl
  | mul a b _ _ ia ib => exact fun x => (ia (b ∘ x)).trans (ib x)
  | inv a _ ih =>
    intro x
    have e : a ∘ (a.symm ∘ x) = x := funext fun i => a.apply_symm_apply (x i)
    exact (ih (a.symm ∘ x)).symm.trans (iff_of_eq (congrArg P e))

def Orbit (S : Ops X) (x y : I → X) : Prop := ∃ g ∈ Programs S, g ∘ x = y

theorem Orbit.refl (S : Ops X) (x : I → X) : Orbit S x x := ⟨1, one_mem _, rfl⟩

theorem orbit_stable (S : Ops X) (x : I → X) : Stable S (Orbit S x) := by
  intro g hg y
  have H : g ∈ Programs S := Subgroup.subset_closure hg
  constructor
  · rintro ⟨a, ha, e⟩
    refine ⟨g⁻¹ * a, mul_mem (inv_mem H) ha, ?_⟩
    funext i
    change g⁻¹ ((a ∘ x) i) = y i
    rw [e]
    exact g.symm_apply_apply _
  · rintro ⟨a, ha, rfl⟩
    exact ⟨g * a, mul_mem H ha, rfl⟩

/-- Indistinguishability by all safe subobjects is simultaneous reachability. -/
theorem orbit_iff (S : Ops X) (x y : I → X) :
    Orbit S x y ↔ ∀ P, Stable S P → (P x ↔ P y) := by
  constructor
  · rintro ⟨g, hg, rfl⟩ P hP
    exact (hP.program hg x).symm
  exact fun h => (h _ (orbit_stable S x)).mp (Orbit.refl S x)

/-- The contravariant Galois correspondence, on *all* powers. -/
theorem antitone_iff (S T : Ops X) :
    Programs S ≤ Programs T ↔ ∀ (I : Type) (P : (I → X) → Prop), Stable T P → Stable S P := by
  refine ⟨fun h _ _ hp _ hg => hp.program (h (Subgroup.subset_closure hg)), ?_⟩
  intro h g hg
  have ht := h X _ (orbit_stable T id)
  obtain ⟨a, ha, e⟩ := (ht.program hg id).mpr (Orbit.refl T id)
  exact (Perm.ext (fun x => congrFun e x) : a = g) ▸ ha

/-- `k`-local agreement. Different restrictions may use different programs. -/
def Local (S : Ops X) (k : ℕ) (x y : I → X) : Prop :=
  ∀ A : Finset I, A.card ≤ k → ∃ g ∈ Programs S, ∀ i ∈ A, g (x i) = y i

theorem Orbit.localize {x y : I → X} (h : Orbit S x y) (k : ℕ) : Local S k x y := by
  obtain ⟨g, hg, rfl⟩ := h
  exact fun _ _ => ⟨g, hg, fun _ _ => rfl⟩

/-- The observable width-`k` hull: a test is any invariant on at most `k` inputs. -/
def Respects (S : Ops X) (k : ℕ) (g : Perm X) : Prop :=
  ∀ (I : Type) [Fintype I], Fintype.card I ≤ k →
    ∀ P : (I → X) → Prop, Stable S P → ∀ x, P (g ∘ x) ↔ P x

theorem respects_iff (S : Ops X) (k : ℕ) (g : Perm X) :
    Respects S k g ↔ Local S k id g := by
  classical
  constructor
  · intro h A hA
    have e := h A (by simpa using hA) _ (orbit_stable S (Subtype.val : A → X)) Subtype.val
    obtain ⟨a, ha, he⟩ := e.mpr (Orbit.refl _ _)
    exact ⟨a, ha, fun i hi => congrFun he ⟨i, hi⟩⟩
  · intro h I _ hI P hP x
    obtain ⟨a, ha, he⟩ := h (Finset.univ.image x)
      (Finset.card_image_le.trans (by simpa using hI))
    have e : a ∘ x = g ∘ x := funext fun i => he (x i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [← e]
    exact hP.program ha x

theorem Respects.mono {k m : ℕ} {g : Perm X} (h : Respects S k g) (hle : m ≤ k) :
    Respects S m g := fun I _ hc => h I (hc.trans hle)

theorem program_respects {g : Perm X} (h : g ∈ Programs S) (k : ℕ) : Respects S k g :=
  fun _ _ _ _ hp => hp.program h

theorem program_of_descent {g : Perm X} {k : ℕ} (h : Respects S k g)
    (descent : ∀ x y : X → X, Local S k x y → Orbit S x y) : g ∈ Programs S := by
  obtain ⟨a, ha, e⟩ := descent id g ((respects_iff S k g).mp h)
  exact (Perm.ext (fun x => congrFun e x) : a = g) ▸ ha

namespace Local
variable {x y : I → X} {k : ℕ} (h : Local S k x y)
include h

theorem one (hk : 1 ≤ k) (i : I) : ∃ g ∈ Programs S, g (x i) = y i := by
  obtain ⟨g, hg, e⟩ := h {i} (by simpa using hk)
  exact ⟨g, hg, e i (Finset.mem_singleton_self _)⟩

theorem three (hk : 3 ≤ k) (i j l : I) :
    ∃ g ∈ Programs S, g (x i) = y i ∧ g (x j) = y j ∧ g (x l) = y l := by
  classical
  obtain ⟨g, hg, e⟩ := h {i,j,l} (le_trans (Finset.card_insert_le _ _)
    ((Nat.succ_le_succ (Finset.card_insert_le _ _)).trans (by simpa using hk)))
  exact ⟨g, hg, e i (by simp), e j (by simp), e l (by simp)⟩

theorem four (hk : 4 ≤ k) (i j l m : I) :
    ∃ g ∈ Programs S, g (x i) = y i ∧ g (x j) = y j ∧ g (x l) = y l ∧ g (x m) = y m := by
  classical
  obtain ⟨g, hg, e⟩ := h {i,j,l,m} (le_trans (Finset.card_insert_le _ _) (le_trans
    (Nat.succ_le_succ (Finset.card_insert_le _ _)) (le_trans
    (Nat.succ_le_succ (Nat.succ_le_succ (Finset.card_insert_le _ _))) (by simpa using hk))))
  exact ⟨g, hg, e i (by simp), e j (by simp), e l (by simp), e m (by simp)⟩

end Local

/-- Orbit tests on small restrictions generate every stable predicate by
arbitrary unions and intersections. Works on any index type satisfying descent. -/
theorem subobject_generators {k : ℕ}
    (descent : ∀ x y : I → X, Local S k x y → Orbit S x y) (P : (I → X) → Prop) :
    Stable S P ↔ ∀ y, P y ↔ ∃ x, P x ∧ Local S k x y := by
  constructor
  · intro h y
    refine ⟨fun hy => ⟨y, hy, (Orbit.refl S y).localize _⟩, ?_⟩
    rintro ⟨x, hx, e⟩
    exact ((orbit_iff S x y).mp (descent x y e) P h).mp hx
  · intro h g hg y
    constructor
    · intro hp
      rw [h y]
      have e : Orbit S (g ∘ y) y := ⟨g⁻¹, inv_mem (Subgroup.subset_closure hg),
        funext fun i => g.symm_apply_apply (y i)⟩
      exact ⟨_, hp, e.localize k⟩
    · intro hp
      rw [h (g ∘ y)]
      exact ⟨_, hp, (show Orbit S y (g ∘ y) from ⟨g, Subgroup.subset_closure hg, rfl⟩).localize k⟩

end Drift
