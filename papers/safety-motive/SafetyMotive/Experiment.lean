import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Subsingleton

/-! # The operator algebra

An ambiguity set is a set of possible worlds. A task specifies the sets on which a
single terminal decision can be made safely. The order on tasks is *easiness*.
The order on transformers is *power*. No agency, simulation or equivalence relation
is used in defining the algebra.
-/

namespace Safety

open Set

/-- Every exactly known world is serviceable. This includes the empty-information-set
convention for an unreachable observation. -/
structure Task (W : Type) where
  ok : Set W → Prop
  down : ∀ {A B}, A ⊆ B → ok B → ok A
  small : ∀ {A}, A.Subsingleton → ok A

variable {W : Type}

namespace Task

@[ext] theorem ext {K L : Task W} (h : ∀ A, K.ok A ↔ L.ok A) : K = L := by
  cases K; cases L
  congr
  exact funext fun A => propext (h A)

instance : PartialOrder (Task W) where
  le K L := ∀ A, K.ok A → L.ok A
  le_refl _ _ := id
  le_trans _ _ _ h g A := g A ∘ h A
  le_antisymm _ _ h g := ext fun A => ⟨h A, g A⟩

instance [Finite W] : Finite (Task W) :=
  Finite.of_injective (fun K : Task W => {A | K.ok A}) fun _ _ h =>
    ext fun A => Set.ext_iff.mp h A

/-- Complete identification. -/
def exactTask (W : Type) : Task W where
  ok A := A.Subsingleton
  down h k := k.anti h
  small h := h

/-- Always serviceable. -/
def easy (W : Type) : Task W where
  ok _ := True
  down _ := id
  small _ := trivial

/-- One possible nontrivial ambiguity, besides perfect information. -/
def span (C : Set W) : Task W where
  ok A := A ⊆ C ∨ A.Subsingleton
  down h k := k.imp (h.trans ·) (·.anti h)
  small h := .inr h

/-- Masking by `C` discloses the exact world outside `C`. -/
def mask (K : Task W) (C : Set W) : Task W where
  ok A := K.ok (A ∩ C)
  down h := K.down (fun _ hx => ⟨h hx.1, hx.2⟩)
  small h := K.small (h.anti inter_subset_left)

end Task

/-- The centralizer of all masks among monotone, top-preserving endomaps.
This is an ordered algebra with composition and pointwise choices. -/
structure SafetyMotiveCat (W : Type) where
  run : Task W → Task W
  mono : Monotone run
  normal : run (Task.easy W) = Task.easy W
  localize : ∀ K C, run (K.mask C) = (run K).mask C

namespace SafetyMotiveCat

@[ext] theorem ext {F G : SafetyMotiveCat W}
    (h : ∀ K A, (F.run K).ok A ↔ (G.run K).ok A) : F = G := by
  cases F; cases G
  congr
  exact funext fun K => Task.ext (h K)

instance : PartialOrder (SafetyMotiveCat W) where
  le F G := ∀ K, F.run K ≤ G.run K
  le_refl _ _ := le_rfl
  le_trans _ _ _ h g K := le_trans (h K) (g K)
  le_antisymm _ _ h g := ext fun K A => ⟨h K A, g K A⟩

instance [Finite W] : Finite (SafetyMotiveCat W) := by
  classical
  let := Fintype.ofFinite (Task W)
  exact Finite.of_injective run fun _ _ h => ext fun K A => by rw [h]

/-- Truth at the root determines the entire local operator. -/
theorem root (F : SafetyMotiveCat W) (K : Task W) (A : Set W) :
    (F.run (K.mask A)).ok univ ↔ (F.run K).ok A := by
  rw [F.localize]
  change (F.run K).ok (univ ∩ A) ↔ _
  rw [univ_inter]

theorem le_iff_root (F G : SafetyMotiveCat W) :
    F ≤ G ↔ ∀ K, (F.run K).ok univ → (G.run K).ok univ := by
  refine ⟨fun h K => h K univ, fun h K A ha => ?_⟩
  exact (G.root K A).mp (h _ ((F.root K A).mpr ha))

/-- Throwing information away is always possible, derived from the algebraic laws. -/
theorem extensive (F : SafetyMotiveCat W) (K : Task W) : K ≤ F.run K := by
  intro A ha
  apply (F.root K A).mp
  have : K.mask A = Task.easy W := Task.ext fun _ =>
    ⟨fun _ => trivial, fun _ => K.down inter_subset_right ha⟩
  rw [this, F.normal]
  trivial

/-- Temporal order: first `F`, then an adaptively chosen plan in `G`. -/
def seq (F G : SafetyMotiveCat W) : SafetyMotiveCat W where
  run K := F.run (G.run K)
  mono := F.mono.comp G.mono
  normal := by rw [G.normal, F.normal]
  localize K C := by rw [G.localize, F.localize]

theorem seq_mono {F G H I : SafetyMotiveCat W} (h : F ≤ G) (k : H ≤ I) :
    F.seq H ≤ G.seq I := fun K => le_trans (h _) (G.mono (k K))

theorem seq_assoc (F G H : SafetyMotiveCat W) : (F.seq G).seq H = F.seq (G.seq H) := rfl

/-- The principal chooses a branch. -/
def join (F G : SafetyMotiveCat W) : SafetyMotiveCat W where
  run K := {
    ok A := (F.run K).ok A ∨ (G.run K).ok A
    down h k := k.imp ((F.run K).down h) ((G.run K).down h)
    small h := .inl ((F.run K).small h) }
  mono _ _ h A k := k.imp (F.mono h A) (G.mono h A)
  normal := by rw [F.normal, G.normal]; exact Task.ext fun _ => iff_true_intro (.inl trivial)
  localize K C := by rw [F.localize, G.localize]; rfl

/-- A hostile branch is announced before selecting the corresponding plan. -/
def meet (F G : SafetyMotiveCat W) : SafetyMotiveCat W where
  run K := {
    ok A := (F.run K).ok A ∧ (G.run K).ok A
    down h k := ⟨(F.run K).down h k.1, (G.run K).down h k.2⟩
    small h := ⟨(F.run K).small h, (G.run K).small h⟩ }
  mono _ _ h A k := ⟨F.mono h A k.1, G.mono h A k.2⟩
  normal := by rw [F.normal, G.normal]; exact Task.ext fun _ => iff_true_intro ⟨trivial, trivial⟩
  localize K C := by rw [F.localize, G.localize]; rfl

/-- A mask is itself in the algebra. -/
def restrictTo (C : Set W) : SafetyMotiveCat W where
  run K := K.mask C
  mono _ _ h _ := h _
  normal := rfl
  localize K D := by
    apply Task.ext; intro A
    change K.ok (A ∩ C ∩ D) ↔ K.ok (A ∩ D ∩ C)
    rw [inter_assoc, inter_comm C D, ← inter_assoc]

end SafetyMotiveCat
end Safety
