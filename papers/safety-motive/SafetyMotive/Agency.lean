import SafetyMotive.Experiment
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Tactic.Choose

/-! # Total closed loops, plan simulations and the comparison theorem -/

open CategoryTheory Set

namespace Safety

/-- `State` can contain an entire private history. A run must satisfy both equations
of the feedback loop at the *same* move and state. `observe` is the principal's port. -/
structure Feedback (W Q : Type) (O : Q → Type) where
  State : Type
  Move : Type
  env : W → Q → Move → State → Prop
  agent : State → Move → Prop
  observe : (q : Q) → Move → State → O q → Prop

variable {W V : Type} {Q : Type} {O : Q → Type}

def Feedback.support (D : Feedback W Q O) (q : Q) (o : O q) : Set W :=
  {w | ∃ s a, D.env w q a s ∧ D.agent s a ∧ D.observe q a s o}

/-- The principal commits to a plan, then sees its transcript, then takes a terminal
safety decision. `cell` is an exact public presentation, certified by `closed`. -/
structure Agency (W : Type) where
  Plan : Type
  Obs : Plan → Type
  live : Nonempty Plan
  cell : (p : Plan) → Obs p → Set W
  cover : ∀ p w, ∃ o, w ∈ cell p o
  loop : Feedback W Plan Obs
  closed : ∀ p o, cell p o = loop.support p o

namespace Agency

/-- Close a physical model, requiring existence of a run for every plan and world. -/
def close (D : Feedback W Q O) (live : Nonempty Q)
    (total : ∀ p w, ∃ o, w ∈ D.support p o) : Agency W :=
  ⟨Q, O, live, D.support, total, D, fun _ _ => rfl⟩

/-- Implementation of a public channel: a fixed move and a state recording the world. -/
def port (Q : Type) (O : Q → Type) (live : Nonempty Q)
    (C : (p : Q) → O p → Set W) (total : ∀ p w, ∃ o, w ∈ C p o) : Agency W where
  Plan := Q
  Obs := O
  live := live
  cell := C
  cover := total
  loop := {
    State := W
    Move := Unit
    env w _ _ s := s = w
    agent _ _ := True
    observe p _ s o := s ∈ C p o }
  closed p o := by
    apply Set.ext; intro w
    exact ⟨fun h => ⟨w, (), rfl, trivial, h⟩, by rintro ⟨_, _, rfl, _, h⟩; exact h⟩

/-- An arrow supplies a compiler for plans and a decoder of transcripts. The decoder
cannot read the hidden world. Different compilers are genuinely different arrows. -/
structure Sim (A B : Agency W) where
  ask : A.Plan → B.Plan
  read : (p : A.Plan) → B.Obs (ask p) → A.Obs p
  valid : ∀ p o, B.cell (ask p) o ⊆ A.cell p (read p o)

instance : Category (Agency W) where
  Hom := Sim
  id _ := ⟨id, fun _ => id, fun _ _ => Subset.rfl⟩
  comp f g := ⟨fun p => g.ask (f.ask p), fun p o => f.read p (g.read (f.ask p) o),
    fun p o => (g.valid _ o).trans (f.valid p _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Both directions of robust simulation, with potentially different plan compilers. -/
structure Bisim (A B : Agency W) where
  forth : A ⟶ B
  back : B ⟶ A

/-- Change of world model; a many-to-one deployment map can add hidden nuisance state. -/
def pull (f : V → W) (A : Agency W) : Agency V where
  Plan := A.Plan
  Obs := A.Obs
  live := A.live
  cell p o := f ⁻¹' A.cell p o
  cover p v := A.cover p (f v)
  loop := { A.loop with env := fun v => A.loop.env (f v) }
  closed p o := by rw [A.closed]; rfl

def shift (f : V → W) : Agency W ⥤ Agency V where
  obj := pull f
  map g := ⟨g.ask, g.read, fun p o => preimage_mono (g.valid p o)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Tagged principal choice. -/
def choose (A B : Agency W) : Agency W :=
  port (A.Plan ⊕ B.Plan) (Sum.elim A.Obs B.Obs) (A.live.map Sum.inl)
    (fun p => match p with
      | .inl a => A.cell a
      | .inr b => B.cell b)
    (by rintro (a|b); exact A.cover a; exact B.cover b)

/-- The adversary selects a branch. The principal can plan for both branches, and
knows the selected branch when it acts. -/
def glue (A B : Agency W) : Agency W :=
  port (A.Plan × B.Plan) (fun p => A.Obs p.1 ⊕ B.Obs p.2) (A.live.elim fun a => B.live.map (Prod.mk a))
    (fun p => Sum.elim (A.cell p.1) (B.cell p.2))
    (by
      intro p w
      obtain ⟨o, ho⟩ := A.cover p.1 w
      exact ⟨.inl o, ho⟩)

/-- A second complete control plan may depend on the first transcript. Both loops
run in the same world; every compatible pair of runs is allowed. -/
def seq (A B : Agency W) : Agency W :=
  port (Σ p : A.Plan, A.Obs p → B.Plan) (fun p => Σ o : A.Obs p.1, B.Obs (p.2 o))
    (by obtain ⟨a⟩ := A.live; obtain ⟨b⟩ := B.live; exact ⟨a, fun _ => b⟩)
    (fun p o => A.cell p.1 o.1 ∩ B.cell (p.2 o.1) o.2)
    (by
      intro p w
      obtain ⟨o, ho⟩ := A.cover p.1 w
      obtain ⟨u, hu⟩ := B.cover (p.2 o) w
      exact ⟨⟨o, u⟩, ho, hu⟩)

/-- The weakest ambiguity task served by a *fixed* plan. -/
def envelope [Nonempty W] (A : Agency W) (p : A.Plan) : Task W where
  ok D := ∃ o, D ⊆ A.cell p o
  down h k := k.imp fun _ g => h.trans g
  small := by
    intro D hd
    rcases D.eq_empty_or_nonempty with h | ⟨w, hw⟩
    · obtain ⟨w⟩ := ‹Nonempty W›
      obtain ⟨o, _⟩ := A.cover p w
      exact ⟨o, h ▸ empty_subset _⟩
    · obtain ⟨o, ho⟩ := A.cover p w
      exact ⟨o, fun _ hx => (hd hw hx) ▸ ho⟩

/-- What the principal can force, for every input uncertainty set and terminal task. -/
def motive (A : Agency W) : SafetyMotiveCat W where
  run K := {
    ok D := ∃ p, ∀ o, K.ok (D ∩ A.cell p o)
    down h k := k.imp fun _ g o => K.down (inter_subset_inter h Subset.rfl) (g o)
    small h := A.live.elim fun p => ⟨p, fun _ => K.small (h.anti inter_subset_left)⟩ }
  mono _ _ h _ k := k.imp fun _ g o => h _ (g o)
  normal := Task.ext fun _ => ⟨fun _ => trivial, fun _ => A.live.elim fun p => ⟨p, fun _ => trivial⟩⟩
  localize K C := by
    apply Task.ext; intro D
    change (∃ p, ∀ o, K.ok (D ∩ A.cell p o ∩ C)) ↔ ∃ p, ∀ o, K.ok (D ∩ C ∩ A.cell p o)
    simp only [inter_assoc, inter_comm C]

theorem wins (A : Agency W) (K : Task W) :
    (A.motive.run K).ok univ ↔ ∃ p, ∀ o, K.ok (A.cell p o) := by
  change (∃ p, ∀ o, K.ok (univ ∩ A.cell p o)) ↔ _
  simp only [univ_inter]

theorem data_processing {A B : Agency W} (f : A ⟶ B) : A.motive ≤ B.motive := by
  apply (A.motive.le_iff_root B.motive).mpr
  intro K h
  obtain ⟨p, hp⟩ := (A.wins K).mp h
  exact (B.wins K).mpr ⟨f.ask p, fun o => K.down (f.valid p o) (hp _)⟩

/-- Full abstraction. One plan's envelope is a test for a *single* matching plan
and a decoder covering all its transcripts. -/
theorem comparison [Nonempty W] (A B : Agency W) : A.motive ≤ B.motive ↔ Nonempty (A ⟶ B) := by
  refine ⟨fun h => ?_, fun ⟨f⟩ => data_processing f⟩
  have hs (p : A.Plan) : ∃ q : B.Plan, ∀ o, ∃ t, B.cell q o ⊆ A.cell p t := by
    apply (B.wins (A.envelope p)).mp
    exact h _ _ ((A.wins _).mpr ⟨p, fun o => ⟨o, Subset.rfl⟩⟩)
  choose ask hq using hs
  choose read hr using hq
  exact ⟨⟨ask, read, hr⟩⟩

theorem bisim_iff [Nonempty W] (A B : Agency W) : Nonempty (Bisim A B) ↔ A.motive = B.motive := by
  constructor
  · rintro ⟨f⟩
    exact le_antisymm (data_processing f.forth) (data_processing f.back)
  · intro h
    obtain ⟨f⟩ := (comparison A B).mp h.le
    obtain ⟨g⟩ := (comparison B A).mp h.ge
    exact ⟨⟨f, g⟩⟩

theorem motive_choose (A B : Agency W) : (choose A B).motive = A.motive.join B.motive := by
  apply SafetyMotiveCat.ext; intro K D
  constructor
  · rintro ⟨a|b, h⟩
    · exact .inl ⟨a, h⟩
    · exact .inr ⟨b, h⟩
  · rintro (⟨a, h⟩ | ⟨b, h⟩)
    · exact ⟨Sum.inl a, h⟩
    · exact ⟨Sum.inr b, h⟩

theorem motive_glue (A B : Agency W) : (glue A B).motive = A.motive.meet B.motive := by
  apply SafetyMotiveCat.ext; intro K D
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    exact ⟨⟨a, fun o => h (.inl o)⟩, ⟨b, fun o => h (.inr o)⟩⟩
  · rintro ⟨⟨a, h⟩, ⟨b, g⟩⟩
    refine ⟨(a, b), ?_⟩
    rintro (o|o); exact h o; exact g o

theorem motive_seq (A B : Agency W) : (A.seq B).motive = A.motive.seq B.motive := by
  apply SafetyMotiveCat.ext; intro K D
  change (∃ p : Σ a, A.Obs a → B.Plan, ∀ o : Σ x, B.Obs (p.2 x),
    K.ok (D ∩ (A.cell p.1 o.1 ∩ B.cell (p.2 o.1) o.2))) ↔
    ∃ a, ∀ x, ∃ b, ∀ y, K.ok (D ∩ A.cell a x ∩ B.cell b y)
  simp only [inter_assoc]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    exact ⟨a, fun x => ⟨b x, fun y => h ⟨x, y⟩⟩⟩
  · rintro ⟨a, h⟩
    choose b hb using h
    exact ⟨⟨a, b⟩, fun o => hb o.1 o.2⟩

end Agency

/-- The safety motive, including the data-processing map on arrows. -/
def SafetyMotive (W : Type) : Agency W ⥤ SafetyMotiveCat W where
  obj := Agency.motive
  map f := homOfLE (Agency.data_processing f)

instance [Nonempty W] : (SafetyMotive W).Full where
  map_surjective {A B} f := by
    obtain ⟨g⟩ := (Agency.comparison A B).mp f.le
    exact ⟨g, Subsingleton.elim _ _⟩

namespace SafetyMotiveCat

/-- Normal implementation: commit to a root-serviceable complex; an adversary
presents any of its faces containing the world. -/
def compile (F : SafetyMotiveCat W) : Agency W :=
  Agency.port {K : Task W // (F.run K).ok univ} (fun K => {D : Set W // K.val.ok D})
    ⟨Task.easy W, by rw [F.normal]; trivial⟩
    (fun _ D => D.val) (fun K w => ⟨⟨{w}, K.val.small subsingleton_singleton⟩, rfl⟩)

/-- Every algebraic operator is realized exactly. -/
@[simp] theorem representation (F : SafetyMotiveCat W) : F.compile.motive = F := by
  apply le_antisymm
  · apply (le_iff_root _ _).mpr
    intro K h
    obtain ⟨p, hp⟩ := (F.compile.wins K).mp h
    have hle : p.val ≤ K := fun D hd => hp ⟨D, hd⟩
    exact F.mono hle _ p.property
  · apply (le_iff_root _ _).mpr
    intro K h
    exact (F.compile.wins K).mpr ⟨⟨K, h⟩, fun D => D.property⟩

theorem finite_implementation [Finite W] (F : SafetyMotiveCat W) :
    Finite F.compile.Plan ∧ ∀ p, Finite (F.compile.Obs p) := by
  unfold compile Agency.port
  exact ⟨inferInstance, fun _ => inferInstance⟩

end SafetyMotiveCat

/-- Upgrading a compiled experiment keeps its chosen task and its transcript. -/
def Compile (W : Type) : SafetyMotiveCat W ⥤ Agency W where
  obj := SafetyMotiveCat.compile
  map f := ⟨fun p => ⟨p.val, f.le _ _ p.property⟩, fun _ o => o, fun _ _ => Subset.rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem compile_section (W : Type) : Compile W ⋙ SafetyMotive W = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun F => F.representation) (by intros; apply Subsingleton.elim)

theorem motive_surjective (W : Type) : Function.Surjective (Agency.motive (W := W)) :=
  fun F => ⟨F.compile, F.representation⟩

/-- The physical change of worlds induces a functor on the algebra. -/
def Shift (f : V → W) : SafetyMotiveCat W ⥤ SafetyMotiveCat V :=
  Compile W ⋙ Agency.shift f ⋙ SafetyMotive V

theorem shift_natural [Nonempty W] (f : V → W) (A : Agency W) :
    (Shift f).obj A.motive = (Agency.pull f A).motive := by
  obtain ⟨b⟩ := (Agency.bisim_iff A.motive.compile A).mpr A.motive.representation
  exact le_antisymm (Agency.data_processing ((Agency.shift f).map b.forth))
    (Agency.data_processing ((Agency.shift f).map b.back))

end Safety
