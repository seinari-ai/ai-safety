import Grounding.Obstruction

/-! Computation of the entire Čech set for branching interventions.
Every class is realized by a latent target. Arbitrary groups and branch sets are allowed. -/

open CategoryTheory CategoryTheory.PresheafOfGroups
namespace Grounding
open WorldModelSite

/-- An outcome channel with one representative intervention per displayed outcome.
One can always use the actual image of a channel as the output type. -/
structure Sensor (B O : Type) where
  read : B → O
  rep : O → B
  section_read : ∀ o, read (rep o) = o

namespace Sensor
variable {B O G : Type} (R : Sensor B O)

/-- A controlled experiment starts at `none`; doing `i` leads to the latent
outcome `some i`. The instrument reports just `R.read i` there. -/
def world : WorldModelSite B (Option O) where
  State := Option B
  obs := Option.map R.read
  step s i t := s = none ∧ t = some i

def chart (i : B) := arc none i (some (R.read i))

theorem branch_trial (i : B) : R.world.Trial none i (some (R.read i)) :=
  ⟨none, some i, ⟨rfl, rfl⟩, rfl, rfl⟩

def inclusion (i : B) : R.chart i ⟶ R.world := arcIn (R.branch_trial i)

theorem terminal_read {i : B} {o : O} (h : (R.chart i).Sees (some o)) : R.read i = o := by
  obtain ⟨b, hb⟩ := h
  cases b
  · cases (show (none : Option O) = some o from hb)
  · exact Option.some.inj hb

def terminal {i : B} {o : O} (h : R.read i = o) : point (some o) ⟶ R.chart i :=
  pointIn ⟨true, congrArg some h⟩

variable [Nonempty B]

def atlas : Atlas R.world B where
  U := R.chart
  π := R.inclusion
  covers := by
    rw [covering_iff]
    constructor
    · rintro _ ⟨s, rfl⟩
      cases s with
      | none => exact ⟨Classical.arbitrary B, false, rfl⟩
      | some i => exact ⟨i, true, rfl⟩
    · rintro _ i _ ⟨s, t, ⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨i, arc_trial _ _ _⟩

variable [Group G]

def target (p : B → G) : Latent R.world G where
  value := fun s => Option.elim s 1 p
  pin s := s = none
  reaches t := by
    refine ⟨none, rfl, ?_⟩
    cases t with
    | none => exact .refl _
    | some i => exact .rel _ _ ⟨i, rfl, rfl⟩

def color (g : G) : Option O → G
  | none => 1
  | some _ => g

/-- Branches have canonical local solutions, including when the global target
fails to be observable. -/
def frame (p : B → G) : (R.target p).Frames R.atlas := by
  intro i
  refine ⟨fun x => color (p i) x.val, ?_, ?_⟩
  · rintro ⟨x, hx⟩ s (hs : s = none) (he : R.world.obs s = x)
    subst s; subst x; rfl
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ a ⟨u, v, ⟨rfl, eq, rfl⟩, rfl, rfl⟩
    subst a
    refine ⟨R.branch_trial i, ?_⟩
    rintro s t ⟨rfl, rfl⟩ _ _
    change (1 : G) * (1⁻¹ * p i) = p i
    rw [inv_one, one_mul, one_mul]

/-- All targets on this instrument have definitionally the same coefficients. -/
abbrev coeff (G : Type) [Group G] := (R.target (1 : B → G)).gauges
abbrev Cocycle (G : Type) [Group G] := OneCocycle (R.coeff G) R.chart
abbrev Classes (G : Type) [Group G] := H1 (R.coeff G) R.chart

def twist (p : B → G) : R.Cocycle G := (R.target p).transition R.atlas (R.frame p)

def realize (p : B → G) : R.Classes G := (R.twist p).class

theorem realizes_iff (p : B → G) :
    UniquelyTranslatableAcrossModels (R.target p) ↔ R.realize p = 1 :=
  (R.target p).translation_iff_H1 R.atlas (R.frame p)

section
omit [Nonempty B]

/-- Each branch is connected to the pin, so its zero-cochain component is forced. -/
theorem rigid (c : ZeroCochain (R.coeff G) R.chart) (i : B) : c i = 1 := by
  apply Subtype.ext
  funext x
  let u := (R.chart i).view false
  let v := (R.chart i).view true
  have hu : (c i).val u = 1 := (c i).property.1 u none rfl rfl
  have hv : (c i).val u = (c i).val v := (c i).property.2 u v i (arc_trial _ _ _)
  obtain ⟨x, b, rfl⟩ := x
  cases b
  · exact hu
  · exact hv.symm.trans hu

/-- Gauge equivalence here forces equality on every test model. -/
theorem same_eval {γ δ : R.Cocycle G} (e : γ.IsCohomologous δ)
    (i j : B) {T : WorldModelSite B (Option O)} (a : T ⟶ R.chart i) (b : T ⟶ R.chart j) :
    γ.ev i j a b = δ.ev i j a b := by
  obtain ⟨c, h⟩ := e
  have q := h i j a b
  rwa [R.rigid c i, R.rigid c j, map_one, map_one, one_mul, mul_one] at q

/-- Evaluate at a shared terminal vertex. -/
def atOutcome (γ : R.Cocycle G) (o : O) (i j : B) (hi : R.read i = o) (hj : R.read j = o) : G :=
  (γ.ev i j (R.terminal hi) (R.terminal hj)).val ((point (some o)).view ())

def extract (γ : R.Cocycle G) (i : B) : G :=
  R.atOutcome γ (R.read i) i (R.rep (R.read i)) rfl (R.section_read _)

theorem extract_at (γ : R.Cocycle G) (i : B) (o : O) (h : R.read i = o) :
    R.extract γ i = R.atOutcome γ o i (R.rep o) h (R.section_read o) := by subst o; rfl

theorem extract_normal (γ : R.Cocycle G) (o : O) : R.extract γ (R.rep o) = 1 := by
  rw [R.extract_at γ _ o (R.section_read o), atOutcome, OneCocycle.ev_refl]
  rfl

theorem extract_ratio (γ : R.Cocycle G) (o : O) (i j : B) (hi : R.read i = o) (hj : R.read j = o) :
    R.extract γ i * (R.extract γ j)⁻¹ = R.atOutcome γ o i j hi hj := by
  rw [R.extract_at γ i o hi, R.extract_at γ j o hj, mul_inv_eq_iff_eq_mul]
  exact (congrArg (fun z : (R.target (1 : B → G)).gauge (point (some o)) =>
      z.val ((point (some o)).view ()))
    (γ.ev_trans i j (R.rep o) (R.terminal hi) (R.terminal hj) (R.terminal (R.section_read o)))).symm

end

/-- Point and arc tests suffice to reconstruct the cocycle on *all* common
refinements, not just a selected set of overlaps. -/
theorem reconstruct (γ : R.Cocycle G) : R.realize (R.extract γ) = γ.class := by
  apply OneCocycle.IsCohomologous.class_eq
  refine ⟨1, ?_⟩
  intro i j T a b
  rw [Cochain₀.one_apply, Cochain₀.one_apply, map_one, map_one, one_mul, mul_one]
  apply Subtype.ext
  funext x
  change color (R.extract γ i) x.val * (color (R.extract γ j) x.val)⁻¹ = (γ.ev i j a b).val x
  obtain ⟨x, hx⟩ := x
  cases x with
  | none =>
    exact (mul_inv_cancel (1 : G)).trans ((γ.ev i j a b).property.1 ⟨none, hx⟩ none rfl rfl).symm
  | some o =>
    have hi := R.terminal_read ((leOfHom a).sees hx)
    have hj := R.terminal_read ((leOfHom b).sees hx)
    exact (R.extract_ratio γ o i j hi hj).trans
      (congrArg (fun z : (R.target (1 : B → G)).gauge (point (some o)) =>
        z.val ((point (some o)).view ())) (γ.ev_precomp i j (pointIn hx) a b)).symm

/-- One free group element per non-representative branch. -/
abbrev Coordinates (G : Type) [One G] := {p : B → G // ∀ o, p (R.rep o) = 1}

def coordinates {G : Type} [Group G] : R.Classes G → R.Coordinates G :=
  Quot.lift (fun γ => ⟨R.extract γ, R.extract_normal γ⟩) (by
    intro γ δ h
    apply Subtype.ext
    funext i
    change R.extract γ i = R.extract δ i
    unfold extract atOutcome
    rw [R.same_eval h])

theorem coordinates_realize (p : B → G) (i : B) :
    (R.coordinates (R.realize p)).val i = p i * (p (R.rep (R.read i)))⁻¹ := rfl

/-- Full pointed-set computation, with inverse given by actual latent predicates. -/
def classification (G : Type) [Group G] : R.Classes G ≃ R.Coordinates G where
  toFun := R.coordinates
  invFun p := R.realize p.val
  left_inv c := Quot.inductionOn c fun γ => R.reconstruct γ
  right_inv p := by
    apply Subtype.ext
    funext i
    rw [R.coordinates_realize p.val i, p.property, inv_one, mul_one]

omit [Nonempty B] in
theorem neutral (i : B) : (R.coordinates (1 : R.Classes G)).val i = 1 := rfl

theorem realizes_all (c : R.Classes G) : ∃ p : B → G, R.realize p = c :=
  ⟨(R.coordinates c).val, (R.classification G).left_inv c⟩

theorem trivial_iff (p : B → G) :
    R.realize p = 1 ↔ ∀ i j, R.read i = R.read j → p i = p j := by
  constructor
  · intro h i j e
    have hp (k : B) : p k = p (R.rep (R.read k)) := by
      apply mul_inv_eq_one.mp
      rw [← R.coordinates_realize p k, h, R.neutral]
    exact (hp i).trans ((congrArg (fun o => p (R.rep o)) e).trans (hp j).symm)
  · intro h
    apply (R.classification G).injective
    apply Subtype.ext
    funext i
    change (R.coordinates (R.realize p)).val i = (R.coordinates (1 : R.Classes G)).val i
    rw [R.coordinates_realize, R.neutral]
    exact mul_inv_eq_one.mpr (h i _ (R.section_read _).symm)

end Sensor
end Grounding
