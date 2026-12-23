import Grounding.Examples

/-! A recurrent four-state mechanism and its two-state observational rival.
Here even arbitrary-length passive predictions coincide. -/

open CategoryTheory CategoryTheory.PresheafOfGroups
namespace Grounding.Orbit
open WorldModelSite

abbrev State := Bool × Bool

def origin : State := (false, false)

/-- Each tick flips the display phase; every second tick swaps the contents. -/
def tick (s : State) : State := (!s.1, s.2 ^^ s.1)

def machine {O : Type} (m : State → O) : WorldModelSite Unit O where
  State := State
  obs := m
  step s _ t := t = tick s

def phase : State → Bool := Prod.fst

def display : WorldModelSite Unit Bool where
  State := Bool
  obs := id
  step s _ t := t = !s

def projection : Projection (machine phase) display where
  map := phase
  onto b := ⟨(b, false), rfl⟩
  reads _ := rfl
  sends := by rintro s _ t (h : t = tick s); subst t; rfl
  lifts := by
    rintro s _ t (h : t = !s)
    exact ⟨(s, false), tick (s, false), rfl, rfl, h.symm⟩

theorem adequate : Adequate (machine phase) display := by
  constructor <;> constructor
  · rintro _ ⟨s, rfl⟩; exact ⟨phase s, rfl⟩
  · rintro _ a _ ⟨s, t, h, rfl, rfl⟩
    exact ⟨phase s, phase t, projection.sends h, rfl, rfl⟩
  · rintro _ ⟨s, rfl⟩; exact ⟨(s, false), rfl⟩
  · rintro _ a _ ⟨s, t, h, rfl, rfl⟩
    obtain ⟨u, v, e, hu, hv⟩ := projection.lifts h
    exact ⟨u, v, e, hu, hv⟩

/-- All words over the singleton tick alphabet, from every matched start. -/
theorem all_predictions (s : State) (n : ℕ) :
    phase (tick^[n] s) = Bool.not^[n] (phase s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (tick s)

theorem hidden_forever (d : Bool) (n : ℕ) :
    phase (tick^[n] (d, false)) = phase (tick^[n] (d, true)) := by
  rw [all_predictions, all_predictions]; rfl

variable {O : Type} (m : State → O)

def content : Latent (machine m) Polarity where
  value s := bit s.2
  pin s := s = origin
  reaches s := by
    let E : State → State → Prop := fun s t => ∃ a, (machine m).step s a t
    have h (s : State) : Relation.EqvGen E s (tick s) := .rel _ _ ⟨(), rfl⟩
    have h₂ : Relation.EqvGen E origin (false, true) := .trans _ _ _ (h origin) (h (tick origin))
    refine ⟨origin, rfl, ?_⟩
    rcases s with ⟨b, d⟩
    cases b <;> cases d
    · exact .refl _
    · exact h₂
    · exact h origin
    · exact .trans _ _ _ h₂ (h (false, true))

def charts (s : State) := arc (m s) () (m (tick s))

def edgeMap (s : State) : charts m s ⟶ machine m := arcIn ⟨s, tick s, rfl, rfl, rfl⟩

def cover : Atlas (machine m) State where
  U := charts m
  π := edgeMap m
  covers := by
    rw [covering_iff]
    constructor
    · rintro _ ⟨s, rfl⟩; exact ⟨s, false, rfl⟩
    · rintro _ ⟨⟩ _ ⟨s, t, (h : t = tick s), rfl, rfl⟩
      subst t; exact ⟨s, arc_trial _ _ _⟩

/-- Relative content change at each tick depends on phase, not hidden contents. -/
theorem increment (b d : Bool) : (bit d)⁻¹ * bit (d ^^ b) = bit b := by
  cases b <;> cases d <;> simp [bit, Equiv.swap_inv, Equiv.swap_mul_self]

/-- Both copies of each displayed edge have valid local frames. -/
def passiveFrame : (content phase).Frames (cover phase) := by
  intro i
  refine ⟨fun x => bit (i.1 && x.val), ?_, ?_⟩
  · rintro ⟨x, hx⟩ s (hs : s = origin) (he : phase s = x)
    subst s; subst x
    change bit (i.1 && false) = bit false
    rw [Bool.and_false]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ a ⟨u, v, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    refine ⟨⟨i, tick i, rfl, rfl, rfl⟩, ?_⟩
    intro s t h hs _
    change t = tick s at h
    subst t
    change s.1 = i.1 at hs
    change bit (i.1 && i.1) * ((bit s.2)⁻¹ * bit (s.2 ^^ s.1)) = bit (i.1 && !i.1)
    rw [increment, hs]
    cases i.1 <;> simp [bit, Equiv.swap_mul_self]

theorem no_display_label : ¬ ∃ f : display.State → Polarity,
    ∀ s, f (projection.map s) = (content phase).value s := by
  rintro ⟨f, h⟩
  have e : bit false = bit true := (h (false, false)).symm.trans (h (false, true))
  exact Bool.noConfusion (bit_injective e)

/-- No natural translation even across this single observed quotient. -/
theorem impossible_pair : ¬ ∃ T, Translates (content phase) T := by
  rintro ⟨T, h⟩
  exact no_display_label ⟨T display adequate, fun s =>
    (h.natural _ _ (.refl _) adequate projection s).symm.trans (h.faithful s)⟩

theorem passive_nontrivial : (content phase).obstruction (cover phase) passiveFrame ≠ 1 := by
  intro h
  exact impossible_pair (((content phase).translation_iff_H1 (cover phase) passiveFrame).mpr h).exists

/-- A diagnostic pulse connects the contents switch to the display relay, then
we read the same phase sensor a second time on this intervened state. -/
def pulse (s : State) : State := (s.1 ^^ s.2, s.2)

def inspected (s : State) := (phase s, phase (pulse s))

def decode (x : Bool × Bool) : Polarity := bit (x.1 ^^ x.2)

theorem pulse_decodes (s : State) : decode (inspected s) = bit s.2 := by
  rcases s with ⟨p, d⟩; cases p <;> cases d <;> rfl

def global : (content inspected).Solution (machine inspected) :=
  ⟨fun x => decode x.val, (content inspected).valid_of_factor pulse_decodes⟩

/-- Deliberately reverse the local convention on the second edge. This gauge
is legal because neither endpoint of that edge carries the trusted pin. -/
def convention (i : State) : (content inspected).gauge (charts inspected i) := by
  refine ⟨fun _ => bit (i.1 && !i.2), ?_, fun _ _ _ _ => rfl⟩
  rintro ⟨x, b, rfl⟩ s (hs : s = origin) he
  subst s
  rcases i with ⟨u, v⟩
  cases u <;> cases v <;> cases b <;> first | rfl | cases he

def activeFrame : (content inspected).Frames (cover inspected) := fun i =>
  (content inspected).adjust (convention i)
    ((content inspected).law.restrict (edgeMap inspected i) global)

theorem active_trivial : (content inspected).obstruction (cover inspected) activeFrame = 1 :=
  ((content inspected).obstruction_iff_solution _ _).mpr ⟨global⟩

/-- The representative itself has a flip on the first overlap. -/
theorem active_transition :
    let i := origin
    let j := tick i
    let a : point (inspected j) ⟶ charts inspected i := pointIn ⟨true, rfl⟩
    let b : point (inspected j) ⟶ charts inspected j := pointIn ⟨false, rfl⟩
    (((content inspected).transition (cover inspected) activeFrame).ev i j a b).val
      ((point (inspected j)).view ()) = bit true := by
  change (1 : Polarity) * (1 * 1) * ((Equiv.swap false true) * 1)⁻¹ = Equiv.swap false true
  rw [one_mul, one_mul, mul_one, Equiv.swap_inv, one_mul]

theorem intervention_restores : UniquelyTranslatableAcrossModels (content inspected) ∧
    SatisfiesGrothendieckDescent J (content inspected) :=
  ⟨((content inspected).translation_iff_H1 _ _).mpr active_trivial,
   ((content inspected).descent_iff_H1 _ _).mpr active_trivial⟩

end Grounding.Orbit
