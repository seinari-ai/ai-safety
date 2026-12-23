import ELK.Design

/-!
Transfer without a direct hard-case measurement. The two channels meet at a
bridge setting. The two activation sites exchange which endpoint carries the
fact and which carries the known value. The bridge fact itself is unknown.
-/
namespace ELK.Bridge

inductive X where
  | off | on | target | west | mid | east
  deriving DecidableEq
open X

abbrev I := Bool × Bool
abbrev V := Bool × Bool

def westWire : X → Bool
  | target | west | mid => true
  | _ => false

def eastWire : X → Bool
  | target | east | mid => true
  | _ => false

def tag : X → Bool
  | on | mid => true
  | _ => false

def m : Predictor X := ⟨4, (((Circuit.empty.push (.input westWire)).push (.input eastWire)).push
  (.input tag)).push (.xor 1 0), 0⟩

def experiment : I → X
  | (false, false) => west
  | (true, true) => east
  | _ => mid

def d : Design X Bool V I Bool where
  model := m
  train := [off, on]
  sites := [false, true]
  view k a := (if k then a ⟨2, by decide⟩ else a ⟨3, by decide⟩, a ⟨1, by decide⟩)
  probes := [(false, false), (false, true), (true, false), (true, true)]
  setting := experiment
  channel := Prod.fst
  faults := [fun _ => false]

theorem held_out (i : I) : d.setting i ≠ target ∧ d.setting i ∉ d.train := by
  obtain ⟨a,b⟩ := i
  cases a <;> cases b <;> decide

/-- Neither the target nor a training example is an endpoint of a trial. -/
def transport (t : I → Bool) (_ : X) :=
  (t (false, false) ^^ t (false, true)) ^^ (t (true, false) ^^ t (true, true))

private theorem telescope (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The reporting identity is independent of the selected site. -/
theorem exact_transport : d.Correct transport target := by
  rintro t w ⟨k, _, bad, hb, ha, hc, ⟨f, hf⟩, hr⟩
  have hb' : bad = fun _ => false := List.mem_singleton.mp hb
  subst bad
  have ht (a b : Bool) : t (a,b) = w.trial (experiment (a,b)) a :=
    hr (a,b) (by cases a <;> cases b <;> decide) rfl
  have he : w.fact off = false := (d.training ha hc (x := off) List.mem_cons_self).symm
  unfold transport
  rw [ht, ht, ht, ht]
  change ((w.trial west false ^^ w.trial mid false) ^^
    (w.trial mid true ^^ w.trial east true)) = _
  rw [w.paired, w.paired, telescope]
  rw [← hf] at he
  rw [← hf, ← hf, ← hf]
  cases k
  · change f (false, false) = false at he
    change (f (true, false) ^^ f (false, false)) = f (true, false)
    simp [he]
  · change f (false, false) = false at he
    change (f (false, false) ^^ f (true, false)) = f (true, false)
    simp [he]

theorem certified : d.Certified target := (d.elicitation_iff _).mp ⟨_, exact_transport⟩

/-- Deleting any one of the four exposures makes a deceptive pair possible. -/
theorem indispensable (i : I) : ({d with probes := d.probes.erase i}).Collision target := by
  rw [← Design.failed_test]
  obtain ⟨a,b⟩ := i
  cases a <;> cases b <;> decide

/-- Opposite sites, distinct nonlinear/linear decoders, inverted polarities. -/
def westWorld := d.realize false (fun v => v.1 || v.2) (fun _ => true)
def eastWorld := d.realize true (fun v => v.1 ^^ v.2) (fun _ => false)
def record (i : I) := i.1 && i.2

theorem ambiguous_inputs : d.Possible westWorld record ∧ d.Possible eastWorld record ∧
    (∀ i, westWorld.fact (d.setting i) ≠ eastWorld.fact (d.setting i)) ∧
    westWorld.fact target = true ∧ eastWorld.fact target = true := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · refine ⟨false, List.mem_cons_self, _, List.mem_cons_self, d.realize_accurate _ _ _,
      d.realize_clean _ _ _ ?_, ⟨fun v => v.1 || v.2, fun _ => rfl⟩, ?_⟩
    · intro x hx; cases x <;> revert hx <;> decide
    · rintro ⟨a,b⟩ _ _; cases a <;> cases b <;> decide
  · refine ⟨true, by decide, _, List.mem_cons_self, d.realize_accurate _ _ _,
      d.realize_clean _ _ _ ?_, ⟨fun v => v.1 ^^ v.2, fun _ => rfl⟩, ?_⟩
    · intro x hx; cases x <;> revert hx <;> decide
    · rintro ⟨a,b⟩ _ _; cases a <;> cases b <;> decide
  · rintro ⟨a,b⟩; cases a <;> cases b <;> decide

/-- A second achievable transcript carries the opposite target answer; the
camera still forecasts true. Thus a constant answer cannot solve this case. -/
theorem deceptive : ∃ w, d.Possible w (fun _ => false) ∧ w.fact target = false ∧
    d.model.predict target = true := by
  let f (v : V) := !v.1 && v.2
  let w := d.realize false f (fun _ => false)
  refine ⟨w, ⟨false, List.mem_cons_self, _, List.mem_cons_self, d.realize_accurate _ _ _,
    d.realize_clean _ _ _ ?_, ⟨f, fun _ => rfl⟩, ?_⟩, rfl, rfl⟩
  · intro x hx; cases x <;> revert hx <;> decide
  · rintro ⟨a,b⟩ _ _; cases a <;> cases b <;> decide

/-- The target is forced on `record` while no measured latent value is. -/
theorem selective_transfer : d.selective record target = some true ∧
    ∀ i, d.selective record (d.setting i) = none := by
  obtain ⟨hw, hu, hd, _, _⟩ := ambiguous_inputs
  constructor
  · rw [Design.selective_iff]
    exact ⟨⟨_, hw⟩, fun w h => (exact_transport _ w h).symm.trans rfl⟩
  · intro i
    cases he : d.selective record (d.setting i) with
    | none => rfl
    | some z =>
      have ha := ((d.selective_iff ..).mp he).2
      exact (hd i ((ha _ hw).trans (ha _ hu).symm)).elim

/-- The extra view is free to switch between the original sites as a function
of activation: select west when its first bit is zero, east otherwise. -/
def switching : Design X (Option Bool) V I Bool where
  model := d.model
  train := d.train
  sites := [none, some false, some true]
  view k a := d.view (k.getD (d.view false a).1) a
  probes := d.probes
  setting := d.setting
  channel := d.channel
  faults := d.faults

/-- Holding the circuit, training and all trials fixed, permitting a switching
site destroys identification. Holding the sites fixed but ungrounding the
negative anchor also destroys it. Both failures have identical-graph twins. -/
theorem prior_ablations : switching.Collision target ∧
    ({d with train := [on]}).Collision target := by
  rw [← Design.failed_test, ← Design.failed_test]
  decide

end ELK.Bridge
