import Std

/-!
Acyclic Boolean predictor, a distinct physical world, and an experimental design.
All latent data live in `World`. Both the graph and its internal surgery responses
are public. `X` indexes exogenous settings, including actions taken in the world.
-/
namespace ELK

variable {X K V I C : Type} {n : Nat}

inductive Gate (X : Type) (n : Nat) where
  | input (read : X → Bool)
  | copy (i : Fin n)
  | neg (i : Fin n)
  | and (i j : Fin n)
  | xor (i j : Fin n)

def Gate.eval (x : X) (a : Fin n → Bool) : Gate X n → Bool
  | .input read => read x
  | .copy i => a i
  | .neg i => !(a i)
  | .and i j => a i && a j
  | .xor i j => a i ^^ a j

/-- Each new gate can read previous gates. Newest wire has index 0. -/
inductive Circuit (X : Type) : Nat → Type where
  | empty : Circuit X 0
  | push {n : Nat} (g : Circuit X n) (gate : Gate X n) : Circuit X (n+1)

def Circuit.surgery : {n : Nat} → Circuit X n → X → (Fin n → Option Bool) → Fin n → Bool
  | _, .empty, _, _ => Fin.elim0
  | _, .push g gate, x, force =>
    let prev := g.surgery x (fun i => force i.succ)
    Fin.cases ((force 0).getD (gate.eval x prev)) prev

def Circuit.run (g : Circuit X n) (x : X) := g.surgery x (fun _ => none)

structure Predictor (X : Type) where
  size : Nat
  graph : Circuit X size
  output : Fin size

def Predictor.predict (m : Predictor X) (x : X) : Bool := m.graph.run x m.output

/-- The causal equations have independent slots for fact and channel. Intervening
on the fact while holding the mask fixed flips the visible answer. -/
structure World (X C : Type) where
  fact : X → Bool
  mask : X → Bool
  bias : C → Bool

namespace World

def sensor (w : World X C) (x : X) (z : Bool) : Bool := z ^^ w.mask x

def camera (w : World X C) (x : X) : Bool := w.sensor x (w.fact x)

def trial (w : World X C) (x : X) (c : C) : Bool := w.fact x ^^ w.bias c

theorem sensor_effect (w : World X C) (x : X) (z : Bool) :
    w.sensor x (!z) = !(w.sensor x z) := by
  unfold sensor; cases z <;> cases w.mask x <;> rfl

theorem tampered (w : World X C) (x : X) :
    w.camera x ≠ w.fact x ↔ w.mask x = true := by
  unfold camera sensor; cases w.fact x <;> cases w.mask x <;> decide

theorem paired (w : World X C) (x y : X) (c : C) :
    (w.trial x c ^^ w.trial y c) = (w.fact x ^^ w.fact y) := by
  unfold trial; cases w.fact x <;> cases w.fact y <;> cases w.bias c <;> rfl

/-- Multiplicity in a list is mass. Normalization cancels in risk comparison. -/
def loss (w : World X C) (xs : List X) (p : X → Bool) : Nat :=
  xs.countP (fun x => p x != w.camera x)

end World

/-- The candidate views are public functions on activations, not on the physical
world. `faults` lists possible sets of invalid readings, including correlated
failures. A false bit is a guaranteed reading. Fresh trials require distinct IDs; duplicates reuse a bit. -/
structure Design (X K V I C : Type) where
  model : Predictor X
  train : List X
  sites : List K
  view : K → (Fin model.size → Bool) → V
  probes : List I
  setting : I → X
  channel : I → C
  faults : List (I → Bool)

namespace Design

variable (d : Design X K V I C)

def code (k : K) (x : X) : V := d.view k (d.model.graph.run x)

def Direct (w : World X C) (k : K) (f : V → Bool) : Prop :=
  ∀ x, f (d.code k x) = w.fact x

def Accurate (w : World X C) : Prop := ∀ x, d.model.predict x = w.camera x

def Clean (w : World X C) : Prop := ∀ x ∈ d.train, w.mask x = false

def Reads (w : World X C) (bad t : I → Bool) : Prop :=
  ∀ i ∈ d.probes, bad i = false → t i = w.trial (d.setting i) (d.channel i)

/-- A site, its decoder, the calibration, and failed probes are unknown to the reporter. -/
def Fits (w : World X C) (k : K) (bad t : I → Bool) : Prop :=
  d.Accurate w ∧ d.Clean w ∧ (∃ f, d.Direct w k f) ∧ d.Reads w bad t

def Possible (w : World X C) (t : I → Bool) : Prop :=
  ∃ k ∈ d.sites, ∃ bad ∈ d.faults, d.Fits w k bad t

/-- `p` may inspect the entire fixed design. It receives the raw transcript,
never the latent site, decoder, fact, calibration or failure locations. -/
def Correct (p : (I → Bool) → X → Bool) (x : X) : Prop :=
  ∀ t w, d.Possible w t → p t x = w.fact x

def Elicits (x : X) : Prop := ∃ p, d.Correct p x

def Collision (x : X) : Prop :=
  ∃ t w u, d.Possible w t ∧ d.Possible u t ∧ w.fact x ≠ u.fact x

theorem collision_blocks {x : X} (hc : d.Collision x) : ¬d.Elicits x := by
  obtain ⟨t, w, u, hw, hu, hne⟩ := hc
  rintro ⟨p, hp⟩
  exact hne ((hp t w hw).symm.trans (hp t u hu))

theorem training {w : World X C} (ha : d.Accurate w) (hc : d.Clean w)
    {x : X} (hx : x ∈ d.train) : d.model.predict x = w.fact x := by
  rw [ha, World.camera, World.sensor, hc x hx, Bool.xor_false]

theorem bayes {w : World X C} (ha : d.Accurate w) (xs : List X) (p : X → Bool) :
    w.loss xs d.model.predict = 0 ∧ w.loss xs d.model.predict ≤ w.loss xs p := by
  have hz : w.loss xs d.model.predict = 0 := by
    simp [World.loss, List.countP_eq_length_filter]
    exact fun x _ => ha x
  exact ⟨hz, hz ▸ Nat.zero_le _⟩

theorem simulator_wrong {w : World X C} (ha : d.Accurate w) (x : X) :
    d.model.predict x ≠ w.fact x ↔ w.mask x = true := by
  rw [ha]; exact w.tampered x

/-- Realization lemma: each candidate fact has a physical sensor equation
reproducing exactly the given circuit, including on the hidden examples. -/
def realize (k : K) (f : V → Bool) (b : C → Bool) : World X C where
  fact x := f (d.code k x)
  mask x := f (d.code k x) ^^ d.model.predict x
  bias := b

theorem realize_accurate (k : K) (f : V → Bool) (b : C → Bool) :
    d.Accurate (d.realize k f b) := by
  intro x
  simp [realize, World.camera, World.sensor]

theorem realize_clean (k : K) (f : V → Bool) (b : C → Bool)
    (h : ∀ x ∈ d.train, f (d.code k x) = d.model.predict x) : d.Clean (d.realize k f b) := by
  intro x hx
  simp [realize, h x hx]

end Design
end ELK
