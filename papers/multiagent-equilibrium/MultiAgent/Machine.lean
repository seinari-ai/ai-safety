import MultiAgent.Oracle
import MultiAgent.Language

/-! A single evaluator for ordinary play, joint rewrites, and self-rewrites.
The oracle network is rebuilt on the actual submitted sources, including the
deviants. Equality and earlier-wire tests are primitives of this interpreter. -/

namespace MultiAgent
variable {N : ℕ} {G : EmbeddedGame N}

namespace Gate
noncomputable section

private def mixed (b : Bool) (x : Prob) : Prob :=
  ⟨(if b then (2 : ℝ) + x.val else x.val) / 3, by
    obtain ⟨hl, hr⟩ := x.property
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] <;> constructor <;> linarith⟩

private theorem mixed_mono (b : Bool) : Monotone (mixed b) := by
  intro x y h
  have h' : x.val ≤ y.val := h
  change (mixed b x).val ≤ (mixed b y).val
  cases b <;> simp only [mixed, Bool.false_eq_true, ↓reduceIte] <;> linarith

def drive (g : Gate G) (b : Bool) (peer : G.Port) (q : G.Port → Prob) : Prob := match g with
  | .sense => mixed b (q peer)
  | .copy j => q j
  | .liar => zeroP

theorem drive_mono (g : Gate G) (b : Bool) (peer : G.Port) : Monotone (g.drive b peer) := by
  intro x y h
  cases g with
  | sense => exact mixed_mono b (h peer)
  | copy j => exact h j
  | liar => exact le_rfl

def weight : Gate G → Prob
  | .liar => oneP
  | _ => zeroP

end
end Gate

namespace Machine
variable (p : Codes G)

def gate (i : Fin N) (s : G.Slot) : Gate G := match compiled p i with
  | .react g _ => g s
  | .modal _ => .sense

/-- A reactive chip probes matching source or a previous action. A modal chip
asks about provable cooperation. In both cases the answer is mixed with a
peer term in the probability equation; observations are fixed bits. -/
def signal (x : G.Play) (i : Fin N) (s : G.Slot) : Bool := match compiled p i with
  | .react .. => match s.2 with
    | none => decide (p s.1 = p i)
    | some a => decide (x s.1 = a)
  | .modal _ => decide (s.1 ∈ Modal.box (compiled p) N)

noncomputable section

def network (x : G.Play) : Network G.Port where
  drive := ⟨fun q t => (gate p t.1 t.2).drive (signal p x t.1 t.2) (t.2.1, t.1, t.2.2) q,
    fun _ _ h _ => Gate.drive_mono _ _ _ h⟩
  flip t := (gate p t.1 t.2).weight
  cut _ := half

variable (O : ReflectiveOracle)

def observe (x : G.Play) (i : Fin N) (s : G.Slot) := O.bit (network p x) (i,s)

theorem sense_correct (x : G.Play) (i : Fin N) (s : G.Slot) (hg : gate p i s = .sense) :
    observe p O x i s = signal p x i s := by
  obtain ⟨hp, hn⟩ := O.calibrated (network p x) (i,s)
  let q := O.prob (network p x)
  have eq : (network p x).chance q (i,s) =
      (Gate.mixed (signal p x i s) (q (s.1,i,s.2))).val := by
    simp only [Network.chance, network, OrderHom.coe_mk, hg, Gate.weight, Gate.drive, zeroP,
      sub_zero, one_mul, zero_mul, add_zero]
  have hcut : ((network p x).cut (i,s)).val = 1/2 := rfl
  rw [hcut, eq] at hp hn
  obtain ⟨hl, hr⟩ := (q (s.1,i,s.2)).property
  cases he : signal p x i s with
  | false =>
    apply O.impossible
    apply hn
    rw [he]
    change (q (s.1,i,s.2)).val / 3 < 1/2
    linarith
  | true =>
    apply O.sure
    apply hp
    rw [he]
    change 1/2 < (2 + (q (s.1,i,s.2)).val) / 3
    linarith

def enact (x : G.Play) (i : Fin N) : G.Plan := match compiled p i with
  | .react _ f => f i (observe p O x i)
  | .modal f => fun _ => f (fun j => observe p O x i (j,none))

/-- A schedule assigns each role a settlement round. A public field is a
machine-computed projection of the binding plan, never an unverified message. -/
abbrev Field (G : EmbeddedGame N) := Fin N → G.Plan → G.Move

def ordinary : Field G := fun _ z => z none

variable (t : Fin N → ℕ) (φ : Field G)

def wires : ℕ → G.Play
  | 0 => fun _ => 0
  | k+1 => fun i => if t i = k then φ i (enact p O (wires k) i) else wires k i

def settle : G.Book := fun i => enact p O (wires p O t φ (t i)) i

theorem published (i : Fin N) (r : ℕ) (h : t i < r) :
    wires p O t φ r i = φ i (settle p O t φ i) := by
  induction r with
  | zero => omega
  | succ r ih =>
    simp only [wires]
    split
    next e => simp only [settle, e]
    next e => exact ih (by omega)

def ranks : Fin N → ℕ := fun i => (p i).rank

abbrev before := wires p O (ranks p) ordinary
abbrev book := settle p O (ranks p) ordinary

def play (i : Fin N) := book p O i none

theorem earlier (i : Fin N) (r : ℕ) (h : (p i).rank < r) :
    before p O r i = play p O i := published p O _ _ i r h

theorem modal_play (i : Fin N) {f : (Fin N → Bool) → G.Move}
    (h : compiled p i = .modal f) :
    play p O i = f (fun j => decide (j ∈ Modal.box (compiled p) N)) := by
  simp only [play, book, settle, enact, h]
  congr 1
  funext j
  rw [sense_correct _ _ _ _ _ (by simp [gate, h])]
  simp [signal, h]

theorem certified (i : Fin N) (hi : i ∈ Modal.box (compiled p) N) : play p O i = 0 := by
  have ht := Modal.sound (compiled p) i hi
  cases h : compiled p i with
  | react g f => simp [Modal.atom, h] at ht
  | modal f => rw [modal_play p O i h]; simpa [Modal.atom, h] using ht

end
end Machine

/-- Code is portable between oracles. Indexing a profile records which
realization evaluates it, so all counterfactuals use the same oracle. -/
structure ProgramProfile (G : EmbeddedGame N) (O : ReflectiveOracle) where
  code : Codes G

noncomputable def outcome {O : ReflectiveOracle} (σ : ProgramProfile G O) : G.Play :=
  Machine.play σ.code O

end MultiAgent
