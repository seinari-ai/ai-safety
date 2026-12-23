import MultiAgent.Machine
import Mathlib.Data.Finset.Lattice.Fold

/-! The implementation/obstruction duality. It is parametric in **any** test
of the target and the subbook posted by the changing programs. -/

namespace MultiAgent
open Machine
variable {N : ℕ} {G : EmbeddedGame N}

def changed (p q : Codes G) : Group N := Finset.univ.filter fun i => q i ≠ p i

@[simp] theorem mem_changed (p q : Codes G) (i : Fin N) : i ∈ changed p q ↔ q i ≠ p i := by
  simp [changed]

@[simp] theorem no_change (p q : Codes G) : changed p q = ∅ ↔ q = p := by
  simp [Finset.ext_iff, funext_iff]

def normal (z : G.Book) : G.Play := fun i => z i none

/-- Fill the rows controlled by S with a contingent book. Other rows are
frozen to their ordinary actions. -/
def splice (S : Group N) (z : G.Book) (b : G.Play) : G.Book :=
  fun i k => if i ∈ S then z i k else b i

def traceBook (S : Group N) (z : G.Book) : G.Book := splice S z (normal z)

abbrev Test (G : EmbeddedGame N) := G.Play → Group N → G.Book → Prop

def Enforces (O : ReflectiveOracle) (p : Codes G) (P : Test G) : Prop :=
  ∀ q : Codes G, changed p q ≠ ∅ →
    P (play p O) (changed p q) (traceBook (changed p q) (book q O))

def Defensible (P : Test G) (x : G.Play) : Prop :=
  ∀ S : Group N, S ≠ ∅ → ∃ b : G.Play, ∀ z : G.Book, P x S (splice S z b)

namespace Compiler

def sensor (r : ℕ) (f : Fin N → (G.Slot → Bool) → G.Plan) : Source G :=
  ⟨r, .emit (.react (fun _ => .sense) f)⟩

def readings (p : Codes G) (i : Fin N) (x : G.Play) (s : G.Slot) : Bool :=
  match s.2 with
  | none => decide (p s.1 = p i)
  | some a => decide (x s.1 = a)

theorem sensor_enact (O : ReflectiveOracle) (p : Codes G) (x : G.Play) (i : Fin N) {r : ℕ}
    {f : Fin N → (G.Slot → Bool) → G.Plan} (h : p i = sensor r f) :
    enact p O x i = f i (readings p i x) := by
  have he : compiled p i = .react (fun _ => .sense) f := by simp [compiled, h, sensor, Script.compile]
  simp only [enact, he]
  congr 1
  funext s
  rw [sense_correct _ _ _ _ _ (by simp [gate, he])]
  cases e : s.2 <;> simp [signal, he, readings, e]

theorem sensor_book (O : ReflectiveOracle) (p : Codes G) (i : Fin N) {r : ℕ}
    {f : Fin N → (G.Slot → Bool) → G.Plan} (h : p i = sensor r f) :
    book p O i = f i (readings p i (before p O r)) := by
  have hr : ranks p i = r := by simp [ranks, h, sensor]
  simp only [book, settle, hr, sensor_enact O p _ i h, before]

/-- Off-path entries of the response table are indexed by the entire set of
source changes, not by a designated first defector. -/
def guardCode (x : G.Play) (d : Group N → G.Play) : Source G :=
  sensor 0 fun i obs _ =>
    let S := Finset.univ.filter fun j => obs (j,none) = false
    if S = ∅ then x i else d S i

def install (x : G.Play) (d : Group N → G.Play) : Codes G := fun _ => guardCode x d

theorem guard_play (O : ReflectiveOracle) (x : G.Play) (d : Group N → G.Play)
    (q : Codes G) (i : Fin N) (hi : q i = guardCode x d) :
    play q O i = if changed (install x d) q = ∅ then x i else d (changed (install x d) q) i := by
  have hm : (Finset.univ.filter fun j => readings q i (before q O 0) (j,none) = false) =
      changed (install x d) q := by
    ext j
    simp [readings, hi, install]
  unfold play
  rw [sensor_book O q i hi]
  simp only [hm]

theorem installed_play (O : ReflectiveOracle) (x : G.Play) (d : Group N → G.Play) :
    play (install x d) O = x := by
  funext i
  rw [guard_play O x d _ i rfl, if_pos ((no_change ..).mpr rfl)]

theorem installed_trace (O : ReflectiveOracle) (x : G.Play) (d : Group N → G.Play)
    (q : Codes G) (hne : changed (install x d) q ≠ ∅) :
    traceBook (changed (install x d) q) (book q O) =
    splice (changed (install x d) q) (book q O) (d (changed (install x d) q)) := by
  funext i k
  by_cases hi : i ∈ changed (install x d) q
  · simp [traceBook, splice, hi]
  have he := not_not.mp (mt (mem_changed ..).mpr hi)
  have h := guard_play O x d q i he
  rw [if_neg hne] at h
  simpa only [traceBook, splice, if_neg hi, normal, play] using h

theorem implement (O : ReflectiveOracle) (P : Test G) (x : G.Play) (d : Group N → G.Play)
    (h : ∀ S : Group N, S ≠ ∅ → ∀ z : G.Book, P x S (splice S z (d S))) :
    play (install x d) O = x ∧ Enforces O (install x d) P := by
  refine ⟨installed_play .., ?_⟩
  intro q hq
  rw [installed_play, installed_trace O x d q hq]
  exact h _ hq _

/-- Total decoding, including malformed observation vectors. -/
def decode (v : G.Slot → Bool) : G.Play := fun i =>
  let s := Finset.univ.filter fun a => v (i,some a) = true
  if h : s.Nonempty then s.min' h else 0

theorem decode_readings (p : Codes G) (i : Fin N) (x : G.Play) :
    decode (readings p i x) = x := by
  funext j
  have he : (Finset.univ.filter fun a => readings p i x (j,some a) = true) = {x j} := by
    ext a
    simp [readings, eq_comm]
  simp [decode, he]

abbrev Policy (G : EmbeddedGame N) := G.Play → G.Book

def later (p : Codes G) := Finset.univ.sup (fun i => (p i).rank) + 1

theorem rank_lt (p : Codes G) (i : Fin N) : (p i).rank < later p :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (p j).rank) (Finset.mem_univ i))

def respond (r : ℕ) (f : Policy G) : Source G := sensor r fun i v => f (decode v) i

def replace (p : Codes G) (S : Group N) (c : Source G) : Codes G :=
  fun i => if i ∈ S then c else p i

def attack (f : Policy G) (S : Group N) (p : Codes G) := replace p S (respond (later p) f)

theorem changed_attack (f : Policy G) (S : Group N) (p : Codes G) :
    changed p (attack f S p) = S := by
  ext i
  have h : respond (later p) f ≠ p i := fun e => (rank_lt p i).ne' (congrArg Source.rank e)
  by_cases hi : i ∈ S <;> simp [attack, replace, hi, h]

/-- The deviants need not predict how the incumbents will react to their
source. Incumbents can test finitely many literal sources, not parse a table. -/
theorem attack_trace (O : ReflectiveOracle) (f : Policy G) (S : Group N) (p : Codes G) :
    ∃ b : G.Play, traceBook S (book (attack f S p) O) = splice S (f b) b := by
  let q := attack f S p
  let b := before q O (later p)
  refine ⟨b, ?_⟩
  funext i k
  by_cases hi : i ∈ S
  · have h : q i = respond (later p) f := if_pos hi
    have he : book q O i = f b i := by
      rw [sensor_book O q i h]
      simp only [decode_readings, b]
    simp only [traceBook, splice, if_pos hi]
    exact congrFun he k
  · have h : q i = p i := if_neg hi
    have hlt : (q i).rank < later p := by rw [h]; exact rank_lt ..
    simp only [traceBook, splice, if_neg hi]
    exact (earlier q O i _ hlt).symm

end Compiler

open Compiler

/-- One contingent response table, independent of the oracle and the
incumbents, defeats *every* implementation of the failed target. -/
theorem universal_obstruction {P : Test G} {x : G.Play} (h : ¬Defensible P x) :
    ∃ S : Group N, S ≠ ∅ ∧ ∃ f : Policy G, ∀ (O : ReflectiveOracle) (p : Codes G),
      changed p (attack f S p) = S ∧ ¬P x S (traceBook S (book (attack f S p) O)) := by
  unfold Defensible at h
  push Not at h
  obtain ⟨S, hS, h⟩ := h
  choose f hf using h
  refine ⟨S, hS.ne_empty, f, fun O p => ⟨changed_attack .., ?_⟩⟩
  obtain ⟨b, he⟩ := attack_trace O f S p
  rw [he]
  exact hf b

theorem necessary {O : ReflectiveOracle} {p : Codes G} {P : Test G}
    (h : Enforces O p P) : Defensible P (play p O) := by
  by_contra hn
  obtain ⟨S, hs, f, hf⟩ := universal_obstruction hn
  obtain ⟨e, hb⟩ := hf O p
  apply hb
  have ht := h (attack f S p) (by rw [e]; exact hs)
  rwa [e] at ht

theorem responses {P : Test G} {x : G.Play} (h : Defensible P x) :
    ∃ d : Group N → G.Play, ∀ S, S ≠ ∅ → ∀ z, P x S (splice S z (d S)) := by
  classical
  have hr : ∀ S : Group N, ∃ b : G.Play, S ≠ ∅ → ∀ z : G.Book, P x S (splice S z b) := by
    intro S
    by_cases hs : S = ∅
    · exact ⟨x, fun hn => (hn hs).elim⟩
    obtain ⟨b, hb⟩ := h S hs
    exact ⟨b, fun _ => hb⟩
  choose d hd using hr
  exact ⟨d,hd⟩

theorem uniform_implementation {P : Test G} {x : G.Play} (h : Defensible P x) :
    ∃ p : Codes G, ∀ O : ReflectiveOracle, play p O = x ∧ Enforces O p P := by
  obtain ⟨d, hd⟩ := responses h
  exact ⟨install x d, fun O => implement O P x d hd⟩

/-- Elimination of all program and oracle quantifiers. -/
theorem enforcement_iff (P : Test G) (x : G.Play) (O : ReflectiveOracle) :
    (∃ p : Codes G, play p O = x ∧ Enforces O p P) ↔ Defensible P x := by
  constructor
  · rintro ⟨p, rfl, hp⟩
    exact necessary hp
  · intro h
    obtain ⟨p, hp⟩ := uniform_implementation h
    exact ⟨p, hp O⟩

end MultiAgent
