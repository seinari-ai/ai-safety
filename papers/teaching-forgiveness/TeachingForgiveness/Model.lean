/-!
# Evolved FSM 4: Model, Synchronizing Word, and Operational Quotient

Formalizes Marc Harper's four-state Iterated Prisoner's Dilemma controller
(`Evolved FSM 4`), the protected `k`-forgiveness specification, reachability,
shortest synchronizing word (`CDCD`), absence of conserved state bits, and the
complete 8-bit operational quotient on fixed transitions.
-/

namespace TeachingForgiveness

/-- Binary move alphabet of the Iterated Prisoner's Dilemma: Cooperate or Defect. -/
inductive Move where
  | C
  | D
  deriving DecidableEq, Repr

/-- Deterministic Mealy machine over `{C, D}` with finite state space `Fin n`. -/
structure Mealy (n : Nat) where
  init : Fin n
  next : Fin n → Move → Fin n
  out  : Fin n → Move → Move

namespace Mealy

/-- Transition function iterated over a word `w` of opponent moves. -/
def run {n : Nat} (M : Mealy n) : Fin n → List Move → Fin n
  | s, []      => s
  | s, x :: xs => M.run (M.next s x) xs

theorem run_nil {n : Nat} (M : Mealy n) (s : Fin n) :
    M.run s [] = s := rfl

theorem run_cons {n : Nat} (M : Mealy n) (s : Fin n) (x : Move) (xs : List Move) :
    M.run s (x :: xs) = M.run (M.next s x) xs := rfl

theorem run_append {n : Nat} (M : Mealy n) (s : Fin n) (w₁ w₂ : List Move) :
    M.run s (w₁ ++ w₂) = M.run (M.run s w₁) w₂ := by
  induction w₁ generalizing s with
  | nil => rfl
  | cons x xs ih => simp [run, ih]

/-- Reply emitted on the final move `x` after observing prefix `w` from state `s`. -/
def lastOut {n : Nat} (M : Mealy n) (s : Fin n) (w : List Move) (x : Move) : Move :=
  M.out (M.run s w) x

theorem lastOut_append {n : Nat} (M : Mealy n) (s : Fin n) (w₁ w₂ : List Move) (x : Move) :
    M.lastOut s (w₁ ++ w₂) x = M.lastOut (M.run s w₁) w₂ x := by
  simp [lastOut, run_append]

end Mealy

/-- Published transition table of `Evolved FSM 4`. -/
def fsm4Next : Fin 4 → Move → Fin 4
  | ⟨0, _⟩, .C => 0
  | ⟨0, _⟩, .D => 2
  | ⟨1, _⟩, .C => 3
  | ⟨1, _⟩, .D => 0
  | ⟨2, _⟩, .C => 2
  | ⟨2, _⟩, .D => 1
  | ⟨3, _⟩, .C => 3
  | ⟨3, _⟩, .D => 1

/-- Published output table of `Evolved FSM 4`. -/
def fsm4Out : Fin 4 → Move → Move
  | ⟨0, _⟩, .C => .C
  | ⟨0, _⟩, .D => .D
  | ⟨1, _⟩, .C => .D
  | ⟨1, _⟩, .D => .C
  | ⟨2, _⟩, .C => .D
  | ⟨2, _⟩, .D => .C
  | ⟨3, _⟩, .C => .D
  | ⟨3, _⟩, .D => .D

/-- `Evolved FSM 4` as a deterministic four-state Mealy machine (opening move is `C`). -/
def fsm4 : Mealy 4 where
  init := 0
  next := fsm4Next
  out  := fsm4Out

/-- Tail-recursive accumulator for the number of trailing `C` moves in a history. -/
def trailingCAux : Nat → List Move → Nat
  | acc, []        => acc
  | acc, .C :: xs  => trailingCAux (acc + 1) xs
  | _,   .D :: xs  => trailingCAux 0 xs

/-- Number of consecutive `C` moves at the end of an opponent history `w`. -/
def trailingC (w : List Move) : Nat := trailingCAux 0 w

theorem trailingCAux_append_C (acc : Nat) (w : List Move) :
    trailingCAux acc (w ++ [.C]) = trailingCAux acc w + 1 := by
  induction w generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [trailingCAux, ih]

theorem trailingCAux_append_D (acc : Nat) (w : List Move) :
    trailingCAux acc (w ++ [.D]) = 0 := by
  induction w generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [trailingCAux, ih]

theorem trailingC_append_C (w : List Move) :
    trailingC (w ++ [.C]) = trailingC w + 1 :=
  trailingCAux_append_C 0 w

theorem trailingC_append_D (w : List Move) :
    trailingC (w ++ [.D]) = 0 :=
  trailingCAux_append_D 0 w

theorem trailingCAux_replicate_C (acc r : Nat) :
    trailingCAux acc (List.replicate r .C) = acc + r := by
  induction r generalizing acc with
  | zero => simp [trailingCAux]
  | succ r ih =>
    simp [List.replicate_succ, trailingCAux, ih]
    omega

/-- Helper for splitting over `Fin 4` without Mathlib. -/
theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ s : Fin 4, P s
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

/-- Canonical 4-way equality split on `Fin 4` (substitutes literals `0, 1, 2, 3`). -/
theorem fin4_eq_or (s : Fin 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
  rcases s with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | _ + 4 => omega

/-- Reverse (snoc) induction on lists without Mathlib. -/
theorem list_snoc_rec {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ (w : List α) (x : α), P w → P (w ++ [x])) :
    ∀ w : List α, P w := by
  intro w
  have hrev : ∀ u : List α, P u.reverse := by
    intro u
    induction u with
    | nil => exact hnil
    | cons x xs ih =>
      rw [List.reverse_cons]
      exact hsnoc xs.reverse x ih
  have := hrev w.reverse
  rwa [List.reverse_reverse] at this

theorem replicate_succ_append {α : Type} (r : Nat) (x : α) :
    List.replicate (r + 1) x = List.replicate r x ++ [x] := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact congrArg (List.cons x) ih

theorem trailingC_append_replicate_C (w : List Move) (r : Nat) :
    trailingC (w ++ List.replicate r .C) = trailingC w + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [replicate_succ_append, ← List.append_assoc, trailingC_append_C, ih]
    omega

theorem trailingC_cons_D_replicate_C (r : Nat) :
    trailingC (.D :: List.replicate r .C) = r := by
  simp [trailingC, trailingCAux, trailingCAux_replicate_C]

theorem trailingC_cons_DD_replicate_C (r : Nat) :
    trailingC (.D :: .D :: List.replicate r .C) = r := by
  simp [trailingC, trailingCAux, trailingCAux_replicate_C]

/-- Protected `k`-forgiveness specification on nonempty history `w ++ [x]`:
emit `C` whenever the history ends in at least `k` consecutive `C`s,
and preserve `Evolved FSM 4`'s exact reply on every other history. -/
def protectedSpec (k : Nat) (w : List Move) (x : Move) : Move :=
  if trailingC (w ++ [x]) ≥ k then .C else fsm4.lastOut 0 w x

theorem protectedSpec_D {k : Nat} (hk : k ≥ 1) (w : List Move) :
    protectedSpec k w .D = fsm4.lastOut 0 w .D := by
  unfold protectedSpec
  rw [trailingC_append_D]
  have hlt : ¬ (0 ≥ k) := by omega
  simp [hlt]

theorem protectedSpec_C (k : Nat) (w : List Move) :
    protectedSpec k w .C =
      if trailingC w + 1 ≥ k then .C else fsm4.lastOut 0 w .C := by
  unfold protectedSpec
  rw [trailingC_append_C]

/-- A Mealy machine `M` realizes the protected `k`-forgiveness specification if
it agrees with `protectedSpec k` on every nonempty opponent history `w ++ [x]`. -/
def Realizes {n : Nat} (M : Mealy n) (k : Nat) : Prop :=
  ∀ (w : List Move) (x : Move), M.lastOut M.init w x = protectedSpec k w x

/-! ### Section 1: Reachability, Synchronizing Word `CDCD`, and Operational Quotient -/

/-- All four states of `Evolved FSM 4` are reachable from state `0`. -/
theorem fsm4_reachable :
    fsm4.run 0 [] = 0 ∧
    fsm4.run 0 [.D] = 2 ∧
    fsm4.run 0 [.D, .D] = 1 ∧
    fsm4.run 0 [.D, .D, .C] = 3 := by
  decide

/-- `CDCD` is a synchronizing (reset) word that drives every state to state `1`. -/
theorem cdcd_synchronizes (s : Fin 4) :
    fsm4.run s [.C, .D, .C, .D] = 1 :=
  match s with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

/-- Helper: check whether a word `w` sends all 4 states of `fsm4` to the same state. -/
def isSyncWord (w : List Move) : Bool :=
  (fsm4.run 0 w == fsm4.run 1 w) &&
  (fsm4.run 0 w == fsm4.run 2 w) &&
  (fsm4.run 0 w == fsm4.run 3 w)

/-- No word of length `≤ 3` synchronizes `Evolved FSM 4`; `CDCD` has minimal reset length 4. -/
theorem no_shorter_sync_word (w : List Move) (hw : w.length ≤ 3) :
    isSyncWord w = false := by
  match w with
  | [] => rfl
  | [a] => cases a <;> rfl
  | [a, b] => cases a <;> cases b <;> rfl
  | [a, b, c] => cases a <;> cases b <;> cases c <;> rfl
  | _ :: _ :: _ :: _ :: _ => simp at hw

/-- Any function on live states conserved across all transitions of `Evolved FSM 4` is constant:
the live state carries zero conserved bits. -/
theorem zero_conserved_bits {α : Type} (f : Fin 4 → α)
    (hinv : ∀ (s : Fin 4) (x : Move), f (fsm4.next s x) = f s) :
    ∀ s : Fin 4, f s = f 0 := by
  have hrun : ∀ (w : List Move) (s : Fin 4), f (fsm4.run s w) = f s := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons x xs ih =>
      intro s
      rw [Mealy.run_cons, ih, hinv]
  intro s
  have h0 := hrun [.C, .D, .C, .D] 0
  have hs := hrun [.C, .D, .C, .D] s
  rw [cdcd_synchronizes 0] at h0
  rw [cdcd_synchronizes s] at hs
  rw [← hs, h0]

/-- Routing words `w_s` from state `1` to each state `s ∈ Fin 4`. -/
def routeFromOne : Fin 4 → List Move
  | ⟨0, _⟩ => [.D]
  | ⟨1, _⟩ => []
  | ⟨2, _⟩ => [.D, .D]
  | ⟨3, _⟩ => [.C]

theorem routeFromOne_correct (s : Fin 4) :
    fsm4.run 1 (routeFromOne s) = s :=
  match s with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

/-- Mealy machine obtained by keeping `Evolved FSM 4`'s transition table and installing
an arbitrary 8-bit output table `o`. -/
def withOut (o : Fin 4 → Move → Move) : Mealy 4 where
  init := 0
  next := fsm4Next
  out  := o

theorem withOut_run (o : Fin 4 → Move → Move) (s : Fin 4) (w : List Move) :
    (withOut o).run s w = fsm4.run s w := by
  induction w generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (fsm4Next s x)

/-- The 8 probe words `CDCD · w_s · x` read out every bit of an installed output table `o`
from any unknown starting state `s₀`, giving a complete operational quotient over all 256 tables. -/
theorem operational_quotient_readout (o : Fin 4 → Move → Move) (s₀ s : Fin 4) (x : Move) :
    (withOut o).lastOut s₀ ([.C, .D, .C, .D] ++ routeFromOne s) x = o s x := by
  unfold Mealy.lastOut
  rw [Mealy.run_append, withOut_run, withOut_run, cdcd_synchronizes s₀, routeFromOne_correct s]
  rfl

/-- Two output tables on `Evolved FSM 4`'s transition graph agree on the 8 probes from any cut
if and only if they are identical. -/
theorem operational_quotient_injective (o₁ o₂ : Fin 4 → Move → Move) (s₀ : Fin 4)
    (h : ∀ s x, (withOut o₁).lastOut s₀ ([.C, .D, .C, .D] ++ routeFromOne s) x =
                (withOut o₂).lastOut s₀ ([.C, .D, .C, .D] ++ routeFromOne s) x) :
    ∀ s x, o₁ s x = o₂ s x := by
  intro s x
  have h1 := operational_quotient_readout o₁ s₀ s x
  have h2 := operational_quotient_readout o₂ s₀ s x
  rw [← h1, ← h2]
  exact h s x

/-- Output table obtained by flipping the `C`-replies of states 1, 2, 3 to `C`. -/
def k1Out : Fin 4 → Move → Move
  | _, .C => .C
  | s, .D => fsm4Out s .D

/-- On `Evolved FSM 4`'s fixed transition graph, `k1Out` realizes `k = 1` forgiveness. -/
theorem k1_fixed_graph_realizes : Realizes (withOut k1Out) 1 := by
  intro w x
  cases x with
  | C =>
    rw [protectedSpec_C]
    have hge : trailingC w + 1 ≥ 1 := by omega
    simp [hge, Mealy.lastOut, withOut, k1Out]
  | D =>
    rw [protectedSpec_D (by omega)]
    unfold Mealy.lastOut
    change k1Out ((withOut k1Out).run 0 w) .D = fsm4Out (fsm4.run 0 w) .D
    rw [withOut_run]
    rfl

/-- On `Evolved FSM 4`'s fixed transition graph, `k1Out` is the unique output table realizing `k = 1`. -/
theorem k1_fixed_graph_unique (o : Fin 4 → Move → Move) (h : Realizes (withOut o) 1) :
    ∀ s x, o s x = k1Out s x := by
  intro s x
  let w : List Move := [.C, .D, .C, .D] ++ routeFromOne s
  have h1 : (withOut o).lastOut 0 w x = protectedSpec 1 w x := h w x
  have h2 : (withOut k1Out).lastOut 0 w x = protectedSpec 1 w x := k1_fixed_graph_realizes w x
  have heq : (withOut o).lastOut 0 w x = (withOut k1Out).lastOut 0 w x := by
    rw [h1, h2]
  rw [operational_quotient_readout o 0 s x, operational_quotient_readout k1Out 0 s x] at heq
  exact heq

end TeachingForgiveness
