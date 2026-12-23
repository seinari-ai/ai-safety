import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

/-! Finite source trees, finite response tables, unbounded natural ranks. The
optional modal instruction has a bounded evaluator proved correct for every
world of the strict-predecessor frame. -/

namespace MultiAgent

structure EmbeddedGame (N : ℕ) where
  width : ℕ
  u : (Fin N → Fin (width + 1)) → Fin N → ℤ

abbrev Group (N : ℕ) := Finset (Fin N)
variable {N : ℕ} (G : EmbeddedGame N)

namespace EmbeddedGame
abbrev Move := Fin (G.width + 1)
abbrev Play := Fin N → G.Move
/-- `none` settles normally. `some (j,a)` is the posted reply to j's refusal a. -/
abbrev Plan := Option (Fin N × G.Move) → G.Move
abbrev Book := Fin N → G.Plan
abbrev Slot := Fin N × Option G.Move
abbrev Port := Fin N × G.Slot
end EmbeddedGame

/-- `sense` inspects the source or a lower-rank result, coupled to a peer.
`copy` and `liar` allow feedback with no external signal. -/
inductive Gate where
  | sense
  | copy (j : G.Port)
  | liar
  deriving DecidableEq

inductive Block where
  | react (gates : G.Slot → Gate G) (table : Fin N → (G.Slot → Bool) → G.Plan)
  | modal (table : (Fin N → Bool) → G.Move)
  deriving DecidableEq

/-- An arbitrary finite decision tree of literal source comparisons. Each
quoted script is data, never executed by the comparison. -/
inductive Script where
  | emit (b : Block G)
  | branch (j : Fin N) (r : ℕ) (quoted yes no : Script)
  deriving DecidableEq

structure Source where
  rank : ℕ
  script : Script G
  deriving DecidableEq

abbrev Codes := Fin N → Source G

variable {G}

def Script.compile (p : Codes G) : Script G → Block G
  | .emit b => b
  | .branch j r t y n => if p j = ⟨r,t⟩ then y.compile p else n.compile p

def compiled (p : Codes G) (i : Fin N) := (p i).script.compile p

namespace Modal

/-- Atomic proposition: this is a modal instruction emitting move zero.
An opaque circuit gets no positive certificate. -/
def atom (b : Block G) (s : Group N) : Bool := match b with
  | .react .. => false
  | .modal f => decide (f (fun j => decide (j ∈ s)) = 0)

variable (B : Fin N → Block G)

def step (s : Group N) := s.filter (fun i => atom (B i) s)

def box : ℕ → Group N
  | 0 => Finset.univ
  | k+1 => step B (box k)

theorem mem_step {s : Group N} {i : Fin N} :
    i ∈ step B s ↔ i ∈ s ∧ atom (B i) s = true := Finset.mem_filter

/-- Exact Kripke semantics, including the empty predecessor set at zero. -/
theorem box_iff (i : Fin N) (n : ℕ) :
    i ∈ box B n ↔ ∀ k < n, atom (B i) (box B k) = true := by
  induction n with
  | zero => simp [box]
  | succ n ih =>
    rw [box, mem_step, ih]
    constructor
    · rintro ⟨h, e⟩ k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
      · exact h k hk
      · exact e
    · exact fun h => ⟨fun k hk => h k (by omega), h n (by omega)⟩

private theorem progress (n : ℕ) :
    box B (n+1) = box B n ∨ (box B (n+1)).card + (n+1) ≤ N := by
  have ss : box B (n+1) ⊆ box B n := Finset.filter_subset ..
  by_cases e : box B (n+1) = box B n
  · exact .inl e
  right
  have h := Finset.card_lt_card (show box B (n+1) ⊂ box B n from
    ⟨ss, fun hs => e (Finset.Subset.antisymm ss hs)⟩)
  induction n with
  | zero => simp [box] at h ⊢; omega
  | succ n ih =>
    have prev : box B (n+1) ≠ box B n := by
      intro ht
      exact e (congrArg (step B) ht)
    have sub : box B (n+1) ⊆ box B n := Finset.filter_subset ..
    have hp := ih sub prev (Finset.card_lt_card ⟨sub, fun hs => prev (Finset.Subset.antisymm sub hs)⟩)
    omega

theorem stable : box B (N+1) = box B N := by
  rcases progress B N with h | h
  · exact h
  · omega

/-- Stabilization validates the certificates at the real output port. -/
theorem sound (i : Fin N) (h : i ∈ box B N) : atom (B i) (box B N) = true := by
  have hs : i ∈ box B (N+1) := (stable B).symm ▸ h
  exact (mem_step B |>.mp hs).2

theorem unbounded (i : Fin N) : i ∈ box B N ↔ ∀ k, atom (B i) (box B k) = true := by
  constructor
  · intro hi k
    by_cases h : k < N
    · exact (box_iff B i N).mp hi k h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    have hs : box B (N+d) = box B N := by
      clear h
      induction d with
      | zero => rfl
      | succ d ih => exact (congrArg (step B) ih).trans (stable B)
    rw [hs]
    exact sound B i hi
  · exact fun h => (box_iff B i N).mpr (fun k _ => h k)

end Modal
end MultiAgent
