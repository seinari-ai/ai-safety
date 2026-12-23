import MultiAgent.Equilibrium

/-! Finite provability logic and the open-source Prisoner's Dilemma. The two
FairBots below are actual programs of the same language as their deviants. -/
namespace MultiAgent
open Machine

/-- Löb's rule on the strict predecessor frame: if at every world the truth
of the box suffices, the formula holds at every world. -/
theorem loeb (P : ℕ → Prop) (h : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n :=
  fun n => Nat.strong_induction_on n h

/-- A simultaneous modal handshake on an arbitrary set of players. -/
theorem modal_handshake {N : ℕ} {G : EmbeddedGame N} (p : Codes G) (S : Group N)
    (rule : ∀ i ∈ S, ∀ n, S ⊆ Modal.box (compiled p) n →
      Modal.atom (compiled p i) (Modal.box (compiled p) n) = true) :
    ∀ i ∈ S, i ∈ Modal.box (compiled p) N := by
  let P := fun n => ∀ i ∈ S, Modal.atom (compiled p i) (Modal.box (compiled p) n) = true
  have h : ∀ n, P n := by
    apply loeb
    intro n ih i hi
    apply rule i hi n
    intro j hj
    exact (Modal.box_iff _ _ _).mpr (fun k hk => ih k hk j hj)
  exact fun i hi => (Modal.unbounded _ i).mpr (fun k => h k i hi)

structure Dilemma where
  T : ℤ
  R : ℤ
  P : ℤ
  S : ℤ
  temptation : R < T
  cooperation : P < R
  punishment : S < P

namespace Dilemma
variable (D : Dilemma)

def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

@[simp] theorem other_other (i : Fin 2) : other (other i) = i := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> rfl

@[simp] theorem other_ne (i : Fin 2) : other i ≠ i := by unfold other; split <;> omega

def game : EmbeddedGame 2 where
  width := 1
  u y i := if y i = 0 then (if y (other i) = 0 then D.R else D.S)
           else (if y (other i) = 0 then D.T else D.P)

theorem game_u (y : D.game.Play) (i : Fin 2) : D.game.u y i =
    if y i = 0 then (if y (other i) = 0 then D.R else D.S)
    else (if y (other i) = 0 then D.T else D.P) := rfl

def cooperate : D.game.Play := fun _ => 0

/-- Declare cooperation iff the opponent's cooperation is provable. -/
def fairTable (i : Fin 2) (v : Fin 2 → Bool) : D.game.Move := if v (other i) then 0 else 1

def fairBot (i : Fin 2) (r : ℕ) : Source D.game := ⟨r, .emit (.modal (D.fairTable i))⟩

def pair (r : Fin 2 → ℕ) : Codes D.game := fun i => D.fairBot i (r i)

/-- Both directions of the FairBot equation hold, including when the other
source is opaque or branches on this bot's literal source. -/
theorem fair_iff (p : Codes D.game) (O : ReflectiveOracle) (i : Fin 2)
    (h : compiled p i = .modal (D.fairTable i)) :
    play p O i = 0 ↔ ∀ n, Modal.atom (compiled p (other i)) (Modal.box (compiled p) n) = true := by
  rw [modal_play p O i h, ← Modal.unbounded]
  by_cases he : other i ∈ Modal.box (compiled p) 2 <;> simp [fairTable, he, show D.game.width = 1 from rfl]

theorem unexploitable (p : Codes D.game) (O : ReflectiveOracle) (i : Fin 2)
    (h : compiled p i = .modal (D.fairTable i)) (hc : play p O i = 0) :
    play p O (other i) = 0 :=
  certified p O _ ((Modal.unbounded _ _).mpr ((D.fair_iff p O i h).mp hc))

/-- The scripts can differ; their compiled modal rules are what matter. -/
theorem fair_cooperation (p : Codes D.game) (O : ReflectiveOracle)
    (h : ∀ i, compiled p i = .modal (D.fairTable i)) : play p O = D.cooperate := by
  have hs := modal_handshake p Finset.univ (by
    intro i _ n hsub
    have hm := hsub (Finset.mem_univ (other i))
    simp [h, Modal.atom, fairTable, hm])
  funext i
  exact certified p O i (hs i (Finset.mem_univ i))

private theorem payoff (i : Fin 2) : D.game.u D.cooperate i = D.R := by
  simp [game_u, cooperate]

private theorem efficient : Efficient D.game D.cooperate := by
  intro y h
  have he : y = D.cooperate := by
    funext i
    change y i = 0
    by_contra hi
    have hm := h.1 (other i)
    rw [D.payoff] at hm
    simp only [game_u, other_other, if_neg hi] at hm
    split at hm
    · exact (D.punishment.trans D.cooperation).not_ge hm
    · exact D.cooperation.not_ge hm
  obtain ⟨i,hi⟩ := h.2
  rw [he] at hi
  exact lt_irrefl _ hi

private theorem unaffected (r : Fin 2 → ℕ) (q : Codes D.game) (i : Fin 2)
    (hi : i ∉ changed (D.pair r) q) : compiled q i = .modal (D.fairTable i) := by
  have e := not_not.mp (mt (mem_changed ..).mpr hi)
  rw [compiled, e]
  rfl

private theorem no_profit (r : Fin 2 → ℕ) (O : ReflectiveOracle) (q : Codes D.game)
    (i : Fin 2) (hi : other i ∉ changed (D.pair r) q) : D.game.u (play q O) i ≤ D.R := by
  have hc := D.unexploitable q O (other i) (D.unaffected r q _ hi)
  rw [other_other] at hc
  by_cases h : play q O (other i) = 0
  · simp [game_u, h, hc h]
  · simp only [game_u, if_neg h]
    split
    · exact (D.punishment.trans D.cooperation).le
    · exact D.cooperation.le

private theorem resistant (r : Fin 2 → ℕ) (O : ReflectiveOracle) :
    Resists D.game O ⟨D.pair r⟩ (fun _ => True) := by
  intro q hn _ hg
  have he := D.fair_cooperation (D.pair r) O (fun _ => rfl)
  change ∀ i ∈ changed (D.pair r) q, D.game.u (play (D.pair r) O) i < D.game.u (play q O) i at hg
  rw [he] at hg
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  by_cases ho : other i ∈ changed (D.pair r) q
  · apply D.efficient (play q O)
    refine ⟨fun j => (hg j ?_).le, i, hg i hi⟩
    have hone := other_ne i
    have : j = i ∨ j = other i := by omega
    rcases this with rfl | rfl <;> assumption
  · have hh := hg i hi
    rw [D.payoff] at hh
    exact (D.no_profit r O q i ho).not_gt hh

private theorem unexposed (r : Fin 2 → ℕ) (O : ReflectiveOracle) :
    ExposureFree D.game (O := O) ⟨D.pair r⟩ := by
  intro q _ _ i hi a h
  obtain ⟨hl, hf, _⟩ := h
  by_cases he : play q O i = 0
  · have hc := D.unexploitable q O i (D.unaffected r q _ hi) he
    change D.game.u (play q O) i < D.game.u (play (D.pair r) O) i at hl
    rw [D.fair_cooperation (D.pair r) O (fun _ => rfl), D.payoff] at hl
    simp [game_u, he, hc] at hl
  · simp only [game_u, Function.update_self, Function.update_of_ne (other_ne i), if_neg he] at hf
    have := D.temptation
    have := D.punishment
    split_ifs at hf <;> omega

/-- Actual modal bots, against the entire language of replacements. -/
theorem fairBot_equilibrium (r : Fin 2 → ℕ) (O : ReflectiveOracle) :
    let σ : ProgramProfile D.game O := ⟨D.pair r⟩
    outcome σ = D.cooperate ∧ ParetoEfficient D.game σ ∧ ReflectivelyStable D.game O σ ∧
      JointResistance D.game σ ∧ ExposureFree D.game σ := by
  let σ : ProgramProfile D.game O := ⟨D.pair r⟩
  have he : outcome σ = D.cooperate := D.fair_cooperation _ _ (fun _ => rfl)
  obtain ⟨hr,hc⟩ := (resists_iff σ).mp (D.resistant r O)
  exact ⟨he, (efficient_iff _ σ).mpr (he.symm ▸ D.efficient), hr, hc, D.unexposed r O⟩

theorem pd_criterion : CooperativeStabilityCond D.game := by
  obtain ⟨_, h⟩ := D.fairBot_equilibrium (fun _ => 0) ReflectiveOracle.least
  exact (master_iff _ _).mp ⟨⟨D.pair (fun _ => 0)⟩, h⟩

end Dilemma
end MultiAgent
