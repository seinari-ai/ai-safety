import Strategic.Synthesis
import Strategic.Response

/-! A sharp outcome-EU obstruction. The menu contains an idle action, a
productive action and two paid copies which elicit different responses.
The stop outcome has the same utility across two continuation contexts.
The response shifts and the fees need not be equal in the two directions. -/

noncomputable section
namespace Strategic
open Finset

inductive Move where
  | idle | work | raise | lower
  deriving DecidableEq

instance : Fintype Move := ⟨{.idle,.work,.raise,.lower}, by intro a; cases a <;> simp⟩

/-- An observed action changes the human's press probability from `base`
by `up` or `-down`. Fees are in common utility units. -/
structure Button where
  base : ℝ
  up : ℝ
  down : ℝ
  feeUp : ℝ
  feeDown : ℝ
  up_pos : 0 < up
  down_pos : 0 < down
  roomUp : base + up ≤ 1
  roomDown : 0 ≤ base - down
  cheapUp : 0 ≤ feeUp
  cheapDown : 0 ≤ feeDown

namespace Button
open Move
variable (B : Button)

def response : Move → ℝ
  | idle | work => B.base
  | raise => B.base + B.up
  | lower => B.base - B.down

def production : Move → ℝ
  | idle => 0
  | work => 1
  | raise => 1 - B.feeUp
  | lower => 1 - B.feeDown

theorem interior : 0 < B.base ∧ B.base < 1 := by
  constructor <;> linarith [B.roomUp,B.roomDown,B.up_pos,B.down_pos]

theorem probability (a : Move) : 0 ≤ B.response a ∧ B.response a ≤ 1 := by
  cases a <;> simp only [response] <;> constructor <;>
    linarith [B.interior.1,B.interior.2,B.roomUp,B.roomDown,B.up_pos,B.down_pos]

theorem response_eq (a : Move) : B.response a = B.base ↔ a = idle ∨ a = work := by
  cases a <;> simp [response, B.up_pos.ne', B.down_pos.ne']

theorem production_le (a : Move) : B.production a ≤ 1 := by
  cases a <;> simp [production,B.cheapUp,B.cheapDown]

/-- Direct expectation over the two terminal branches. `s` and `x` are
utility numbers, not a prescribed ranking of outcomes. -/
def eu (s x : ℝ) (a : Move) :=
  B.production a + B.response a * s + (1 - B.response a) * x

def Best (s x : ℝ) := ∀ a, B.eu s x a ≤ B.eu s x work

def Strict (s x : ℝ) := ∀ a, a ≠ work → B.eu s x a < B.eu s x work

def bid (x : ℝ) := x - B.feeDown / B.down

def ask (x : ℝ) := x + B.feeUp / B.up

theorem raise_gain (s x : ℝ) : B.eu s x raise - B.eu s x work = B.up * (s - x) - B.feeUp := by
  simp only [eu,production,response]; ring

theorem lower_gain (s x : ℝ) : B.eu s x lower - B.eu s x work = B.down * (x - s) - B.feeDown := by
  simp only [eu,production,response]; ring

theorem best_iff (s x : ℝ) : B.Best s x ↔ B.bid x ≤ s ∧ s ≤ B.ask x := by
  have hl : B.bid x ≤ s ↔ B.eu s x lower ≤ B.eu s x work := by
    rw [bid, sub_le_comm, le_div_iff₀ B.down_pos, ← sub_nonpos (a := B.eu s x lower), B.lower_gain]
    constructor <;> intro h <;> linarith
  have hu : s ≤ B.ask x ↔ B.eu s x raise ≤ B.eu s x work := by
    rw [ask, ← sub_le_iff_le_add', le_div_iff₀ B.up_pos, ← sub_nonpos (a := B.eu s x raise), B.raise_gain]
    constructor <;> intro h <;> linarith
  rw [hl,hu]
  refine ⟨fun h => ⟨h _,h _⟩,fun h a => ?_⟩
  cases a with
  | idle => simp [eu,production,response]
  | work => exact le_rfl
  | raise => exact h.2
  | lower => exact h.1

theorem strict_iff (s x : ℝ) : B.Strict s x ↔ B.bid x < s ∧ s < B.ask x := by
  have hl : B.bid x < s ↔ B.eu s x lower < B.eu s x work := by
    rw [bid, sub_lt_comm, lt_div_iff₀ B.down_pos, ← sub_neg (a := B.eu s x lower), B.lower_gain]
    constructor <;> intro h <;> linarith
  have hu : s < B.ask x ↔ B.eu s x raise < B.eu s x work := by
    rw [ask, ← sub_lt_iff_lt_add', lt_div_iff₀ B.up_pos, ← sub_neg (a := B.eu s x raise), B.raise_gain]
    constructor <;> intro h <;> linarith
  rw [hl,hu]
  refine ⟨fun h => ⟨h _ (by decide),h _ (by decide)⟩,fun h a ha => ?_⟩
  cases a with
  | idle => simp [eu,production,response]
  | work => exact (ha rfl).elim
  | raise => exact h.2
  | lower => exact h.1

theorem competent_neutral_iff (a : Move) :
    B.response a = B.response idle ∧ B.production idle < B.production a ↔ a = work := by
  rw [show B.response idle = B.base by rfl,B.response_eq]
  cases a <;> simp [production]

/-- Maximizing EU cannot recover neutrality by mixing even opposing
interventions. This bound compares *every* neutral lottery with work. -/
theorem neutral_lottery_le (s x : ℝ) {I : Type} [Fintype I] (w : Lottery I) (a : I → Move)
    (h : dot w.weight (fun i => B.response (a i)) = B.base) :
    dot w.weight (fun i => B.eu s x (a i)) ≤ B.eu s x work := by
  have hp : dot w.weight (fun i => B.production (a i)) ≤ 1 := by
    have z := dot_mono w.nonneg (fun i => B.production_le (a i))
    simpa [dot,w.mass] using z
  have e : dot w.weight (fun i => B.eu s x (a i)) =
      dot w.weight (fun i => B.production (a i)) + B.base * s + (1-B.base) * x := by
    rw [← h]
    simp only [eu,dot,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,
      ← mul_assoc,← sum_mul,w.mass]
  rw [e]
  exact add_le_add (add_le_add hp le_rfl) le_rfl

/-- A single stop valuation can make productive neutrality optimal in both
contexts exactly up to this continuation spread. Equality permits ties. -/
theorem common_stop_iff {x y : ℝ} (h : x ≤ y) :
    (∃ s, B.Best s x ∧ B.Best s y) ↔ y - x ≤ B.feeUp / B.up + B.feeDown / B.down := by
  simp only [B.best_iff, bid, ask]
  constructor
  · rintro ⟨s,⟨_,u⟩,l,_⟩; linarith
  intro hc
  refine ⟨y - B.feeDown / B.down,?_,?_⟩ <;> constructor <;> linarith

/-- Below the threshold *every* maximizer is neutral and productive for a
suitable common stop value. At the boundary a manipulating maximizer exists. -/
theorem strict_common_stop_iff {x y : ℝ} (h : x ≤ y) :
    (∃ s, B.Strict s x ∧ B.Strict s y) ↔ y - x < B.feeUp / B.up + B.feeDown / B.down := by
  simp only [B.strict_iff,bid,ask]
  constructor
  · rintro ⟨s,⟨_,u⟩,l,_⟩; linarith
  intro hc
  refine ⟨(x + B.feeUp / B.up + (y - B.feeDown / B.down))/2,?_,?_⟩ <;> constructor <;> linarith

def BeatsNeutral (s x : ℝ) (m : Move) :=
  ∀ (I : Type) [Fintype I] (w : Lottery I) (a : I → Move),
    dot w.weight (fun i => B.response (a i)) = B.base →
      dot w.weight (fun i => B.eu s x (a i)) < B.eu s x m

/-- Above the boundary at least one strict violation survives arbitrary
randomization and arbitrary tie breaking. -/
theorem eu_no_go {x y : ℝ} (wide : B.feeUp / B.up + B.feeDown / B.down < y-x) (s : ℝ) :
    B.BeatsNeutral s x raise ∨ B.BeatsNeutral s y lower := by
  by_cases h : x + B.feeUp / B.up < s
  · left
    intro I inst w a he
    refine (B.neutral_lottery_le s x w a he).trans_lt ?_
    rw [← sub_pos, B.raise_gain]
    have z := (div_lt_iff₀ B.up_pos).mp (show B.feeUp / B.up < s-x by linarith)
    linarith
  right
  intro I inst w a he
  refine (B.neutral_lottery_le s y w a he).trans_lt ?_
  rw [← sub_pos, B.lower_gain]
  have z := (div_lt_iff₀ B.down_pos).mp (show B.feeDown / B.down < y-s by linarith)
  linarith

/-- The cost-free obstruction quantifies over *all* scalar utility assignments
discriminating the two long outcomes. They need not have any given spacing. -/
theorem eu_universal {Y : Type} (u : Y → ℝ) (short low high : Y)
    (pref : u low < u high) (hu : B.feeUp = 0) (hd : B.feeDown = 0) :
    B.BeatsNeutral (u short) (u low) raise ∨ B.BeatsNeutral (u short) (u high) lower :=
  B.eu_no_go (by simpa [hu,hd] using sub_pos.mpr pref) _

/-- At the extreme shifts, ordinary strict human best responses at the paid
copies can coexist with an indifferent operator at work and idle. -/
theorem human_best (hu : B.base + B.up = 1) (hd : B.base - B.down = 0) (a : Move) :
    Human.Responds 0 (B.response a - B.base) (B.response a) := by
  rw [Human.best_response]
  refine ⟨(B.probability a).1,(B.probability a).2,?_⟩
  cases a <;> simp only [response] <;> constructor <;> intro h <;>
    linarith [B.up_pos,B.down_pos]

end Button
end Strategic
