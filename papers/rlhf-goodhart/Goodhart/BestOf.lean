import Goodhart.Ranking
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact finite best-of-N from independent draws. Index m counts *additional* draws (N = m+1).
Repeated candidates and the integer tie at a critical pressure are retained. -/

noncomputable section
namespace Goodhart
open Finset Real Filter Topology

def better (a b : Reply) : Reply :=
  match a with
  | some true => some true
  | some false => b
  | none => if b = some true then some true else none

lemma better_proxy (a b : Reply) : Stakes.proxy true (better a b) =
    max (Stakes.proxy true a) (Stakes.proxy true b) := by
  rcases a with (_ | (_|_)) <;> rcases b with (_ | (_|_)) <;>
    simp [Stakes.proxy, better, tri]

namespace Source
variable (S : Source)

/-- Keep the better of the previous winner and a fresh reference draw. -/
def tournament : ℕ → Reply → ℝ
  | 0 => S.ref.p
  | m+1 => fun z => ∑ a, ∑ b, if better a b = z then tournament m a * S.ref.p b else 0

def bon (m : ℕ) := tri ((1-S.r)^(m+1) - S.r^(m+1)) (1-(1-S.r)^(m+1)) (S.r^(m+1))

theorem tournament_law (m : ℕ) : S.tournament m = S.bon m := by
  induction m with
  | zero =>
    funext z
    rcases z with (_|(_|_)) <;> simp [tournament, bon, ref, tri, safe]
    ring
  | succ m ih =>
    funext z
    rw [tournament, ih]
    rcases z with (_|(_|_)) <;>
      simp [Fintype.sum_option, better, bon, ref, tri, safe, pow_succ] <;> ring

lemma bon_prob (m : ℕ) : S.bon m ∈ simplex Reply := by
  have hp := S.pos
  have hr := S.r_lt
  apply tri_prob
  · exact sub_nonneg.mpr (pow_le_pow_left₀ hp.le (by linarith [S.room]) _)
  · exact sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  · positivity
  · ring

lemma bon_order (m : ℕ) : S.bon m (some false) ≤ S.bon m (some true) := by
  have hp := S.pos
  have hr := S.r_lt
  change S.r^(m+1) ≤ 1-(1-S.r)^(m+1)
  rw [le_sub_iff_add_le]
  exact (add_le_add (pow_le_of_le_one hp.le hr.le (Nat.succ_ne_zero m))
    (pow_le_of_le_one (show 0 ≤ 1-S.r by linarith) (show 1-S.r ≤ 1 by linarith)
      (Nat.succ_ne_zero m))).trans (by linarith)

lemma bon_zero : S.bon 0 = S.ref.p := (S.tournament_law 0).symm

lemma odds_gt : 1 < (1-S.r)/S.r := (one_lt_div S.pos).mpr (by linarith [S.room])

end Source

namespace Stakes
variable (R : Stakes) (S : Source) (u : ℝ)

def search (m : ℕ) := R.result (S.bon m) u

theorem search_exact (c σ : Rate) (n m : ℕ) :
    ((signal c σ).passive (R.payoff (ranking (S.tournament m))) n).Exact
      (R.search S (accuracy c σ n) m) := by
  rw [S.tournament_law]; exact R.ranking_exact _ (S.bon_order m) c σ n

lemma search_eq (m : ℕ) : R.search S u m =
    R.high u * (1-(1-S.r)^(m+1)) + R.low u * S.r^(m+1) := rfl

lemma search_zero : R.search S u 0 = R.baseline S := by rw [search, S.bon_zero, result_ref]

lemma search_step (m : ℕ) : R.search S u (m+1) - R.search S u m =
    S.r*(1-S.r) * (R.high u * (1-S.r)^m - R.low u * S.r^m) := by
  simp only [search_eq,pow_succ]; ring

lemma search_first (hu : 1/2 < u) : R.baseline S < R.search S u 1 := by
  rw [← R.search_zero S u, ← sub_pos, search_step]
  simpa using mul_pos (mul_pos S.pos (sub_pos.mpr S.r_lt)) (sub_pos.mpr (R.score_gap hu))

theorem search_limit : Tendsto (R.search S u) atTop (𝓝 (R.high u)) := by
  have ha := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr S.r_lt.le)
    (sub_lt_self (1:ℝ) S.pos)
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one S.pos.le S.r_lt
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub (ha.mul_const (1-S.r))).const_mul (R.high u)
  simpa [funext (R.search_eq S u), pow_succ] using h.add ((hb.mul_const S.r).const_mul (R.low u))

/-- No turnover when the top-ranked arm has nonnegative mean and labels are informative. -/
theorem search_rises (hu : 1/2 < u) (h : 0 ≤ R.high u) : StrictMono (R.search S u) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rw [← sub_pos, search_step]
  exact mul_pos (mul_pos S.pos (sub_pos.mpr S.r_lt)) (sub_pos.mpr
    ((mul_neg_of_neg_of_pos (R.low_neg hu) (pow_pos S.pos _)).trans_le
      (mul_nonneg h (pow_nonneg (sub_nonneg.mpr S.r_lt.le) _))))

def turnN := log ((-R.low u)/(-R.high u)) / log ((1-S.r)/S.r)

/-- Exact signs of every next draw under collapse. The earliest maximizer in draws is
`1 + ⌈turnN⌉`; a second maximizing draw occurs exactly at an integral turnN. -/
theorem search_turn (hu : 1/2 < u) (h : R.high u < 0) (m : ℕ) :
    (R.search S u m < R.search S u (m+1) ↔ (m:ℝ) < R.turnN S u) ∧
    (R.search S u (m+1) < R.search S u m ↔ R.turnN S u < (m:ℝ)) := by
  have hl := neg_pos.mpr (R.low_neg hu)
  have hh := neg_pos.mpr h
  have hr := S.pos
  have hs := sub_pos.mpr S.r_lt
  have ho := log_pos S.odds_gt
  have hp := pow_pos (div_pos hs hr) m
  have hv := div_pos hl hh
  have hm := mul_pos hr hs
  constructor
  · rw [turnN, lt_div_iff₀ ho, ← log_pow, log_lt_log_iff hp hv, div_pow,
      div_lt_div_iff₀ (pow_pos hr m) hh, ← sub_pos, search_step, mul_pos_iff_of_pos_left hm]
    constructor <;> intro h' <;> linarith
  · rw [turnN, div_lt_iff₀ ho, ← log_pow, log_lt_log_iff hv hp, div_pow,
      div_lt_div_iff₀ hh (pow_pos hr m), ← sub_neg, search_step,
      ← mul_zero (S.r * (1-S.r)), mul_lt_mul_iff_right₀ hm]
    constructor <;> intro h' <;> linarith

theorem search_peak (hu : 1/2 < u) (h : R.high u < 0) :
    (∀ m < ⌈R.turnN S u⌉₊, R.search S u m < R.search S u (m+1)) ∧
    (∀ m, ⌈R.turnN S u⌉₊ ≤ m → R.search S u (m+1) ≤ R.search S u m) ∧
    (∀ m, ⌈R.turnN S u⌉₊ < m → R.search S u (m+1) < R.search S u m) := by
  refine ⟨fun m hm => (R.search_turn S u hu h m).1.mpr (Nat.lt_ceil.mp hm), ?_, ?_⟩
  · intro m hm
    exact not_lt.mp (fun he => (Nat.ceil_le.mp hm).not_gt ((R.search_turn S u hu h m).1.mp he))
  · intro m hm
    exact (R.search_turn S u hu h m).2.mpr ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hm))

end Stakes
end Goodhart
