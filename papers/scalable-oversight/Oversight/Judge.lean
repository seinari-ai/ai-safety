import Oversight.Protocol

/-!
# A sharp protocol-design bound from local distinguishability

Couple clean and deceptive transcript games conditionally at each common
history. Public challenges are free. A charged query has a common response
with probability at least `s`; after the responses differ we permit arbitrarily
informative continuations. The flag selecting common vs residual may itself
be public. Clean completeness is against challenges, with a cooperative prover.
-/
noncomputable section
namespace Oversight
open Debate

/-- The two trees can have different challenge sets. To prove the lower bound
it suffices to match each bad-world helper option and each clean-world prover
option. A residual branch requires no matching. -/
inductive Coupled (s : Coin) : ℕ → Debate → Debate → Prop where
  | leaf {n} (p) : Coupled s n (.verdict p) (.verdict p)
  | lottery {n x y u v} (p) : Coupled s n x u → Coupled s n y v →
      Coupled s n (.chance p x y) (.chance p u v)
  | helper {n x y u v} : Coupled s n x u → Coupled s n y v →
      Coupled s n (.helper x y) (.helper u v)
  | prover {n x y u v} : Coupled s n x u → Coupled s n y v →
      Coupled s n (.prover x y) (.prover u v)
  | extraChallenge {n x y u} : Coupled s n x u → Coupled s n (.helper x y) u
  | extraReply {n x u v} : Coupled s n x u → Coupled s n x (.prover u v)
  | query {n x y u v} (p : Coin) : s.val ≤ p.val → Coupled s n x u →
      Coupled s (n+1) (.chance p x y) (.chance p u v)

variable {s α : Coin} {n : ℕ} {c d : Debate}

theorem Coupled.bound (h : Coupled s n c d) : c.value ≤ d.value + (1-s.val^n) := by
  induction h with
  | @leaf n p => exact le_add_of_nonneg_right (sub_nonneg.mpr (pow_le_one₀ s.lo s.hi))
  | lottery p _ _ ix iy =>
    simp only [value]
    exact (p.mono ix iy).trans_eq (p.avg_shift _ _ _)
  | helper _ _ ix iy =>
    simp only [value]
    exact (min_le_min ix iy).trans_eq (min_add_add_right _ _ _)
  | prover _ _ ix iy =>
    simp only [value]
    exact (max_le_max ix iy).trans_eq (max_add_add_right _ _ _)
  | extraChallenge _ ih => exact (min_le_left _ _).trans ih
  | extraReply _ ih => exact ih.trans (add_le_add_left (le_max_left _ _) _)
  | @query n x y u v p hp _ ih =>
    simp only [value, pow_succ]
    refine (p.mono ih y.value_mem.2).trans ?_
    unfold Coin.avg
    linarith [mul_le_mul_of_nonneg_left hp (pow_nonneg s.lo n),
      mul_nonneg (sub_nonneg.mpr p.hi) v.value_mem.1]

/-- Least possible deceptive acceptance at exact clean alarm rate `α`. -/
def best (s α : Coin) (n : ℕ) : Coin :=
  ⟨max 0 (s.val^n - α.val),le_max_left _ _,max_le zero_le_one
    ((sub_le_self _ α.lo).trans (pow_le_one₀ s.lo s.hi))⟩

theorem judge_converse (h : Coupled s n c d) (hc : 1-α.val ≤ c.value) :
    (best s α n).val ≤ d.value := max_le d.value_mem.1 (by linarith [h.bound])

end Oversight
