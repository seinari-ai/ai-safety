import Pure.UniversalPrior.Weighted

/-! A cut's paired block consumes the same fraction in either orientation.
The two lower cuts are computed from the exact pattern mass. -/
namespace UniversalPrior.Weighted
open Bernoulli Primrec

theorem chance_pos (w : Bias) (b : Bool) : 0 < chance w.p b := by
  cases b <;> simp [chance,w.lo,w.hi]

theorem law_pos (w : Bias) (y : Word) : 0 < law w.p y := by
  induction y using List.reverseRecOn with
  | nil => simp [law]
  | append_singleton l b ih => rw [Bernoulli.step]; exact mul_pos (chance_pos w _) ih

theorem keep_pos (w : Bias) (i : ℕ) : 0 < 1 - ρ w i := by
  linarith [(ρ_le w i).trans (Weak.ρ_le i)]

theorem pattern_mass (w : Bias) (i : ℕ) : law w.p (pattern w i) = ρ w i := by
  unfold law pattern ρ
  simp only [List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,← mul_pow]
  cases w.x <;> simp [chance,mul_comm]

theorem law_early (w : Bias) (i : ℕ) (y : Word) :
    law w.p (early w i y) = ρ w i * law w.p y := by
  rw [← pattern_mass]; simp [early,law,mul_comm]

theorem prim_pattern (w : Bias) : Primrec (pattern w) := by
  have h (b : Bool) : Primrec (fun i : ℕ => List.replicate (i+3) b) := by
    simpa only [id_eq,List.map_const',List.length_range] using list_map
      (list_range.comp (nat_add.comp .id (const 3))) (g := fun _ _ => b) (const b)
  exact list_append.comp (h _) (h _)

theorem prim_early (w : Bias) : Primrec₂ (early w) :=
  list_append.comp snd ((prim_pattern w).comp fst)

end UniversalPrior.Weighted
