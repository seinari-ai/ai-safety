import Pure.UniversalPrior.Masked

namespace UniversalPrior.Masked
open Weak MeasureTheory
variable (w : System)

theorem keep_nonneg (i : ℕ) : 0 ≤ 1 - w.ρ i := sub_nonneg.mpr (w.ρ_lt i)
theorem scale_pos (i k : ℕ) : 0 < scale w i k := w.rates.pos i k

theorem cancel (i : ℕ) (v : Round) (y : Word) (hy : live w y) :
    scale w i (restart w v y).2 * w.μ (y++[!w.x]) = scale w i v.2 * (w.μ y - w.μ (w.cell i y)) :=
  w.rates.balance i v.2 y hy.1 hy.2

theorem prefix_bound {y z : Word} (h : y <+: z) : w.μ z ≤ w.μ y := by
  rw [← w.cylinder,← w.cylinder]; exact measureReal_mono (sub_cyl h)

end UniversalPrior.Masked
