import Pure.UniversalPrior.SourceNext
import Pure.UniversalPrior.MuRandom
import Pure.UniversalPrior.RawObstruction

/-! Bernoulli sources for a computable real bias. Lower offers for the two
bits give lower offers for both the mass and the complement of every word.
No rationality of the parameter or rate of approximation is required. -/
namespace UniversalPrior.Bernoulli
open Primrec Filter
open scoped Topology

noncomputable def chance (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
noncomputable def law (p : ℝ) (x : Word) : ℝ := (x.map (chance p)).prod

variable {p : ℝ}

theorem step (p : ℝ) (x : Word) (b : Bool) : law p (x ++ [b]) = chance p b * law p x := by
  simp [law,mul_comm]

/-- `Lower (chance p)` gives both lower and upper cuts of p. -/
theorem source (hp : Lower (chance p)) : Source (law p) := by
  exact PrefixKernel.source (p := fun _ => chance p) (by simp [law]) (step p)
    (fun _ => by simp [chance]) (hp.pull snd)

theorem sharp {M : Word → ℝ} (hu : Universal M) (hp : Lower (chance p)) (h₀ : 0 < p) (h₁ : p < 1) :
    IsLUB (rawGaps (law p) M) (max p (1-p)) ∧ max p (1-p) ∉ rawGaps (law p) M :=
  sharp_bernoulli (source hp) hu h₀ h₁ fun x => step p x true

end UniversalPrior.Bernoulli
