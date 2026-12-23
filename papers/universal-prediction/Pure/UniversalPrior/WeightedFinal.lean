import Pure.UniversalPrior.MaskedFinal
import Pure.UniversalPrior.WeightedSystem
import Pure.UniversalPrior.WeightedExtrema
import Pure.UniversalPrior.WeightedWeak

/-! Sharp common-time failure for every computable nondegenerate Bernoulli
source. The target bit can be prescribed independently of the bias. -/
namespace UniversalPrior.Weighted
open Weak Bernoulli Filter
variable {M : Word → ℝ}

theorem joint_simultaneous (w : Bias) (hu : Universal M) (x : Bool) {δ : ℝ} (hd : 0 < δ) :
    ∃ α, Joint w α ∧ ∀ N : ℕ, ∃ n ≥ N, raw M α n < δ ∧ normalized M α n < δ ∧ α n = x := by
  let u := { w with x := x }
  obtain ⟨α,hw,hf⟩ := Masked.joint_simultaneous (system u) hu hd
  refine ⟨α,hw,fun N => ?_⟩
  obtain ⟨n,hn,h₁,h₂,hx,_⟩ := hf N
  exact ⟨n,hn,h₁,h₂,hx⟩

/-- Supremum of the limsup of the smaller simultaneous undershoot.
The supremum varies over histories; no single history attains it. -/
theorem joint_sharp (w : Bias) (hu : Universal M) :
    IsLUB (gaps w M) (max w.p (1-w.p)) ∧ max w.p (1-w.p) ∉ gaps w M := by
  let u := { w with x := decide (1-w.p ≤ w.p) }
  have hm : chance u.p u.x = max u.p (1-u.p) := by
    change (if decide (1-w.p ≤ w.p) then w.p else 1-w.p) = max w.p (1-w.p)
    simp only [decide_eq_true_eq]; split
    · exact (max_eq_left ‹_›).symm
    · exact (max_eq_right (le_of_not_ge ‹_›)).symm
  exact gap_lub u hu hm (fun _ h => WeakTwo.random h.1) (fun _ hd => joint_simultaneous u hu u.x hd)

/-- The sole source data are the two lower names for p and 1−p and the
strict probability bounds. The certificate is uniform in the predictor. -/
theorem bernoulli_joint {p : ℝ} (hp : Lower (chance p)) (h₀ : 0 < p) (h₁ : p < 1) :
    ∃ w : Bias, w.p = p ∧ ∀ M, Universal M →
    (∀ x : Bool, ∀ δ : ℝ, 0 < δ → ∃ α, Joint w α ∧ ∀ N : ℕ, ∃ n ≥ N,
      raw M α n < δ ∧ normalized M α n < δ ∧ α n = x) ∧
    (∀ α, Joint w α → ∃ b : ℝ, 0 < b ∧ ∀ n, b ≤ raw M α n ∧ raw M α n ≤ normalized M α n) ∧
    IsLUB (gaps w M) (max p (1-p)) ∧ max p (1-p) ∉ gaps w M := by
  obtain ⟨w,rfl,_⟩ := bias_exists hp h₀ h₁ true
  exact ⟨w,rfl,fun _ hu => ⟨fun x _ hd => joint_simultaneous w hu x hd,
    fun _ h => common_floor (WeakTwo.random h.1) hu, joint_sharp w hu⟩⟩

#print axioms joint_simultaneous
#print axioms joint_sharp
#print axioms bernoulli_joint
end UniversalPrior.Weighted
