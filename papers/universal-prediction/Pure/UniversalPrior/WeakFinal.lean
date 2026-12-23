import Pure.UniversalPrior.SchnorrFinal

/-! Lattimore–Hutter, journal §7, question 2 for weak 2-randomness.
Both predictions concern the actual next bit. The threshold is chosen
before the path; each individual witness has a strictly positive floor. -/
namespace UniversalPrior.Weak
open Filter
open scoped Topology
variable {M : Word → ℝ}

/-- One history, one infinite set of positions, both forecasts below δ. -/
theorem simultaneous (hu : Universal M) {δ : ℝ} (hd : 0 < δ) :
    ∃ α, WeakTwo α ∧ ∀ N : ℕ, ∃ n ≥ N, raw M α n < δ ∧ normalized M α n < δ := by
  obtain ⟨α,hw,_,_,h⟩ := joint_simultaneous hu hd
  exact ⟨α,hw,h⟩

/-- The infimum over weakly 2-random histories is zero and unattained. -/
theorem sharp (hu : Universal M) {δ : ℝ} (hd : 0 < δ) :
    ∃ α, WeakTwo α ∧ 0 < liminf (raw M α) atTop ∧ liminf (raw M α) atTop < δ ∧
      0 < liminf (normalized M α) atTop ∧ liminf (normalized M α) atTop < δ := by
  obtain ⟨α,hw,_,_,h⟩ := joint_sharp hu hd
  exact ⟨α,hw,h⟩

/-- Even allowing the choice of raw versus normalized to depend on the
history cannot make a universal predictor converge on all weakly 2-randoms. -/
theorem question_two : ¬ ∃ M, Universal M ∧ ∀ α, WeakTwo α →
    Tendsto (raw M α) atTop (𝓝 (1/2)) ∨ Tendsto (normalized M α) atTop (𝓝 (1/2)) := by
  rintro ⟨M,hu,h⟩
  exact joint_question_two ⟨M,hu,fun α hw _ _ => h α hw⟩

#print axioms simultaneous
#print axioms sharp
#print axioms question_two
end UniversalPrior.Weak
