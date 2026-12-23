import Pure.ControlledObservable
import Pure.StateJoint
import Pure.ControlledThree

/-! The sharp expected-length equivalent for each fixed target error.
First take the small-signal limit at fixed comparison slack, then remove
that slack. The same sequence of experiments works for every tolerance. -/
namespace Controlled.State
open Filter Topology Machine Coin Real Modes Sharp
noncomputable section
variable {d e : ℕ} {ε : ℝ}

theorem Family.equivalent (f : Family d e) (he : 0 < ε) (hf : ε < 1/2) :
    Tendsto (fun i => (f.τ i)^2 * minimax (f.P i) (f.Q i) ε) atTop
      (𝓝 ((1-2*ε)*log ((1-ε)/ε)/2)) := by
  apply observable_limit (S := fun _ => S d) (U := fun _ => S e) (P:=f.P) (Q:=f.Q) f.tends _ he hf
  intro δ p q
  refine ⟨fun _ => d+e,fun _ => 0,?_,tendsto_const_nhds,?_⟩
  · simpa using (f.tends.pow 2).mul_const ((d+e:ℕ):ℝ)
  filter_upwards [f.both p q] with i h
  have g := h.1
  have t := mul_pos (show 0 < 1+δ by linarith) g.positive
  exact ⟨g.positive,g.small,⟨_,g.forward.budget t g.small (info_upper t g.small),le_rfl⟩,
    ⟨_,reach_all g.reverse⟩⟩

/-- One sequence per pair of positive sizes works at every fixed error.
Each first length-(d+e+1) word has absolute gap τ/2^(d+e). -/
theorem sharp_expected (d e : ℕ) : ∃ f : Family d e, ∀ ε : ℝ, 0 < ε → ε < 1/2 →
    Tendsto (fun i => (f.τ i)^2 * minimax (f.P i) (f.Q i) ε) atTop
      (𝓝 ((1-2*ε)*log ((1-ε)/ε)/2)) := by
  obtain ⟨f⟩ := family d e
  exact ⟨f,fun _ => f.equivalent⟩

#print axioms Family.equivalent
#print axioms sharp_expected
end
end Controlled.State
