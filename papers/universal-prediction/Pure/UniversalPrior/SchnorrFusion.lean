import Pure.UniversalPrior.SchnorrBridge

/-! The positive closed trace need not be computable. Intersecting the
countable families before fusion gives the same history for every test. -/
namespace UniversalPrior.Weak
open MeasureTheory

namespace Relative
variable (ν : Measure Path) [IsProbabilityMeasure ν]

/-- Vanishing geometric bounds suffice; no nesting is needed. -/
theorem geometric_null {U : ℕ → Set Path} (h : ∀ n, ν.real (U n) ≤ 1/(2:ℝ)^n) :
    ν.real (⋂ n, U n) = 0 := by
  refine le_antisymm (le_of_not_gt fun hp => ?_) measureReal_nonneg
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / ν.real (⋂ n, U n)) (show (1:ℝ) < 2 by norm_num)
  have le := (measureReal_mono (Set.iInter_subset U n)).trans (h n)
  exact ((div_lt_iff₀ hp).mp hn).not_ge (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp le)


theorem schnorr_fusion_extra (eff : LowerOpens ν) {S : Set (ℕ → Set Path)} (hs : S.Countable)
    (hk : ∀ U ∈ S, ∀ n, KClosed ν (U n)ᶜ) {H : Set Path} (J : Path → ℕ → Prop)
    (hc : IsClosed H) (hm : 0 < ν.real H)
    (hj : ∀ Q, KClosed ν Q → 0 < ν.real (Q ∩ H) → ∀ N : ℕ, ∃ x : Word,
      0 < ν.real ((Q ∩ H) ∩ cyl x) ∧ ∃ n ≥ N, ∀ α ∈ H ∩ cyl x, J α n) :
    ∃ α, WeakTwo ν α ∧ Schnorr ν α ∧ (∀ U ∈ S, ν.real (⋂ n, U n) = 0 → ∃ n, α ∉ U n) ∧
      ∀ N : ℕ, ∃ n ≥ N, J α n := by
  have hcl (U) (hu : U ∈ {U | SchnorrTest ν U} ∪ S) : ∀ n, KClosed ν (U n)ᶜ :=
    hu.elim (fun h => SchnorrTest.compl ν eff h) (hk U)
  let E := fun (i : ℕ) (α : Path) => ∃ n ≥ i, J α n
  have h (Q) (hq : KClosed ν Q) (hp : 0 < ν.real (Q ∩ H)) (i) :
      ∃ x, 0 < ν.real ((Q ∩ H) ∩ cyl x) ∧ ∀ α ∈ H ∩ cyl x, E i α := by
    obtain ⟨x,hx,n,hn,ha⟩ := hj Q hq hp i
    exact ⟨x,hx,fun α hα => ⟨n,hn,ha α hα⟩⟩
  obtain ⟨α,_,hw,ht,he⟩ := force_extra ν KClosed.isClosed (KClosed.univ ν eff) (KClosed.inter ν)
    (KClosed.cyl ν eff) (kClosed ν eff) ((schnorr_countable ν).union hs) hcl hc hm E h
  exact ⟨α,hw,fun U hu => ht U (.inl hu) (geometric_null ν hu.bound),fun U hu => ht U (.inr hu),he⟩

end Relative

theorem schnorr_fusion {H : Set Path} (J : Path → ℕ → Prop) (hc : IsClosed H) (hm : 0 < mass H)
    (hj : ∀ Q, KClosed Q → 0 < mass (Q ∩ H) → ∀ N : ℕ, ∃ x : Word,
      0 < mass ((Q ∩ H) ∩ cyl x) ∧ ∃ n ≥ N, ∀ α ∈ H ∩ cyl x, J α n) :
    ∃ α, WeakTwo α ∧ Schnorr α ∧ ∀ N : ℕ, ∃ n ≥ N, J α n := by
  obtain ⟨α,hw,hs,_,he⟩ := Relative.schnorr_fusion_extra coin lowerOpens Set.countable_empty (by simp) J hc hm hj
  exact ⟨α,hw,hs,he⟩

#print axioms schnorr_fusion
end UniversalPrior.Weak
