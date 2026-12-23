import Pure.UniversalPrior.RawAtomless
import Pure.UniversalPrior.Harmonic

/-! A raw forecast can miss by almost a full unit on a history where its
normalization converges. Each threshold is fixed before choosing the history. -/
namespace UniversalPrior
open Filter
open scoped Topology
variable {μ M : Word → ℝ} {α : ℕ → Bool}

theorem minority_eq (hμ : Source μ) (hr : MuRandom μ α) (n : ℕ) :
    minority μ α n = min (raw μ α n) (1 - raw μ α n) := by
  have add : μ (pref α n ++ [false]) / μ (pref α n) +
      μ (pref α n ++ [true]) / μ (pref α n) = 1 := by
    rw [← add_div,hμ.step,div_self (hr.support n).ne']
  unfold minority raw
  rw [pref_succ]
  cases α n
  · rw [← eq_sub_of_add_eq' add]
  · rw [← eq_sub_of_add_eq add,min_comm]

/-- The bit observed at the repeated undershoot is within t of the larger
conditional probability. The same witness works for both strict estimates. -/
theorem raw_atomless_max (hμ : Source μ) (ha : Atomless μ) (hu : Universal M)
    {t : ℝ} (ht : 0 < t) :
    ∃ α, MuRandom μ α ∧ ∀ N, ∃ n ≥ N, raw M α n < t ∧ 1 - minority μ α n - t < raw μ α n := by
  obtain ⟨α,hr,h⟩ := raw_atomless_small hμ ha hu (half_pos ht)
  refine ⟨α,hr,fun N => ?_⟩
  obtain ⟨n,hn,hl,hh⟩ := h N
  refine ⟨n,hn,hl.trans (half_lt_self ht),?_⟩
  rw [minority_eq hμ hr n]
  rcases le_total (raw μ α n) (1 - raw μ α n) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- Every computable atomless source with vanishing minority along its
random histories separates the two forecasts at every fixed gap below one. -/
theorem raw_normalized_separation (hμ : Source μ) (ha : Atomless μ)
    (hv : ∀ α, MuRandom μ α → Tendsto (minority μ α) atTop (𝓝 0))
    (hu : Universal M) {δ : ℝ} (hd : δ < 1) :
    ∃ α, MuRandom μ α ∧ MuTests μ α ∧
      Tendsto (fun n => normalized M α n - raw μ α n) atTop (𝓝 0) ∧
      ∀ N, ∃ n ≥ N, raw M α n + δ < raw μ α n := by
  let t := (1-δ)/3
  have ht : 0 < t := by unfold t; linarith
  obtain ⟨α,hr,h⟩ := raw_atomless_max hμ ha hu ht
  have hm := hv α hr
  have he := hr.passesTests hμ
  refine ⟨α,hr,he,normalized_of_tests hμ hu he hm,fun N => ?_⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hm.eventually (gt_mem_nhds ht))
  obtain ⟨n,hn,hl,hh⟩ := h (max N K)
  obtain ⟨hn,hk⟩ := max_le_iff.mp hn
  have hp : minority μ α n < t := hK n hk
  unfold t at hp hl hh
  exact ⟨n,hn,by linarith only [hp,hl,hh]⟩

theorem Harmonic.separation (hu : Universal M) {δ : ℝ} (hd : δ < 1) :
    ∃ α, MuRandom Harmonic.law α ∧ MuTests Harmonic.law α ∧
      Tendsto (fun n => normalized M α n - raw Harmonic.law α n) atTop (𝓝 0) ∧
      ∀ N, ∃ n ≥ N, raw M α n + δ < raw Harmonic.law α n :=
  raw_normalized_separation Harmonic.source Harmonic.atomless (fun α _ => Harmonic.vanishing α) hu hd

#print axioms raw_normalized_separation
#print axioms Harmonic.separation
end UniversalPrior
