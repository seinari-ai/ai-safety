import Pure.UniversalPrior.HiddenSystem
import Pure.UniversalPrior.HiddenMixture
import Pure.UniversalPrior.HiddenDeterministic
import Pure.UniversalPrior.ConditionalMerge
import Pure.UniversalPrior.Existence

/-! Observable branching in an accessible closed class is exactly the
obstruction. The error gap is chosen before the universal prior, the target
bit, the tolerance and the jointly random history. -/
namespace UniversalPrior.Hidden
open Weak Filter Finset
open scoped Topology
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S) {M : Word → ℝ}

/-- Both forecasts undershoot the actual next-bit chance by a fixed amount,
and the observed source keeps both bits possible by that same margin. -/
def Miss (M : Word → ℝ) (x : Bool) (ε δ : ℝ) (α : Path) (n : ℕ) : Prop :=
  raw M α n < δ ∧ normalized M α n < δ ∧ α n = x ∧
  ε < raw (law c) α n - raw M α n ∧ ε < raw (law c) α n - normalized M α n ∧
  ε < raw (law c) α n ∧ raw (law c) α n < 1-ε

private theorem between {μ : Word → ℝ} (h : Source μ) {α : Path} (hr : MuRandom μ α)
    {a : ℝ} {n : ℕ} (hb : Both μ a (pref α n)) :
    a ≤ raw μ α n ∧ raw μ α n ≤ 1-a := by
  rw [raw,pref_succ,le_div_iff₀ (hr.support n),div_le_iff₀ (hr.support n)]
  refine ⟨hb _,?_⟩
  cases α n <;> linarith only [hb true,hb false,h.step (pref α n)]

/-- Every observable prefix reaching this class admits witnesses, with one
common gap for all such prefixes. The rotation of the cut stays hidden. -/
theorem joint_simultaneous {s : S} (hc : Closed c s) (hs : Split c s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : Word, 0 < flow c y s → ∀ M, Universal M →
    ∀ x : Bool, ∀ δ : ℝ, 0 < δ → ∃ α, Masked.Joint (coin c) α ∧ α ∈ Weak.cyl y ∧
      ∀ N : ℕ, ∃ n ≥ N, Miss c M x ε δ α n := by
  obtain ⟨t,⟨z,hz⟩,a,ha,sys⟩ := system_exists c hc hs
  refine ⟨a/4,by positivity,fun y hy M hu x δ hd => ?_⟩
  let p := y++z
  have hp : 0 < flow c p t := by
    rw [show p = y++z from rfl,flow_append]
    exact (mul_pos hy hz).trans_le (single_le_sum (f := fun u => flow c y u * kernel c u z t)
      (fun u _ => mul_nonneg (flow_nonneg _ _ _) (kernel_nonneg _ _ _ _)) (mem_univ s))
  obtain ⟨w,hν,hx,hg⟩ := sys x
  obtain ⟨β,hj,hit⟩ := Masked.joint_simultaneous w (hu.shift p) (show 0 < min δ (a/4) by positivity)
  rw [hν] at hj
  have hr := CylinderLaw.random (ν := coin (fromState c t)) (cyl_mass _) (source _) hj.1
  have merge := (source c).merge (source (fromState c t)) p hp
    (fun u => by rw [law_from]; exact dominate c p t u) hr
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp merge) (a/4) (by positivity))
  refine ⟨prepend p β,(joint_mixture c hp hj).1,sub_cyl (List.prefix_append y z) ?_,fun N => ?_⟩
  · change pref (prepend p β) p.length = p
    simpa [pref] using pref_prepend p β 0
  obtain ⟨n,hn,h₁,h₂,hb,_,good⟩ := hit (max N K)
  rw [hg] at good
  obtain ⟨lo,hi⟩ := between (source _) hr good
  have e := hK n (by omega)
  rw [Real.dist_eq,sub_zero,abs_lt] at e
  obtain ⟨u,u'⟩ := lt_min_iff.mp h₁
  obtain ⟨v,v'⟩ := lt_min_iff.mp h₂
  refine ⟨p.length+n,by omega,?_⟩
  unfold Miss
  rw [raw_shift M,normalized_shift M,prepend_add]
  exact ⟨u,v,hb.trans hx,by linarith,by linarith,by linarith,by linarith⟩

theorem joint_iff (hu : Universal M) : Branch c ↔
    ∀ x : Bool, ∀ δ : ℝ, 0 < δ → ∃ α, Masked.Joint (coin c) α ∧
      ∀ N : ℕ, ∃ n ≥ N, raw M α n < δ ∧ normalized M α n < δ ∧ α n = x := by
  constructor
  · rintro ⟨s,⟨y,hy⟩,hc,hs⟩ x δ hd
    obtain ⟨_,_,h⟩ := joint_simultaneous c hc hs
    obtain ⟨α,hα,_,hf⟩ := h y hy M hu x δ hd
    refine ⟨α,hα,fun N => ?_⟩
    obtain ⟨n,hn,u,v,hx,_⟩ := hf N
    exact ⟨n,hn,u,v,hx⟩
  · intro h
    by_contra bad
    obtain ⟨α,hα,hf⟩ := h true (1/2) (by norm_num)
    have hr := CylinderLaw.random (ν := coin c) (cyl_mass _) (source _) hα.1
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((deterministic c bad hu hr).1.eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))
    obtain ⟨n,hn,h₁,_⟩ := hf N
    exact h₁.not_ge (hN n hn).le

theorem gap_iff : Branch c ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ M, Universal M →
    ∀ x : Bool, ∀ δ : ℝ, 0 < δ → ∃ α, Masked.Joint (coin c) α ∧
      ∀ N : ℕ, ∃ n ≥ N, Miss c M x ε δ α n := by
  constructor
  · rintro ⟨s,⟨y,hy⟩,hc,hs⟩
    obtain ⟨ε,he,h⟩ := joint_simultaneous c hc hs
    refine ⟨ε,he,fun M hu x δ hd => ?_⟩
    obtain ⟨α,hα,_,hf⟩ := h y hy M hu x δ hd
    exact ⟨α,hα,hf⟩
  · rintro ⟨ε,_,h⟩
    obtain ⟨U,hu⟩ := universal_exists
    refine (joint_iff c hu).mpr fun x δ hd => ?_
    obtain ⟨α,hα,hf⟩ := h U hu x δ hd
    refine ⟨α,hα,fun N => ?_⟩
    obtain ⟨n,hn,u,v,hx,_⟩ := hf N
    exact ⟨n,hn,u,v,hx⟩

#print axioms joint_simultaneous
#print axioms joint_iff
#print axioms gap_iff
end UniversalPrior.Hidden
