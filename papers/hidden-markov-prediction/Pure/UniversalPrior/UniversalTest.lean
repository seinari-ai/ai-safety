import Pure.UniversalPrior.WeakGuard
import Pure.UniversalPrior.Existence

/-! A single enumerable threshold test covers every nonrandom history
including histories with a zero-mass prefix. -/
namespace UniversalPrior.Weak.CylinderLaw
open MeasureTheory

theorem universal_test {μ : Word → ℝ} {ν : Measure Path} [IsProbabilityMeasure ν]
    (hcyl : ∀ x, ν.real (cyl x) = μ x) (hμ : Source μ) :
    ∃ U : ℕ → Word → Prop, REPred (fun z : ℕ × Word => U z.1 z.2) ∧
      (∀ j, ν.real (opens (U j)) ≤ 1 / (2:ℝ)^j) ∧
      ∀ α, α ∉ ⋂ j, opens (U j) ↔ MuRandom μ α := by
  obtain ⟨V,hV⟩ := universal_exists
  let U (j : ℕ) (x : Word) := (2:ℝ)^j * μ x < V x
  refine ⟨U,hμ.re_threshold (universal_iff.mp hV).2.1,fun j => ?_,fun α => ⟨fun avoid => ?_,fun hr all => ?_⟩⟩
  · rw [le_div_iff₀' (by positivity)]
    exact (CylinderLaw.quote_union hcyl hV.1 (by positivity)
      (A := U j) (u := []) fun x hx => ⟨List.nil_prefix,hx.le⟩).trans hV.1.root
  · simp only [Set.mem_iInter,not_forall] at avoid
    obtain ⟨j,hj⟩ := avoid
    apply (muRandom_iff hV).mpr
    refine ⟨1/((2:ℝ)^j+1),by positivity,fun n => ?_⟩
    have hb : V (pref α n) ≤ (2:ℝ)^j * μ (pref α n) := by
      refine le_of_not_gt fun t => hj ⟨pref α n,t,?_⟩
      change pref α (pref α n).length = pref α n; simp [pref]
    have hp := hV.pos (pref α n)
    have hl := pos_of_mul_pos_right (hp.trans_le hb) (by positivity)
    rw [div_lt_div_iff₀ (by positivity) hp]; linarith
  · obtain ⟨C,_,bound⟩ := hr V hV.1 (universal_iff.mp hV).2.1
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 2 by norm_num)
    obtain ⟨x,hx,he⟩ := Set.mem_iInter.mp all j
    have h := bound x.length
    rw [show pref α x.length = x from he] at h
    exact hx.not_ge (h.trans (mul_le_mul_of_nonneg_right hj.le (hμ.nonneg x)))

#print axioms universal_test
end UniversalPrior.Weak.CylinderLaw
