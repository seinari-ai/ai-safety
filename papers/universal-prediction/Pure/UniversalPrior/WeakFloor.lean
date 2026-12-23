import Pure.UniversalPrior.WeakGuard
import Pure.UniversalPrior.RawObstruction

/-! A threshold tending to zero requires changing the weakly 2-random
history. Convert the fair binary product measure to prefix capital bounds. -/
namespace UniversalPrior.Weak
open MeasureTheory
variable {M : Word → ℝ} {α : Path}

theorem CylinderLaw.random {ν : Measure Path} [IsProbabilityMeasure ν] {μ : Word → ℝ}
    (hcyl : ∀ x, ν.real (cyl x) = μ x) (hμ : Source μ)
    (hw : ∀ U : ℕ → Word → Prop, REPred (fun z : ℕ × Word => U z.1 z.2) →
       ν.real (⋂ n, opens (U n)) = 0 → ∃ n, α ∉ opens (U n)) : MuRandom μ α := by
  intro S hs hl
  let U (i : ℕ) (x : Word) := (2:ℝ)^i * μ x < S x
  have hz : ν.real (⋂ i, opens (U i)) = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) measureReal_nonneg
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (1 / ν.real (⋂ i, opens (U i)))
      (show (1:ℝ) < 2 by norm_num)
    have hb : (2:ℝ)^i * ν.real (opens (U i)) ≤ S [] :=
      quote_union hcyl hs (by positivity) fun y hy => ⟨List.nil_prefix,hy.le⟩
    exact ((div_lt_iff₀ h).mp hi).not_ge ((mul_le_mul_of_nonneg_left
      (measureReal_mono (Set.iInter_subset (fun j => opens (U j)) i)) (by positivity)).trans (hb.trans hs.root))
  obtain ⟨i,hi⟩ := hw U (hμ.re_threshold hl) hz
  refine ⟨2^i,by positivity,fun n => le_of_not_gt fun h => hi ⟨pref α n,h,?_⟩⟩
  change pref α (pref α n).length = pref α n
  rw [show (pref α n).length = n from List.length_ofFn]

theorem WeakTwo.random (hw : WeakTwo α) : MuRandom FairCoin.law α :=
  CylinderLaw.random (ν := coin) cyl_mass FairCoin.source hw

/-- In particular neither forecast can have liminf zero on a fixed witness. -/
theorem WeakTwo.floor (hw : WeakTwo α) (hu : Universal M) :
    ∃ b : ℝ, 0 < b ∧ ∀ n, b ≤ raw M α n ∧ raw M α n ≤ normalized M α n := by
  obtain ⟨hm,hl,hd⟩ := universal_iff.mp hu
  obtain ⟨c,hc,hlo⟩ := hd FairCoin.law FairCoin.source.semi FairCoin.source.lower
  obtain ⟨C,hC,hhi⟩ := hw.random M hm hl
  refine ⟨c/(2*C),by positivity,fun n => ⟨FairCoin.raw_lower hw.random hu hlo hhi n,?_⟩⟩
  exact div_le_div_of_nonneg_left (hm.nonneg _) (add_pos (hu.pos _) (hu.pos _)) (hm.step _)

#print axioms WeakTwo.floor
end UniversalPrior.Weak
