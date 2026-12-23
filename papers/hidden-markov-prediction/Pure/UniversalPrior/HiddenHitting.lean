import Pure.UniversalPrior.HiddenDiffuse
import Pure.UniversalPrior.HiddenEntry

/-! Exact mass, including mixtures with overlapping observed supports.
Count an initial state already in a splitting terminal class at time zero.
Every later entrance is charged once, by its first entrance time. -/
namespace UniversalPrior.Hidden
open MeasureTheory Weak Filter Finset
open scoped Classical Topology
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

theorem diffuse_closed (s : S) (hc : Closed c s) :
    diffuse (fromState c s) = if Split c s then 1 else 0 := by
  split
  · next hs =>
    have := component_diffuse c hc hs
    let ν := coin (fromState c s)
    have zero := (countable_pointAtoms ν).measure_zero ν
    unfold diffuse
    rw [probReal_compl_eq_one_sub (countable_pointAtoms _).measurableSet,
      (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr zero,sub_zero]
  · next hs =>
    refine le_antisymm (le_of_not_gt fun h => ?_) measureReal_nonneg
    obtain ⟨t,⟨x,hx⟩,_,ht⟩ := (branch_iff_diffuse (fromState c s)).mpr h
    rw [flow_from] at hx
    simp only [Split,future,kernel_from] at ht
    exact hs (split_pull c ⟨x,hx⟩ ht)

theorem diffuse_hasSum : HasSum (firstEntry c) (diffuse c) := by
  rw [diffuse_initial]
  exact firstEntry_hasSum c (fun s => diffuse (fromState c s)) (fun _ => measureReal_nonneg)
    (diffuse_closed c) (diffuse_step c)

theorem diffuse_eq_hitting : (coin c).real (pointAtoms (coin c))ᶜ = ∑' n, firstEntry c n :=
  (diffuse_hasSum c).tsum_eq.symm

theorem hitBefore_tendsto : Tendsto (hitBefore c) atTop (𝓝 (diffuse c)) :=
  (diffuse_hasSum c).tendsto_sum_nat

theorem firstEntry_eq (n : ℕ) : firstEntry c n = hitBefore c (n+1) - hitBefore c n := by
  rw [hitBefore,hitBefore,sum_range_succ,add_sub_cancel_left]

#print axioms diffuse_eq_hitting
#print axioms hitBefore_tendsto
#print axioms firstEntry_eq
end UniversalPrior.Hidden
