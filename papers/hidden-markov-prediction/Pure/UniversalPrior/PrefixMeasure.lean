import Pure.UniversalPrior.PrefixPath
import Pure.UniversalPrior.WeakGuard
open MeasureTheory Filter
open scoped Topology
namespace UniversalPrior
open Weak

theorem continuous_prepend (y : Word) : Continuous (prepend y) := by
  apply continuous_pi; intro n
  by_cases h : n < y.length
  · simp only [prepend,dif_pos h]; exact continuous_const
  · simp only [prepend,dif_neg h]; exact continuous_apply _

private theorem cylinder_inside {U : Set Path} (ho : IsOpen U) (y : Word) (β : Path) (hb : prepend y β ∈ U) :
    ∃ n, Weak.cyl (y++pref β n) ⊆ U := by
  by_contra! bad
  choose γ hγ hn using fun n => Set.not_subset.mp (bad n)
  have t : Tendsto γ atTop (𝓝 (prepend y β)) := by
    apply tendsto_pi_nhds.mpr; intro i
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop i] with n hi
    have he := hγ n
    rw [← pref_prepend] at he
    simpa [pref] using cyl_iff.mp he i (by simp [pref]; omega)
  obtain ⟨n,h⟩ := (t.eventually (ho.mem_nhds hb)).exists
  exact hn n h

variable {ν μ : Measure Path} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

/-- A component can be dominated with any positive weight, including
strictly less than the prefix mass when a hidden state is uncertain. -/
theorem pull_le (y : Word) {d : ℝ} (hp : 0 < d)
    (hm : ∀ z, μ.real (Weak.cyl z) * d ≤ ν.real (Weak.cyl (y++z)))
    (A : Set Path) : μ.real (prepend y ⁻¹' A) * d ≤ ν.real A := by
  by_contra! lt
  let ε := μ.real (prepend y ⁻¹' A) * d - ν.real A
  have hε : 0 < ε := sub_pos.mpr lt
  obtain ⟨U,sub,ho,hu⟩ := A.exists_isOpen_lt_add (measure_ne_top ν A) (ENNReal.ofReal_pos.mpr hε).ne'
  have ub := (ENNReal.toReal_lt_toReal (measure_ne_top ν U) (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν A,ENNReal.ofReal_ne_top⟩)).mpr hu
  rw [ENNReal.toReal_add (measure_ne_top ν A) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hε.le] at ub
  let S := fun z : Word => ν.real (U ∩ Weak.cyl (y++z))
  have hs : Semimeasure S := by
    refine ⟨fun _ => measureReal_nonneg,(measureReal_mono (Set.subset_univ _)).trans (by simp [Measure.real]),fun x => ?_⟩
    have dis : Disjoint (U ∩ Weak.cyl (y++(x++[false]))) (U ∩ Weak.cyl (y++(x++[true]))) := by
      apply Set.disjoint_left.mpr; intro α ha hb
      have a := ha.2; have b := hb.2
      simp only [Weak.cyl,Set.mem_ofPred_eq,List.length_append,List.length_singleton] at a b
      simp [a] at b
    unfold S; rw [← measureReal_union dis (ho.measurableSet.inter (cyl_clopen _).isOpen.measurableSet)]
    exact measureReal_mono (Set.union_subset (Set.inter_subset_inter_right _ (sub_cyl (by simp [← List.append_assoc])))
      (Set.inter_subset_inter_right _ (sub_cyl (by simp [← List.append_assoc]))))
  let D := fun z : Word => Weak.cyl (y++z) ⊆ U
  have hsub : prepend y ⁻¹' A ⊆ opens D := by
    intro β hβ
    obtain ⟨n,hn⟩ := cylinder_inside ho y β (sub hβ)
    exact ⟨_,hn,by simp [Weak.cyl,pref]⟩
  have eq : d * μ.real (opens D) ≤ S [] := by
    apply CylinderLaw.quote_union (ν := μ) (fun _ => rfl) hs hp
    intro z hz; refine ⟨List.nil_prefix,?_⟩
    unfold S; rw [Set.inter_eq_self_of_subset_right hz,mul_comm]; exact hm z
  have hi := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hp.le).trans (eq.trans (measureReal_mono Set.inter_subset_left))
  rw [mul_comm] at hi
  change ν.real U < ν.real A + ε at ub
  unfold ε at ub; linarith

#print axioms pull_le
end UniversalPrior
