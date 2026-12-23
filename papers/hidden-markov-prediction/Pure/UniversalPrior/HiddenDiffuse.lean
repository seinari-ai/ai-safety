import Pure.UniversalPrior.HiddenIntrinsic

/-! Diffuse mass is affine under finite mixtures, even when the components
share atoms. Remove a common countable set containing all component atoms. -/
namespace UniversalPrior.Hidden
open Weak MeasureTheory Finset
open scoped Classical

variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

noncomputable def diffuse := (coin c).real (pointAtoms (coin c))ᶜ

private theorem remove (ν : Measure Path) [IsProbabilityMeasure ν] {A : Set Path}
    (ha : A.Countable) (hs : pointAtoms ν ⊆ A) : ν.real Aᶜ = ν.real (pointAtoms ν)ᶜ := by
  have h : ν (A \ pointAtoms ν) = 0 := by
    have e : A \ pointAtoms ν = ⋃ α ∈ A \ pointAtoms ν, {α} := by ext; simp
    rw [e,measure_biUnion_null_iff (ha.mono Set.sdiff_subset)]
    exact fun α hα => le_antisymm (le_of_not_gt hα.2) bot_le
  have hz := (measureReal_eq_zero_iff (measure_ne_top ν _)).mpr h
  rw [measureReal_sdiff hs (countable_pointAtoms ν).measurableSet] at hz
  rw [probReal_compl_eq_one_sub ha.measurableSet,
    probReal_compl_eq_one_sub (countable_pointAtoms ν).measurableSet,sub_eq_zero.mp hz]

private theorem mixture {I : Type} [Fintype I] (w : I → ℝ) (y : I → Word) (s : I → S)
    (hn : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) (ν : Measure Path) [IsProbabilityMeasure ν]
    (hc : ∀ z, ν.real (Weak.cyl z) = ∑ i, w i * (coin (fromState c (s i))).real
      (prepend (y i) ⁻¹' Weak.cyl z)) :
    ν.real (pointAtoms ν)ᶜ = ∑ i, w i * diffuse (fromState c (s i)) := by
  let P := fun i => coin (fromState c (s i))
  let Q := ∑ i, ENNReal.ofReal (w i) • (P i).map (prepend (y i))
  have eq (A : Set Path) (ha : MeasurableSet A) :
      Q A = ENNReal.ofReal (∑ i, w i * (P i).real (prepend (y i) ⁻¹' A)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hn _) measureReal_nonneg)]
    unfold Q; rw [Measure.finsetSum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Measure.smul_apply,Measure.map_apply (continuous_prepend _).measurable ha,
      ENNReal.ofReal_mul (hn _),Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  have : IsProbabilityMeasure Q := ⟨by rw [eq _ MeasurableSet.univ]; simp [P,hw]⟩
  have real (A : Set Path) (ha : MeasurableSet A) :
      Q.real A = ∑ i, w i * (P i).real (prepend (y i) ⁻¹' A) := by
    rw [Measure.real,eq A ha,ENNReal.toReal_ofReal (sum_nonneg fun _ _ => mul_nonneg (hn _) measureReal_nonneg)]
  have cyl (z) : ν.real (Weak.cyl z) = Q.real (Weak.cyl z) := by
    rw [real _ (cyl_clopen _).isOpen.measurableSet]; exact hc z
  let A := pointAtoms ν ∪ ⋃ i, prepend (y i) '' pointAtoms (P i)
  have ha : A.Countable := (countable_pointAtoms ν).union (Set.countable_iUnion
    (fun i => (countable_pointAtoms _).image _))
  have e : prepend [] = id := by funext α i; simp [prepend]
  have same : ν.real Aᶜ = Q.real Aᶜ := by
    apply le_antisymm
    · simpa only [e,Set.preimage_id,mul_one] using pull_le (μ := ν) (ν := Q) [] zero_lt_one
        (fun z => by simp [cyl]) Aᶜ
    · simpa only [e,Set.preimage_id,mul_one] using pull_le (μ := Q) (ν := ν) [] zero_lt_one
        (fun z => by simp [cyl]) Aᶜ
  rw [← remove ν ha Set.subset_union_left,same,real _ ha.measurableSet.compl]
  refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
  have inj : Function.Injective (prepend (y i)) := by
    intro α β h; funext n; simpa using congrFun h ((y i).length+n)
  rw [Set.preimage_compl]
  exact remove (P i) (ha.preimage inj) fun α h => Or.inr (Set.mem_iUnion.mpr ⟨i,α,h,rfl⟩)

theorem diffuse_initial : diffuse c = ∑ s, c.initial s * diffuse (fromState c s) := by
  refine mixture c c.initial (fun _ => []) id (init_nonneg c) c.init_sum (coin c) fun z => ?_
  have e : prepend [] = id := by funext α i; simp [prepend]
  simpa only [e,id,Set.preimage_id,cyl_mass,law_from,flow_nil,List.nil_append] using law_append c [] z

theorem diffuse_step (s : S) : diffuse (fromState c s) =
    ∑ b, ∑ t, c.step s b t * diffuse (fromState c t) := by
  let w := fun i : Bool × S => c.step s i.1 i.2
  have total : ∑ i, w i = 1 := by rw [Fintype.sum_prod_type]; exact c.sum s
  rw [← Fintype.sum_prod_type (fun i : Bool × S => w i * diffuse (fromState c i.2))]
  refine mixture c w (fun i => [i.1]) Prod.snd (fun _ => step_nonneg _ _ _ _) total
    (coin (fromState c s)) fun z => ?_
  cases z with
  | nil =>
    have e : Weak.cyl [] = Set.univ := by ext; simp [Weak.cyl,pref]
    simp [e,total]
  | cons b z =>
    have e (d : Bool) : prepend [d] ⁻¹' Weak.cyl (b::z) = if d = b then Weak.cyl z else ∅ := by
      ext α; change pref (prepend [d] α) (b::z).length = b::z ↔ _
      rw [show (b::z).length = [d].length + z.length by simp [Nat.add_comm],pref_prepend]; by_cases h : d = b <;> simp [Weak.cyl,pref,h]
    rw [cyl_mass,law_from,future_cons,Fintype.sum_prod_type]
    cases b <;> simp [e,w,cyl_mass,law_from]

#print axioms diffuse_initial
#print axioms diffuse_step
end UniversalPrior.Hidden
