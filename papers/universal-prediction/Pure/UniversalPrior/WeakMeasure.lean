import Pure.UniversalPrior.Weak

/-! Finite fair-coin events, including one late coordinate, and the density
of positive closed sets in cylinders of every sufficiently large depth. -/
namespace UniversalPrior.Weak
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

private def block (s : Finset ℕ) (b : Path) : Set Path :=
  Set.pi (↑s) (fun i => {b i})

private theorem block_clopen (s : Finset ℕ) (b : Path) : IsClopen (block s b) := by
  have he : block s b = ⋂ i ∈ s, (fun α : Path => α i) ⁻¹' {b i} := by
    ext α; simp [block,Set.mem_pi]
  rw [he]
  exact isClopen_biInter_finset fun i _ => (isClopen_discrete _).preimage (continuous_apply i)

private theorem bit_mass (b : Bool) : (bit {b}).toReal = 1/2 := by
  unfold bit
  rw [bernoulliMeasure_apply _ (measurableSet_singleton _)]
  cases b <;> norm_num [unitInterval.symm]

private theorem block_mass (s : Finset ℕ) (b : Path) : mass (block s b) = 1 / (2:ℝ)^s.card := by
  unfold mass Measure.real coin block
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),ENNReal.toReal_prod]
  simp [bit_mass]

theorem cyl_iff {α : Path} {x : Word} : α ∈ cyl x ↔ ∀ i, ∀ hi : i < x.length, α i = x[i] := by
  change List.ofFn (fun i : Fin x.length => α i) = x ↔ _
  constructor
  · intro h i hi
    have H := congrArg (fun l : Word => l[i]?) h
    simpa [hi] using H
  · intro h
    exact List.ext_getElem List.length_ofFn (fun i _ hi => by rw [List.getElem_ofFn]; exact h i hi)

private theorem cyl_eq (x : Word) : cyl x = block (Finset.range x.length) (fun i => x[i]?.getD false) := by
  ext α
  simp only [cyl_iff,block,Set.mem_pi,Finset.mem_coe,Finset.mem_range,Set.mem_singleton_iff]
  exact forall_congr' fun i => forall_congr' fun hi => by simp [hi]

theorem cyl_clopen (x : Word) : IsClopen (cyl x) := by rw [cyl_eq]; exact block_clopen _ _

theorem opens_open (U : Word → Prop) : IsOpen (opens U) := by
  have he : opens U = ⋃ x, ⋃ _ : U x, cyl x := by ext; simp [opens]
  rw [he]; exact isOpen_iUnion fun x => isOpen_iUnion fun _ => (cyl_clopen x).isOpen

theorem cyl_mass (x : Word) : mass (cyl x) = 1 / (2:ℝ)^x.length := by
  rw [cyl_eq,block_mass,Finset.card_range]

theorem forbidden_clopen (h : Hole) : IsClopen (forbidden h) :=
  (cyl_clopen _).inter ((isClopen_discrete {false}).preimage (continuous_apply h.2))

theorem forbidden_mass (h : Hole) (hh : h.1.length ≤ h.2) :
    mass (forbidden h) = mass (cyl h.1)/2 := by
  have he : forbidden h = block (insert h.2 (Finset.range h.1.length)) (fun i => h.1[i]?.getD false) := by
    ext α
    simp [forbidden,cyl_eq,block,Set.mem_pi,List.getElem?_eq_none hh,and_comm]
  rw [he,block_mass,Finset.card_insert_of_notMem (by simpa using hh),Finset.card_range,cyl_mass,
    pow_succ,div_div]

private theorem finite_level (P : Set Path) (n : ℕ) : ((fun α => pref α n) '' P).Finite := by
  apply (Set.finite_range (List.ofFn : (Fin n → Bool) → Word)).subset
  rintro x ⟨α,_,rfl⟩; exact ⟨fun i => α i,rfl⟩

private noncomputable def level (P : Set Path) (n : ℕ) : Finset Word := (finite_level P n).toFinset

private theorem level_iff {P : Set Path} {n : ℕ} {x : Word} :
    x ∈ level P n ↔ ∃ β ∈ P, pref β n = x := (finite_level P n).mem_toFinset

private theorem level_len {P : Set Path} {n : ℕ} {x : Word} (hx : x ∈ level P n) : x.length = n := by
  obtain ⟨β,_,rfl⟩ := level_iff.mp hx; exact List.length_ofFn

private def approx (P : Set Path) (n : ℕ) := ⋃ x ∈ level P n, cyl x

private theorem approx_iff {P : Set Path} {n : ℕ} {α : Path} :
    α ∈ approx P n ↔ ∃ β ∈ P, ∀ i < n, β i = α i := by
  simp only [approx,Set.mem_iUnion,level_iff]
  constructor
  · rintro ⟨x,⟨β,hβ,rfl⟩,h⟩
    refine ⟨β,hβ,fun i hi => ?_⟩
    simpa [pref] using (cyl_iff.mp h i (by simpa [pref] using hi)).symm
  · rintro ⟨β,hβ,h⟩
    refine ⟨_,⟨β,hβ,rfl⟩,cyl_iff.mpr (fun i hi => ?_)⟩
    simpa [pref] using (h i (by simpa [pref] using hi)).symm

private theorem below (P : Set Path) (n : ℕ) : P ⊆ approx P n := by
  intro α hα; exact approx_iff.mpr ⟨α,hα,fun _ _ => rfl⟩

section
variable (ν : Measure Path) [IsProbabilityMeasure ν]
private theorem approx_limit {P : Set Path} (hc : IsClosed P) :
    Tendsto (fun n => ν.real (approx P n)) atTop (𝓝 (ν.real P)) := by
  have he : (⋂ n, approx P n) = P := by
    apply Set.Subset.antisymm _ (Set.subset_iInter (below P))
    intro α hα
    choose β hβ eq using fun n => approx_iff.mp (Set.mem_iInter.mp hα n)
    refine hc.mem_of_tendsto (b := atTop) (f := β) (tendsto_pi_nhds.mpr fun i => ?_) (Eventually.of_forall hβ)
    exact tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨i+1,fun n hn => eq n i hn⟩)
  have ha : Antitone (approx P) := by
    intro n m h α hm
    obtain ⟨β,hβ,hb⟩ := approx_iff.mp hm
    exact approx_iff.mpr ⟨β,hβ,fun i hi => hb i (hi.trans_le h)⟩
  have ho (n) : IsOpen (approx P n) := isOpen_iUnion fun x => isOpen_iUnion fun _ => (cyl_clopen x).isOpen
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun n => (ho n).measurableSet.nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [he] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

/-- Every sufficiently fine resolution contains a cylinder whose relative
ν.real in P exceeds the prescribed fraction. -/
theorem density_for {P : Set Path} (hc : IsClosed P) (hp : 0 < ν.real P)
    {r : ℝ} (hr : r < 1) :
    ∃ N, ∀ n ≥ N, ∃ x : Word, x.length = n ∧ r * ν.real (cyl x) < ν.real (P ∩ cyl x) := by
  have ht := (approx_limit ν hc).const_mul r
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (mul_lt_of_lt_one_left hp hr)))
  refine ⟨N,fun n hn => ?_⟩
  by_contra! bad
  have hd : (↑(level P n) : Set Word).PairwiseDisjoint cyl := by
    rw [Set.pairwiseDisjoint_iff]
    rintro x hx y hy ⟨α,hx',hy'⟩
    change pref α x.length = x at hx'
    change pref α y.length = y at hy'
    rw [level_len hx] at hx'
    rw [level_len hy] at hy'
    exact hx'.symm.trans hy'
  apply (hN n hn).not_ge
  change ν.real P ≤ r * ν.real (approx P n)
  calc
    ν.real P = ν.real (P ∩ approx P n) := congrArg ν.real (Set.inter_eq_self_of_subset_left (below P n)).symm
    _ ≤ ∑ x ∈ level P n, ν.real (P ∩ cyl x) := by
      rw [approx,Set.inter_iUnion₂]; exact measureReal_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ level P n, r * ν.real (cyl x) := Finset.sum_le_sum fun x hx => bad x (level_len hx)
    _ = r * ν.real (approx P n) := by
      rw [← Finset.mul_sum,approx,measureReal_biUnion_finset hd (fun x _ => (cyl_clopen x).isOpen.measurableSet)]

end

theorem density_above {P : Set Path} (hc : IsClosed P) (hp : 0 < mass P)
    {r : ℝ} (hr : r < 1) :
    ∃ N, ∀ n ≥ N, ∃ x : Word, x.length = n ∧ r * mass (cyl x) < mass (P ∩ cyl x) :=
  density_for coin hc hp hr

theorem density {P : Set Path} (hc : IsClosed P) (hp : 0 < mass P) :
    ∃ N, ∀ n ≥ N, ∃ x : Word, x.length = n ∧ 3/4 * mass (cyl x) < mass (P ∩ cyl x) :=
  density_above hc hp (by norm_num)

#print axioms density

def zeros (n k : ℕ) : Set Path := {α | ∀ j, n ≤ j → j < n + k → α j = false}

theorem zeros_clopen (n k : ℕ) : IsClopen (zeros n k) := by
  have e : zeros n k = block (Finset.Ico n (n+k)) (fun _ => false) := by
    ext; simp [zeros,block,Set.mem_pi]
  rw [e]; exact block_clopen _ _

theorem zeros_mass {x : Word} {n : ℕ} (h : x.length ≤ n) (k : ℕ) :
    mass (cyl x ∩ zeros n k) = 1/(2:ℝ)^k * mass (cyl x) := by
  have e : cyl x ∩ zeros n k = block (Finset.range x.length ∪ Finset.Ico n (n+k))
      (fun i => x[i]?.getD false) := by
    ext α
    simp only [cyl_eq,zeros,Set.mem_inter_iff,Set.mem_ofPred_eq,block,Set.mem_pi,Finset.mem_coe,
      Finset.mem_union,Finset.mem_range,Finset.mem_Ico,Set.mem_singleton_iff]
    constructor
    · rintro ⟨hl,hr⟩ i (hi|⟨hi,hk⟩)
      · exact hl i hi
      · simpa [List.getElem?_eq_none (h.trans hi)] using hr i hi hk
    · intro hs
      exact ⟨fun i hi => hs i (.inl hi),fun i hi hk => by
        simpa [List.getElem?_eq_none (h.trans hi)] using hs i (.inr ⟨hi,hk⟩)⟩
  have dis : Disjoint (Finset.range x.length) (Finset.Ico n (n+k)) := by
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      (Finset.mem_range.mp hi).not_ge (h.trans (Finset.mem_Ico.mp hj).1)
  rw [e,block_mass,Finset.card_union_of_disjoint dis,Finset.card_range,Nat.card_Ico,
    Nat.add_sub_cancel_left,cyl_mass,pow_add]; ring

theorem union_of_hasSum (ν : Measure Path) [IsProbabilityMeasure ν] {f : ℕ → ℝ} {b : ℝ} {A : ℕ → Set Path}
    (hs : HasSum f b) (ha : ∀ n, ν.real (A n) ≤ f n) : ν.real (⋃ n, A n) ≤ b := by
  have hp (n) : 0 ≤ f n := measureReal_nonneg.trans (ha n)
  apply ENNReal.toReal_le_of_le_ofReal (hs.nonneg hp)
  refine (measure_iUnion_le _).trans ?_
  rw [← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg hp hs.summable]
  exact ENNReal.tsum_le_tsum fun n => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hp n)).mpr (ha n)

theorem mass_union_of_hasSum {f : ℕ → ℝ} {b : ℝ} {A : ℕ → Set Path}
    (hs : HasSum f b) (ha : ∀ n, mass (A n) ≤ f n) : mass (⋃ n, A n) ≤ b := union_of_hasSum coin hs ha

end UniversalPrior.Weak
