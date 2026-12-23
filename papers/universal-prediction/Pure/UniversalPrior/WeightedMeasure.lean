import Pure.UniversalPrior.WeightedRates
import Pure.UniversalPrior.WeakGuard
import Pure.UniversalPrior.WeakGuardDefs

/-! Bernoulli cylinders and future blocks, via the common cylinder-law API. -/
namespace UniversalPrior.Weighted
open MeasureTheory ProbabilityTheory Weak Bernoulli
open scoped Classical

private theorem bit_mass (w : Bias) (b : Bool) : (bit w {b}).toReal = chance w.p b := by
  unfold bit
  rw [bernoulliMeasure_apply _ (measurableSet_singleton _)]
  cases b <;> simp [unitInterval.symm,chance]

theorem cyl_mass (w : Bias) (x : Word) : mass w (Weak.cyl x) = law w.p x := by
  let b (i : ℕ) := x[i]?.getD false
  have eq : Weak.cyl x = Set.pi (↑(Finset.range x.length)) (fun i => {b i}) := by
    ext α
    simp only [cyl_iff,Set.mem_pi,Finset.mem_coe,Finset.mem_range,Set.mem_singleton_iff]
    exact forall_congr' fun i => forall_congr' fun hi => by simp [b,hi]
  have ex : x.map (chance w.p) = List.ofFn (fun i : Fin x.length => chance w.p (b i)) := by
    apply List.ext_getElem (by simp)
    intro i h h'
    have hi : i < x.length := by simpa using h
    simp [b]
  unfold mass Measure.real coin law
  rw [eq,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),ENNReal.toReal_prod,ex,List.prod_ofFn]
  simp only [bit_mass,Fin.prod_univ_eq_prod_range (fun i => chance w.p (b i))]

theorem mass_union (w : Bias) {F : Finset Word} (ha : IsAntichain List.IsPrefix (F : Set Word)) :
    mass w (⋃ x ∈ F, Weak.cyl x) = ∑ x ∈ F, law w.p x :=
  CylinderLaw.mass_union (ν := coin w) (μ := law w.p) (cyl_mass w) ha

theorem lower_opens (w : Bias) {X : Type} [Primcodable X] {A : X → Word → Prop}
    (h : REPred (fun z : X × Word => A z.1 z.2)) : Lower (fun x => mass w (opens (A x))) :=
  CylinderLaw.lower_opens (ν := coin w) (μ := law w.p) (cyl_mass w) (source w.comp).lower h

theorem quote_union (w : Bias) {A : Word → Prop} {M : Word → ℝ} (hm : Semimeasure M) {u : Word}
    {d : ℝ} (hd : 0 < d) (hq : ∀ y, A y → u <+: y ∧ d * law w.p y ≤ M y) :
    d * mass w (opens A) ≤ M u :=
  CylinderLaw.quote_union (ν := coin w) (μ := law w.p) (cyl_mass w) hm hd hq

theorem density_above (w : Bias) {P : Set Path} (hc : IsClosed P) (hp : 0 < mass w P)
    {r : ℝ} (hr : r < 1) :
    ∃ N, ∀ n ≥ N, ∃ x : Word, x.length = n ∧ r * mass w (Weak.cyl x) < mass w (P ∩ Weak.cyl x) :=
  density_for (coin w) hc hp hr

theorem mass_union_of_hasSum (w : Bias) {f : ℕ → ℝ} {b : ℝ} {A : ℕ → Set Path}
    (hs : HasSum f b) (ha : ∀ n, mass w (A n) ≤ f n) : mass w (⋃ n, A n) ≤ b :=
  union_of_hasSum (coin w) hs ha

private theorem refine_level (w : Bias) (i n : ℕ) {x : Word} (hl : x.length ≤ n) :
    ∃ F : Finset Word, Weak.cyl x = ⋃ y ∈ F, Weak.cyl y ∧
      Weak.cyl x ∩ block w i n = ⋃ y ∈ F, Weak.cyl (early w i y) ∧
      (F : Set Word).PairwiseDisjoint Weak.cyl := by
  let F := (layerWords n).toFinset.filter (fun y => x <+: y)
  have mem (y : Word) : y ∈ F ↔ y.length = n ∧ x <+: y := by simp [F,in_layerWords]
  have root {α : Path} (hx : α ∈ Weak.cyl x) : pref α n ∈ F :=
    (mem _).mpr ⟨List.length_ofFn,prefix_at hx hl⟩
  have atlevel {y : Word} {α : Path} (hy : y ∈ F) (h : α ∈ Weak.cyl y) : pref α n = y := by
    rw [← (mem _ |>.mp hy).1]; exact h
  refine ⟨F,?_,?_,?_⟩
  · ext α; rw [Set.mem_iUnion₂]
    exact ⟨fun h => ⟨_,root h,by simp [Weak.cyl,pref]⟩,fun ⟨y,hy,h⟩ => sub_cyl ((mem y).mp hy).2 h⟩
  · ext α; rw [Set.mem_iUnion₂]
    refine ⟨fun h => ⟨_,root h.1,h.2⟩,?_⟩
    rintro ⟨y,hy,h⟩
    have h' : α ∈ Weak.cyl y := sub_cyl (List.prefix_append _ _) h
    refine ⟨sub_cyl ((mem y).mp hy).2 h',?_⟩
    change α ∈ Weak.cyl (early w i (pref α n)); rwa [atlevel hy h']
  · intro y hy z hz ne
    exact Set.disjoint_left.mpr fun _ h g => ne ((atlevel hy h).symm.trans (atlevel hz g))

theorem block_clopen (w : Bias) (i n : ℕ) : IsClopen (block w i n) := by
  obtain ⟨F,_,eq,_⟩ := refine_level w i n (x := []) (Nat.zero_le _)
  have h : Weak.cyl [] = Set.univ := by ext; simp [Weak.cyl,pref]
  rw [h,Set.univ_inter] at eq
  rw [eq]; exact isClopen_biUnion_finset fun _ _ => cyl_clopen _

theorem block_mass (w : Bias) (i n : ℕ) {x : Word} (hl : x.length ≤ n) :
    mass w (Weak.cyl x ∩ block w i n) = ρ w i * mass w (Weak.cyl x) := by
  obtain ⟨F,eq,hb,hd⟩ := refine_level w i n hl
  have dis : (F : Set Word).PairwiseDisjoint (fun y => Weak.cyl (early w i y)) := by
    intro y hy z hz ne
    exact (hd hy hz ne).mono (sub_cyl (List.prefix_append _ _)) (sub_cyl (List.prefix_append _ _))
  rw [hb,eq,mass,mass,measureReal_biUnion_finset dis (fun _ _ => (cyl_clopen _).isOpen.measurableSet),
    measureReal_biUnion_finset hd (fun _ _ => (cyl_clopen _).isOpen.measurableSet),Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change mass w (Weak.cyl (early w i y)) = ρ w i * mass w (Weak.cyl y)
  rw [cyl_mass,cyl_mass,law_early]

theorem block_bit {w : Bias} {i n : ℕ} {α : Path} (ha : α ∈ block w i n) : α n = w.x := by
  have eq : (pref α n).length = n := List.length_ofFn
  have hm : α ∈ Weak.cyl (pref α n ++ pattern w i) := ha
  rw [cyl_iff.mp hm n (by simp [eq,pattern]),List.getElem_append_right eq.le]
  simp [eq,pattern,List.getElem_append_left]

end UniversalPrior.Weighted
