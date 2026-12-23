import Pure.UniversalPrior.HiddenFinal

/-! Branching is intrinsic to the observed law. Every positive route into a
splitting terminal class contributes at least its weight outside **any**
countable collection of outputs. Without such a route the singleton atoms
exhaust the law. -/
namespace UniversalPrior
open Weak MeasureTheory

namespace Weak

def pointAtoms (ν : Measure Path) := {α : Path | 0 < ν {α}}

variable (ν : Measure Path) [IsProbabilityMeasure ν]

theorem countable_pointAtoms : (pointAtoms ν).Countable :=
  Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) (As := fun α : Path => {α})
    (fun _ => measurableSet_singleton _) (fun _ _ h => Set.disjoint_singleton.mpr h)

theorem mem_pointAtoms (α : Path) : α ∈ pointAtoms ν ↔
    ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ ν.real (cyl (pref α n)) := by
  let C := fun n => cyl (pref α n)
  have inc (n) : α ∈ C n := by simp [C,cyl,pref]
  constructor
  · intro h
    exact ⟨ν.real {α},ENNReal.toReal_pos (ne_of_gt h) (measure_ne_top _ _),fun n =>
      measureReal_mono (Set.singleton_subset_iff.mpr (inc n))⟩
  rintro ⟨a,ha,h⟩
  have eq : {α} = ⋂ n, C n := by
    ext β
    constructor
    · rintro rfl; exact Set.mem_iInter.mpr inc
    · intro hb
      apply funext; intro i
      simpa only [pref,List.getElem_ofFn] using cyl_iff.mp (Set.mem_iInter.mp hb (i+1)) i (by simp [pref])
  have anti : Antitone C := by
    intro i j hij
    apply sub_cyl
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
    unfold pref; rw [List.ofFn_add]; exact List.prefix_append _ _
  change 0 < ν {α}
  rw [eq,anti.measure_iInter (fun i => (cyl_clopen _).isClosed.measurableSet.nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩]
  exact (ENNReal.ofReal_pos.mpr ha).trans_le (le_iInf fun n =>
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (h n))

end Weak
namespace Hidden
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

theorem component_diffuse {s : S} (hc : Closed c s) (hs : Split c s) :
    NullSingletonClass (coin (fromState c s)) := by
  obtain ⟨L,_,_,d⟩ := bounds c hc hs 0
  refine ⟨fun α => le_antisymm (le_of_not_gt fun hp => ?_) bot_le⟩
  obtain ⟨a,ha,h⟩ := (mem_pointAtoms (coin (fromState c s)) α).mp hp
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/a) (by norm_num : (1:ℝ)<2)
  have up := d s ⟨[],by simp⟩ [] (pref α (L*j)) j (by simp [pref])
  simp only [List.nil_append,future_nil,mul_one] at up
  simp only [cyl_mass,law_from] at h
  exact ((div_lt_iff₀ ha).mp hj).not_ge ((le_div_iff₀' (by positivity : (0:ℝ)<2^j)).mp
    ((h _).trans up))

/-- The weight of a single route survives deleting an arbitrary countable set. -/
theorem outside_countable {s : S} {y : Word} (hy : 0 < flow c y s)
    (hc : Closed c s) (hs : Split c s) {A : Set Path} (hA : A.Countable) :
    flow c y s ≤ (coin c).real Aᶜ := by
  have := component_diffuse c hc hs
  have inj : Function.Injective (prepend y) := by
    intro α β h; funext i; simpa using congrFun h (y.length+i)
  have zero := (hA.preimage inj).measure_zero (coin (fromState c s))
  have bound := pull_le (μ := coin (fromState c s)) (ν := coin c) y hy
    (fun z => by rw [cyl_mass,cyl_mass,law_from,mul_comm]; exact dominate c y s z) Aᶜ
  rw [Set.preimage_compl,probReal_compl_eq_one_sub (hA.preimage inj).measurableSet,
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr zero,sub_zero,one_mul] at bound
  exact bound

theorem branch_iff_diffuse : Branch c ↔ 0 < (coin c).real (pointAtoms (coin c))ᶜ := by
  constructor
  · rintro ⟨s,⟨y,hy⟩,hc,hs⟩
    exact hy.trans_le (outside_countable c hy hc hs (countable_pointAtoms _))
  intro hp
  by_contra h
  obtain ⟨U,_,hm,he,_⟩ := exceptional c h
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/(coin c).real (pointAtoms (coin c))ᶜ)
    (by norm_num : (1:ℝ)<2)
  have sub : (pointAtoms (coin c))ᶜ ⊆ opens (U j) := by
    intro α ha
    by_contra hn
    have ht := (he α).mp (fun hh => hn (Set.mem_iInter.mp hh j))
    exact ha ((mem_pointAtoms (coin c) α).mpr (by simpa only [cyl_mass] using ht))
  exact ((div_lt_iff₀ hp).mp hj).not_ge ((le_div_iff₀' (by positivity : (0:ℝ)<2^j)).mp
    ((measureReal_mono sub).trans (hm j)))

theorem countable_support_iff : (∃ A : Set Path, A.Countable ∧ (coin c).real Aᶜ = 0) ↔ ¬ Branch c := by
  constructor
  · rintro ⟨A,hA,h⟩ ⟨s,⟨y,hy⟩,hc,hs⟩
    exact (hy.trans_le (outside_countable c hy hc hs hA)).ne' h
  · intro h
    exact ⟨_,countable_pointAtoms (coin c),le_antisymm
      (le_of_not_gt fun hp => h ((branch_iff_diffuse c).mpr hp)) measureReal_nonneg⟩

/-- Changing the latent presentation leaves branching unchanged. -/
theorem branch_congr {T : Type} [Fintype T] [Primcodable T] (d : Chain T)
    (he : law c = law d) : Branch c ↔ Branch d := by
  have h : coin c = coin d := by unfold coin Source.paths; rw [he]
  rw [branch_iff_diffuse,branch_iff_diffuse,h]

theorem diffuse_iff_gap : 0 < (coin c).real (pointAtoms (coin c))ᶜ ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ M, Universal M → ∀ x : Bool, ∀ δ : ℝ, 0 < δ →
      ∃ α, Masked.Joint (coin c) α ∧ ∀ N : ℕ, ∃ n ≥ N, Miss c M x ε δ α n :=
  (branch_iff_diffuse c).symm.trans (gap_iff c)

#print axioms countable_support_iff
#print axioms branch_congr
#print axioms branch_iff_diffuse
#print axioms diffuse_iff_gap
end Hidden
end UniversalPrior
