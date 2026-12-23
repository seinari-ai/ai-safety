import Universal.Closed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Countable restrictions do not detect all reversals
The diffuse mass is an event probability on every countable subfamily, even though
on the full family every weak loss must tie it with zero at every law. Point masses
and a single diffuse law already exhibit the failure with two reports.
-/
noncomputable section
open Set MeasureTheory Elicitation
open scoped Classical ENNReal
namespace Universal.Atoms

variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]

def atoms (p : ProbabilityMeasure Y) := {x | 0 < p.toMeasure {x}}

theorem countable (p : ProbabilityMeasure Y) : (atoms p).Countable :=
  Measure.countable_meas_level_set_pos (μ := p.toMeasure) (g := id) measurable_id

def mass (p : ProbabilityMeasure Y) := p.toMeasure.real (atoms p)ᶜ

theorem common {Q : Set (ProbabilityMeasure Y)} (hc : Q.Countable) :
    ∃ S : Set Y, MeasurableSet S ∧ ∀ p ∈ Q, mass p = p.toMeasure.real S := by
  let A := ⋃ p ∈ Q, atoms p
  have hA : A.Countable := hc.biUnion fun p _ => countable p
  refine ⟨Aᶜ,hA.measurableSet.compl,fun p hp => ?_⟩
  have h : p.toMeasure (A \ atoms p) = 0 := by
    have hn : p.toMeasure (⋃ x ∈ A \ atoms p, {x}) = 0 := by
      apply (measure_biUnion_null_iff (hA.mono sdiff_subset)).mpr
      exact fun x hx => nonpos_iff_eq_zero.mp (not_lt.mp hx.2)
    exact measure_mono_null (fun x hx => mem_iUnion₂.mpr ⟨x,hx,mem_singleton x⟩) hn
  have sub : atoms p ⊆ A := fun _ hx => mem_iUnion₂.mpr ⟨p,hp,hx⟩
  have eq : Aᶜ = (atoms p)ᶜ \ (A \ atoms p) := by
    ext x
    simp only [mem_compl_iff,mem_sdiff]
    exact ⟨fun hx => ⟨mt (@sub x) hx,fun hy => hx hy.1⟩,fun hx hh => hx.2 ⟨hh,hx.1⟩⟩
  rw [mass,measureReal_def,measureReal_def,eq,measure_sdiff_null h]

theorem event {Q : Set (ProbabilityMeasure Y)} (hc : Q.Countable) :
    Elicitable (fun p : Q => mass p.val) := by
  obtain ⟨S,hS,he⟩ := common hc
  let f : Tests Q := ⟨S.indicator (fun _ => 1),measurable_const.indicator hS,
    fun p => (integrable_const _).indicator hS⟩
  let c : Tests Q := ⟨fun _ => 1,measurable_const,fun _ => integrable_const _⟩
  apply extend_active _ (fun r => r^2 • c - (2*r) • f)
  intro p q ne
  have hf : expect p f = mass p.val := by
    change (∫ x, S.indicator (fun _ => (1:ℝ)) x ∂p.val.toMeasure) = _
    rw [integral_indicator_const _ hS,smul_eq_mul,mul_one,he _ p.property]
  have hc : expect p c = 1 := by
    change (∫ _ : Y, (1:ℝ) ∂p.val.toMeasure) = 1
    rw [integral_const,probReal_univ,one_smul]
  simp only [map_sub,map_smul,hc,hf,smul_eq_mul,mul_one]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

theorem at_dirac (x : Y) : mass (point x).val = 0 := by
  have hx : x ∈ atoms (point x).val := by
    change 0 < Measure.dirac x {x}
    simp
  unfold mass
  rw [measureReal_def]
  change (Measure.dirac x _).toReal = _
  rw [Measure.dirac_apply,indicator_of_notMem (not_not.mpr hx),ENNReal.toReal_zero]

omit [MeasurableSingletonClass Y] in
theorem at_diffuse (p : ProbabilityMeasure Y) [NullSingletonClass p.toMeasure] : mass p = 1 := by
  have h : atoms p = ∅ := by ext; simp [atoms]
  rw [mass,h,compl_empty,probReal_univ]

/-- The test that works on each countable subfamily gives an affine statistic under
all binary mixtures. -/
theorem affine (p q m : ProbabilityMeasure Y) (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞)
    (hm : m.toMeasure = a • p.toMeasure + b • q.toMeasure) :
    mass m = a.toReal * mass p + b.toReal * mass q := by
  obtain ⟨S,_,h⟩ := common ((countable_singleton m).insert q |>.insert p)
  rw [h m (by simp),h p (by simp),h q (by simp)]
  simp only [measureReal_def,hm,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ha (measure_ne_top _ _))
    (ENNReal.mul_ne_top hb (measure_ne_top _ _)), ENNReal.toReal_mul,ENNReal.toReal_mul]

variable {P : Set (ProbabilityMeasure Y)}

def property (P : Set (ProbabilityMeasure Y)) (p : P) := mass p.val

theorem restrictions (P : Set (ProbabilityMeasure Y)) : AllCountable (property P) :=
  fun _ _ hc => event hc

/-- The weak tie follows from pointwise domination of the row for zero. -/
theorem tie (dir : ∀ x : Y, (point x).val ∈ P) (p : P) (g : Witness (property P)) :
    expect p (g.val (property P p)) = expect p (g.val 0) := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure p.val.toMeasure
  let d : Y → P := fun y => ⟨_,dir y⟩
  have h (y) : property P (d y) = 0 := at_dirac y
  apply le_antisymm
  · simpa only [h] using weak_expect g.property p (d x)
  · apply integral_mono ((g.val _).property.2 p) ((g.val _).property.2 p)
    intro y
    have hy := weak_expect g.property (d y) p
    rw [h] at hy
    change (∫ z, (g.val 0).val z ∂Measure.dirac y) ≤
      ∫ z, (g.val (property P p)).val z ∂Measure.dirac y at hy
    rwa [integral_dirac,integral_dirac] at hy

theorem reverse (dir : ∀ x : Y, (point x).val ∈ P) (p : P) (hm : mass p.val ≠ 0) :
    ¬ Irreversible (weakDrift (property P)) := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure p.val.toMeasure
  let d : P := ⟨_,dir x⟩
  have hd : property P d = 0 := at_dirac x
  let e : Pair (property P) := ⟨(p,d),by change property P p ≠ property P d; rw [hd]; exact hm⟩
  intro ir
  obtain ⟨g,hg,h⟩ := expose e (ir e)
  change 0 < expect p (g (property P d)) - expect p (g (property P p)) at h
  rw [hd] at h
  exact (sub_pos.mp h).ne (tie dir p ⟨g,hg⟩)

def uniform : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc 0 1),⟨by simp [Real.volume_Icc]⟩⟩

instance : NullSingletonClass uniform.toMeasure := by
  change NullSingletonClass (volume.restrict (Icc (0:ℝ) 1))
  infer_instance

/-- A bounded affine property on *all* Borel probability laws of the real line. -/
theorem all_real : AllCountable (property (Full ℝ)) ∧ ¬ Irreversible (weakDrift (property (Full ℝ))) :=
  ⟨restrictions _,reverse (fun _ => mem_univ _) ⟨uniform,mem_univ _⟩
    ((at_diffuse uniform).trans_ne one_ne_zero)⟩

def small := insert uniform (range (fun x : ℝ => (point x).val))

theorem binary : range (property small) = {0,1} ∧ AllCountable (property small) ∧
    ¬ Irreversible (weakDrift (property small)) := by
  have dir (x : ℝ) : (point x).val ∈ small := mem_insert_of_mem _ (mem_range_self x)
  have hu : uniform ∈ small := mem_insert _ _
  refine ⟨?_,restrictions _,reverse dir ⟨_,hu⟩ ((at_diffuse uniform).trans_ne one_ne_zero)⟩
  ext t
  constructor
  · rintro ⟨⟨p,hp⟩,rfl⟩
    rcases hp with rfl | ⟨x,rfl⟩
    · exact Or.inr (at_diffuse uniform)
    · exact Or.inl (at_dirac x)
  · rintro (rfl|ht)
    · exact ⟨⟨_,dir 0⟩,at_dirac 0⟩
    · exact ⟨⟨_,hu⟩,(at_diffuse uniform).trans (Eq.symm ht)⟩

end Universal.Atoms
