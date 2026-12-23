import Frontier.Identifiability
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Support

/-! The support argument needs neither atoms nor a density. We check integrability
for arbitrary competitors before using real-valued expectations. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped RealInnerProductSpace Topology
namespace Frontier.SAE

variable {I H V : Type*} [Fintype I] [Fintype H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {μ : Measure ℝ} [IsProbabilityMeasure μ]

structure SparseLaw (μ : Measure ℝ) : Prop where
  second : MemLp id 2 μ
  nonneg : ∀ᵐ x ∂μ, 0 ≤ x
  zero : 0 ∈ μ.support
  high : 0 < μ (Set.Ioi 0)

abbrev iid (I : Type*) [Fintype I] (μ : Measure ℝ) := Measure.pi (fun _ : I => μ)

def risk (A : I → V) (μ : Measure ℝ) (B : H → V) := ∫ x, error B (signal A x) ∂iid I μ

def Minimizes (A : I → V) (μ : Measure ℝ) (B : H → V) := ∀ C : H → V, risk A μ B ≤ risk A μ C

omit [IsProbabilityMeasure μ] in
private theorem positive_point (L : SparseLaw μ) : ∃ a : μ.support, 0 < a.val := by
  by_contra! bad
  apply L.high.ne'
  apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
  exact fun a ha h => (bad ⟨a,h⟩).not_gt ha

/-- A continuous function vanishing almost everywhere vanishes on the product of supports. -/
private theorem support_zero {f : (I → ℝ) → ℝ} (hf : Continuous f) (hz : f =ᵐ[iid I μ] 0)
    {x : I → ℝ} (hx : ∀ i, x i ∈ μ.support) : f x = 0 := by
  by_contra ne
  have hn : {y | f y ≠ 0} ∈ 𝓝 x := hf.continuousAt.eventually_ne ne
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hn
  have h := measure_mono_null sub (ae_iff.mp hz)
  rw [ball_pi x hr, iid, Measure.pi_pi] at h
  exact (prod_ne_zero_iff.mpr fun i _ => ((Measure.mem_support_iff_forall _).mp (hx i) _
    (Metric.ball_mem_nhds _ hr)).ne') h

private theorem signal_L2 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (B : H → V) {x : Ω → H → ℝ} (hx : ∀ j, MemLp (fun ω => x ω j) 2 ν) :
    MemLp (fun ω => signal B (x ω)) 2 ν := by
  apply memLp_finsetSum (f := fun j ω => x ω j • B j)
  exact fun j _ => (memLp_top_const (B j)).smul (hx j)

private theorem input_L2 (A : I → V) (L : SparseLaw μ) : MemLp (signal A) 2 (iid I μ) :=
  signal_L2 A (x := id) fun i => L.second.comp_measurePreserving (measurePreserving_eval (fun _ : I => μ) i)

private theorem decoded_L2 (A : I → V) (L : SparseLaw μ) (B : H → V) :
    MemLp (fun x => decode B (signal A x)) 2 (iid I μ) :=
  signal_L2 B (x := fun x => code B (signal A x)) fun j =>
    ((input_L2 A L).inner_const (𝕜 := ℝ) (B j)).pos_part

theorem risk_integrable (A : I → V) (L : SparseLaw μ) (B : H → V) :
    Integrable (fun x => error B (signal A x)) (iid I μ) := by
  have h := (input_L2 A L).sub (decoded_L2 A L B)
  exact (memLp_two_iff_integrable_sq_norm h.1).mp h

private theorem axes_zero {A : I → V} (h : Frame A) (L : SparseLaw μ) (axes : Axes A)
    {B : H → V} (same : ∀ z, decode B z = decode A z) : risk A μ B = 0 := by
  classical
  apply (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (risk_integrable A L B)).mpr
  have nn : ∀ᵐ x ∂iid I μ, ∀ i, 0 ≤ x i := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : I => μ) i).quasiMeasurePreserving.ae L.nonneg
  filter_upwards [nn] with x hx
  simp [same, exact_on_axes h axes hx]

theorem population_improvement {A : I → V} (h : Frame A) (L : SparseLaw μ) (bad : ¬Axes A)
    {B : H → V} (same : ∀ z, decode B z = decode A z) :
    ∃ r : ℝ, 1 < r ∧ risk A μ (fun j => r • B j) < risk A μ B := by
  classical
  have D := decoded_L2 A L B
  have R := (input_L2 A L).sub D
  have gi : Integrable (fun x => gain B (signal A x)) (iid I μ) :=
    (D.norm.integrable_mul R.norm).mono' (D.1.inner R.1)
      (Eventually.of_forall fun x => norm_inner_le_norm _ _)
  have pi := (memLp_two_iff_integrable_sq_norm D.1).mp D
  have gp : 0 < ∫ x, gain B (signal A x) ∂iid I μ := by
    have nn : 0 ≤ fun x => gain B (signal A x) := by
      intro x
      simp only [gain, same]
      exact gain_nonneg h _
    refine lt_of_le_of_ne (integral_nonneg nn) fun eq => ?_
    obtain ⟨ω, hw⟩ := gain_witness h (fun a : μ.support => a.val) ⟨⟨0,L.zero⟩,rfl⟩ (positive_point L) bad
    have hz := support_zero (by unfold gain decode signal code; fun_prop)
      ((integral_eq_zero_iff_of_nonneg nn gi).mp eq.symm) (x := fun i => (ω i).val) (fun i => (ω i).property)
    simp only [gain, same] at hz
    exact hw.ne' hz
  obtain ⟨t, ht, hr, drop⟩ := scale_drop gp
    (integral_nonneg (μ := iid I μ) (f := fun x => ‖decode B (signal A x)‖^2) (fun x => sq_nonneg _)) (risk A μ B)
  refine ⟨Real.sqrt (1+t), hr, ?_⟩
  unfold risk
  simp_rw [scale_identity _ _ ht]
  rw [integral_add (f := fun x => error B (signal A x) - 2*t*gain B (signal A x))
    ((risk_integrable A L B).sub (gi.const_mul (2*t))) (pi.const_mul (t^2)),
    integral_sub (risk_integrable A L B) (gi.const_mul _), integral_const_mul, integral_const_mul]
  exact drop

/-- Population classification. Zero need only belong to the topological support. -/
theorem population_optimal_iff_axes {A : I → V} (h : Frame A) (L : SparseLaw μ)
    {B : H → V} (same : ∀ z, decode B z = decode A z) : Minimizes A μ B ↔ Axes A := by
  constructor
  · intro opt
    by_contra bad
    obtain ⟨_, _, lt⟩ := population_improvement h L bad same
    exact (opt _).not_gt lt
  · intro axes C
    rw [axes_zero h L axes same]
    exact integral_nonneg (fun _ => sq_nonneg _)

/-- The same singleton diagnostic applies to population minimizers even when
individual singleton inputs have probability zero. -/
theorem population_permuted_iff {A B : I → V} (h : Frame A) (L : SparseLaw μ) (axes : Axes A)
    (opt : Minimizes A μ B) : Permuted A B ↔ OneSparse A B := by
  classical
  have zero : risk A μ B = 0 := le_antisymm ((opt A).trans_eq (axes_zero h L axes (fun _ => rfl)))
    (integral_nonneg (fun _ => sq_nonneg _))
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (risk_integrable A L B)).mp zero
  apply permuted_iff_one_sparse h
  rw [singleton_optimal_iff h]
  obtain ⟨a, ha⟩ := positive_point L
  intro i
  let x := fun j => if j = i then a.val else 0
  have hx (j) : x j ∈ μ.support := by unfold x; split; exact a.property; exact L.zero
  have e := support_zero (by unfold decode signal code; simp only [pow_two]; fun_prop) hz hx
  have single : signal A x = a.val • A i := by simp [signal, x, ite_smul]
  simp only [single, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at e
  apply smul_right_injective V ha.ne'
  dsimp only
  rw [e]
  simp [decode, signal, code, real_inner_smul_left, smul_sum, smul_smul, mul_max_of_nonneg _ _ ha.le]

end Frontier.SAE
