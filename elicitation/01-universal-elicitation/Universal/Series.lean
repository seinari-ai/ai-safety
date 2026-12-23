import Universal.Space

/-! # The exact summation obstruction
Given a countable family of weak scores, their absolute risk profiles have
common positive summation weights exactly when they are a countable union of
coordinatewise bounded sets. No uniform bound over all laws or reports is needed.
-/
noncomputable section
open Filter Set MeasureTheory Elicitation TopologicalSpace
open scoped Classical ENNReal
namespace Universal

variable {I : Type*}

/-- The rows of a matrix lie in a countable union of order intervals. -/
def SigmaBounded (M : I → ℕ → ℝ) :=
  ∃ B : ℕ → ℕ → ℝ, ∀ i, ∃ k, ∀ n, M i n ≤ B k n

theorem weights_iff (M : I → ℕ → ℝ) (hn : ∀ i n, 0 ≤ M i n) :
    (∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧ ∀ i, Summable (fun n => w n * M i n)) ↔
    SigmaBounded M := by
  constructor
  · rintro ⟨w,hw,hs⟩
    refine ⟨fun k n => k / w n,fun i => ?_⟩
    obtain ⟨b,hb⟩ := (hs i).tendsto_atTop_zero.bddAbove_range
    obtain ⟨k,hk⟩ := exists_nat_ge b
    exact ⟨k,fun n => (le_div_iff₀' (hw n)).mpr ((hb (mem_range_self n)).trans hk)⟩
  · rintro ⟨B,hB⟩
    obtain ⟨w,hw,hs⟩ := damp B
    refine ⟨w,hw,fun i => ?_⟩
    obtain ⟨k,hk⟩ := hB i
    exact Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n).le (hn i n))
      (fun n => mul_le_mul_of_nonneg_left (hk n) (hw n).le) (hs k)

variable {Y R : Type*} [MeasurableSpace Y] {P : Set (ProbabilityMeasure Y)} {Γ : P → R}

abbrev Witness (Γ : P → R) := {g : R → Tests P // ∀ j, 0 ≤ weakDrift Γ j g}

def Covers (g : ℕ → Witness Γ) := ∀ j, ∃ n, 0 < weakDrift Γ j (g n).val

def normTest (g : Tests P) : Tests P :=
  ⟨fun y => ‖g.val y‖, g.property.1.norm, fun p => (g.property.2 p).norm⟩

def costs (g : ℕ → Witness Γ) (i : P × range Γ) (n : ℕ) :=
  expect i.1 (normTest ((g n).val i.2.val))

theorem cost_nonneg (g : ℕ → Witness Γ) (i n) : 0 ≤ costs g i n :=
  integral_nonneg (fun _ => norm_nonneg _)

/-- Integrating absolute values here keeps the sum a genuine loss even when
there are uncountably many mutually singular laws. -/
theorem sum_row (f : ℕ → Tests P) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (hs : ∀ p : P, Summable (fun n => w n * expect p (normTest (f n)))) :
    ∃ F : Tests P, ∀ p : P, HasSum (fun n => w n * expect p (f n)) (expect p F) := by
  let a (n : ℕ) (y : Y) := w n * (f n).val y
  have hm (n : ℕ) : Measurable (a n) := measurable_const.mul (f n).property.1
  have hi (p : P) (n : ℕ) : Integrable (a n) p.val.toMeasure :=
    ((f n).property.2 p).const_mul _
  have ha (p : P) : Summable (fun n => ∫ y, ‖a n y‖ ∂p.val.toMeasure) := by
    apply (hs p).congr
    intro n
    simp only [a,norm_mul,Real.norm_of_nonneg (hw n).le,integral_const_mul]
    rfl
  have int (p : P) : Integrable (fun y => ∑' n, a n y) p.val.toMeasure := by
    refine ⟨(Measurable.tsum hm).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_def]
    calc
      _ ≤ ∫⁻ y, ∑' n, ‖a n y‖ₑ ∂p.val.toMeasure := lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
      _ = ∑' n, ENNReal.ofReal (∫ y, ‖a n y‖ ∂p.val.toMeasure) := by
        rw [lintegral_tsum (fun n => (hm n).enorm.aemeasurable)]
        exact tsum_congr fun n => (ofReal_integral_norm_eq_lintegral_enorm (hi p n)).symm
      _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) (ha p)]
        exact ENNReal.ofReal_lt_top
  refine ⟨⟨_,Measurable.tsum hm,int⟩,fun p => ?_⟩
  simpa only [a,integral_const_mul,expect,LinearMap.coe_mk,AddHom.coe_mk] using
    hasSum_integral_of_summable_integral_norm (hi p) (ha p)

theorem Covers.combine {g : ℕ → Witness Γ} (h : Covers g) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (hs : ∀ i, Summable (fun n => w n * costs g i n)) : Elicitable Γ := by
  choose F hF using fun r : range Γ => sum_row (fun n => (g n).val r.val) w hw
    (fun p => hs (p,r))
  let G (r : R) := if hr : r ∈ range Γ then F ⟨r,hr⟩ else 0
  apply combine_witnesses Γ (fun n => (g n).val) w G hw (fun n => (g n).property) h
  intro p q
  rw [show G (Γ q) = _ from dif_pos (mem_range_self q)]
  exact hF _ _

theorem Covers.elicit {g : ℕ → Witness Γ} (h : Covers g) (b : SigmaBounded (costs g)) :
    Elicitable Γ := by
  obtain ⟨w,hw,hs⟩ := (weights_iff _ (cost_nonneg g)).mpr b
  exact h.combine w hw hs

/-- Decompose the obstruction into countable exposure and order boundedness.
For a fixed cover `weights_iff` is stronger than this existential statement. -/
theorem series_iff (Γ : P → R) : Elicitable Γ ↔
    ∃ g : ℕ → Witness Γ, Covers g ∧ SigmaBounded (costs g) := by
  refine ⟨?_,fun ⟨_,h,b⟩ => h.elicit b⟩
  rintro ⟨L,hL⟩
  let f (r : R) : Tests P := ⟨L r,hL.1 r⟩
  have pos (e : Pair Γ) : 0 < weakDrift Γ e f := sub_pos.mpr
    ((elicits_iff_transfers Γ f).mp hL ⟨_,_,_,rfl,e.property⟩)
  let g : ℕ → Witness Γ := fun _ => ⟨f,fun e => (pos e).le⟩
  refine ⟨g,fun e => ⟨0,pos e⟩,fun k _ => k,fun i => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_ge (costs g i 0)
  exact ⟨k,fun _ => hk⟩

/-- On a separable space of weak prices the first obstruction disappears.
The topology need not be the topology of pointwise convergence on outcomes. -/
theorem dense_cover (Γ : P → R) [TopologicalSpace (Witness Γ)]
    [SeparableSpace (Witness Γ)]
    (cont : ∀ e, Continuous (fun f : Witness Γ => weakDrift Γ e f.val))
    (ir : Irreversible (weakDrift Γ)) : ∃ g : ℕ → Witness Γ, Covers g := by
  let : Nonempty (Witness Γ) := ⟨⟨0,by simp [weakDrift]⟩⟩
  refine ⟨denseSeq (Witness Γ),fun e => ?_⟩
  obtain ⟨f,hf,hp⟩ := expose e (ir e)
  exact (denseRange_denseSeq _).exists_mem_open (isOpen_lt continuous_const (cont e)) ⟨⟨f,hf⟩,hp⟩

end Universal
