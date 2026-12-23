import Universal.Cover
import Universal.Nine

/-! # Closed finite simplices: exposure always has a countable subcover
All faces are included. The remaining obstruction is simultaneous summability
of active prices. It occurs already on a simplex with nine outcomes.
-/
noncomputable section
open Set Filter MeasureTheory Elicitation TopologicalSpace
open scoped Classical Topology ENNReal
namespace Universal

variable {Y R : Type*} [MeasurableSpace Y]

abbrev Full (Y : Type*) [MeasurableSpace Y] := (univ : Set (ProbabilityMeasure Y))

theorem full_midpoints (Y : Type*) [MeasurableSpace Y] : Midpoints (Full Y) := by
  intro p q
  let c := ENNReal.ofReal (1/2)
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hr : c.toReal = 1/2 := ENNReal.toReal_ofReal (by norm_num)
  let m := c • p.val.toMeasure + c • q.val.toMeasure
  have hm : IsProbabilityMeasure m := by
    constructor
    simp only [m,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    unfold c
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),add_halves,ENNReal.ofReal_one]
  refine ⟨⟨⟨m,hm⟩,mem_univ _⟩,fun f => ?_⟩
  change (∫ y, f.val y ∂p.val.toMeasure) + (∫ y, f.val y ∂q.val.toMeasure) = 2 * ∫ y, f.val y ∂m
  rw [integral_add_measure ((f.property.2 p).smul_measure hc) ((f.property.2 q).smul_measure hc),
    integral_smul_measure,integral_smul_measure,hr,smul_eq_mul,smul_eq_mul]
  ring

theorem Covers.irreversible {P : Set (ProbabilityMeasure Y)} {Γ : P → R}
    {g : ℕ → Witness Γ} (h : Covers g) : Irreversible (weakDrift Γ) := by
  apply (no_reverse_iff _).mpr
  intro p q ne
  obtain ⟨n,hn⟩ := h ⟨(p,q),ne⟩
  exact ⟨_,weak_expect (g n).property,sub_pos.mp hn⟩

variable [MeasurableSingletonClass Y]

def point (i : Y) : Full Y := ⟨⟨Measure.dirac i,inferInstance⟩,mem_univ _⟩

theorem at_point (g : Tests (Full Y)) (i : Y) : expect (point i) g = g.val i := integral_dirac _ _

theorem closed_cover [Finite Y] (Γ : Full Y → R) : Irreversible (weakDrift Γ) ↔
    ∃ g : ℕ → Witness Γ, Covers g := by
  let := Fintype.ofFinite Y
  let G : Generated (Full Y) Y := {
    atom := point
    s := fun _ => Finset.univ
    w := fun p => masses p.val
    nonneg := fun _ _ => measureReal_nonneg
    rep := by
      intro p f
      change (∫ y, f.val y ∂p.val.toMeasure) = _
      rw [integral_fintype Integrable.of_finite]
      simp only [at_point,masses,smul_eq_mul] }
  exact ⟨G.cover (full_midpoints _),fun ⟨_,h⟩ => h.irreversible⟩

variable {Γ : Full Y → R}

/-- Subtract the truthful price at each vertex. At every occupied report this
produces an outcome-by-outcome nonnegative loss with exactly the same gaps. -/
def anchor [Finite Y] (g : Witness Γ) : Witness Γ := by
  let v (y : Y) := (g.val (Γ (point y))).val y
  let b : Tests (Full Y) := ⟨v,measurable_of_finite _,fun _ => Integrable.of_finite⟩
  refine ⟨fun r => g.val r - b,fun e => ?_⟩
  simp only [weakDrift,map_sub,sub_sub_sub_cancel_right]
  exact g.property e

section Finite
variable [Finite Y]

theorem anchor_eq (g : Witness Γ) (r : R) (y : Y) :
    ((anchor g).val r).val y = (g.val r).val y - (g.val (Γ (point y))).val y := rfl

theorem anchor_drift (g : Witness Γ) (e : Pair Γ) :
    weakDrift Γ e (anchor g).val = weakDrift Γ e g.val := by
  simp only [weakDrift,anchor,map_sub,sub_sub_sub_cancel_right]

def regret (g : ℕ → Witness Γ) (i : Y × range Γ) (n : ℕ) :=
  ((g n).val i.2.val).val i.1 - ((g n).val (Γ (point i.1))).val i.1

omit [Finite Y] in
theorem regret_nonneg (g : ℕ → Witness Γ) (i : Y × range Γ) (n : ℕ) : 0 ≤ regret g i n := by
  obtain ⟨p,hp⟩ := i.2.property
  have h := weak_expect (g n).property (point i.1) p
  rw [hp,at_point,at_point] at h
  exact sub_nonneg.mpr h

/-- Uniform weights for vertex regrets are equivalent to a countable exhaustion
by bounded price profiles, and suffice to realize the whole loss. -/
theorem vertex_sum (g : ℕ → Witness Γ) (h : Covers g) (b : SigmaBounded (regret g)) :
    Elicitable Γ := by
  let := Fintype.ofFinite Y
  obtain ⟨w,hw,hs⟩ := (weights_iff _ (regret_nonneg g)).mpr b
  have hc : Covers (fun n => anchor (g n)) := by
    intro e
    obtain ⟨n,hn⟩ := h e
    exact ⟨n,by rw [anchor_drift]; exact hn⟩
  apply hc.combine w hw
  intro i
  have ha : Summable (fun n => ∑ j, i.1.val.toMeasure.real {j} * (w n * regret g (j,i.2) n)) :=
    summable_sum fun j _ => (hs (j,i.2)).mul_left _
  apply ha.congr
  intro n
  change _ = w n * ∫ y, ‖((anchor (g n)).val i.2.val).val y‖ ∂i.1.val.toMeasure
  rw [integral_fintype Integrable.of_finite,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = w n * (i.1.val.toMeasure.real {j} * ‖regret g (j,i.2) n‖)
  rw [Real.norm_of_nonneg (regret_nonneg _ _ _),mul_left_comm]

theorem closed_iff (Γ : Full Y → R) : Elicitable Γ ↔
    ∃ g : ℕ → Witness Γ, Covers g ∧ SigmaBounded (regret g) := by
  refine ⟨?_,fun ⟨g,h,b⟩ => vertex_sum g h b⟩
  rintro ⟨L,hL⟩
  let f (r : R) : Tests (Full Y) := ⟨L r,hL.1 r⟩
  have pos (e : Pair Γ) : 0 < weakDrift Γ e f := sub_pos.mpr
    ((elicits_iff_transfers Γ f).mp hL ⟨_,_,_,rfl,e.property⟩)
  let g : ℕ → Witness Γ := fun _ => ⟨f,fun e => (pos e).le⟩
  refine ⟨g,fun e => ⟨0,pos e⟩,fun k _ => k,fun i => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_ge (regret g i 0)
  exact ⟨k,fun _ => hk⟩
end Finite

/-- The missing condition really fails for every countable cover of this property. -/
theorem closed_obstruction : (∃ g : ℕ → Witness Nine.property, Covers g) ∧
    (∀ g : ℕ → Witness Nine.property, Covers g → ¬ SigmaBounded (regret g)) :=
  ⟨(closed_cover _).mp Nine.closed_simplex.1,
    fun g h b => Nine.closed_simplex.2.2 (vertex_sum g h b)⟩

end Universal
