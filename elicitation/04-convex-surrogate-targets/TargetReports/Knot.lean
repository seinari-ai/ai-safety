import TargetReports.Continuous

/-! # First-order lower bounds for mixtures

If the target has equal values at a midpoint and both endpoints, a tuple
of optimal quantiles at the midpoint stays optimal at both endpoints. At
atom-free cuts, this fixes their CDF values. One more affine observation
comes from the expected score at these fixed quantiles. -/

noncomputable section
open Set Module MeasureTheory
open scoped Classical ENNReal
namespace ConvexReports.Targets.Experiment

variable {J Y E : Type*} [Fintype Y] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (M : Experiment Y) (s : Spectrum J)

theorem ae {P : ℝ → Prop} (h : ∀ i, ∀ᵐ y ∂M.law i, P y) (p : Law Y) :
    ∀ᵐ y ∂M.mix p, P y := by
  rw [ae_iff,mix,Measure.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [Measure.smul_apply,ae_iff.mp (h i),smul_zero]

theorem mass (p : Law Y) (x : ℝ) : Knot.mass (M.mix p) x = ∑ i, p.val i * Knot.mass (M.law i) x := by
  simp only [Knot.mass,measureReal_def,mix,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (p.property.1 _)]

/-- The pinball value at any chosen cut is affine in the mixing weights. -/
theorem pin (p : Law Y) (a x : ℝ) : Shortfall.pin a (M.mix p) x =
    ∑ i, p.val i * Shortfall.pin a (M.law i) x :=
  M.integral (fun i => Shortfall.integrable (M.moment i) a (x,1)) p

def row (q : Vector J) (i : Y) := s.base (M.law i) (q,1)

theorem at_cut (p : Law Y) (q : Vector J) :
    s.base (M.mix p) (q,1) = ∑ i, p.val i * M.row s q i := by
  rw [← s.integral (M.finite p),M.integral (fun i => s.integrable (M.moment i) _)]
  simp_rw [s.integral (M.moment _),row]

theorem component (p : Law Y) (q : Vector J) :
    s.base (M.mix p) (q,1) = s.value (M.mix p) ↔
      ∀ j, ∀ z, Shortfall.pin (s.α j) (M.mix p) (q j) ≤ Shortfall.pin (s.α j) (M.mix p) z := by
  choose r he hr using fun j => Shortfall.attainment (s.pos j) (s.lt j) (M.finite p)
  have hl (j : J) : Shortfall.cvar (s.α j) (M.mix p) ≤ Shortfall.pin (s.α j) (M.mix p) (q j) :=
    (he j).symm.trans_le (hr j _)
  have h := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (hl j) (s.weight j).le)
  constructor
  · intro hh j z
    have e := mul_left_cancel₀ (s.weight j).ne' (h.mp hh.symm j (Finset.mem_univ _))
    rw [← e,← he]
    exact hr j z
  intro hh
  exact (h.mpr (fun j _ => congrArg (s.w j * ·) (le_antisymm (hl j)
    ((hh j _).trans_eq (he j))))).symm

theorem cut_le (p : Law Y) (q : Vector J) : s.value (M.mix p) ≤ s.base (M.mix p) (q,1) := by
  obtain ⟨_,he,hr⟩ := s.minimum (M.finite p)
  exact he.symm.trans_le (hr q)

/-- A line of constant values forces equality of every active affine score. -/
theorem preserve {p u v : Law Y} (hm : ∀ i, u.val i + v.val i = 2*p.val i)
    (hu : s.value (M.mix p) = s.value (M.mix u)) (hv : s.value (M.mix p) = s.value (M.mix v))
    {q : Vector J} (hq : s.base (M.mix p) (q,1) = s.value (M.mix p)) :
    s.base (M.mix u) (q,1) = s.value (M.mix u) := by
  have e : s.base (M.mix u) (q,1) + s.base (M.mix v) (q,1) = 2*s.base (M.mix p) (q,1) := by
    simp_rw [M.at_cut,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← add_mul,hm,mul_assoc]
  linarith [M.cut_le s u q,M.cut_le s v q]

theorem rank [Nonempty Y] {p : Law Y} (hp : ∀ i, 0 < p.val i) (q : Vector J)
    (hq : s.base (M.mix p) (q,1) = s.value (M.mix p))
    (hi : ∀ u : Law Y, (∀ j, (∀ i, ∀ᵐ y ∂M.law i, y ≠ q j) → Knot.mass (M.mix u) (q j) = s.α j) →
      (∑ i, u.val i * M.row s q i) = ∑ i, p.val i * M.row s q i → u = p)
    (h : Value.Via obs (fun z => s.value (M.mix z)) E) : Fintype.card Y - 1 ≤ finrank ℝ E := by
  apply Value.rank hp _ h
  intro x _ t ht u v hu hv he hf
  have hm (i) : u.val i + v.val i = 2*p.val i := by simp [hu,hv]; ring
  have hh := M.preserve s hm he hf hq
  have h' := (M.component s u q).mp hh
  have hEq : u = p := hi u (fun j hj =>
    (Knot.optimal (M.finite u) (M.ae hj u) (s.pos j)).mp (h' j)) (by
      rw [← M.at_cut,← M.at_cut,hh,hq,he])
  subst u
  exact (smul_eq_zero.mp (show t • x = 0 from add_left_cancel (hu.symm.trans (add_zero _).symm))).resolve_left ht.ne'

/-- Uniform richness criterion. The last row is the score at the knots.
All opposing losses may use any nonempty convex report domain. -/
theorem rich [Nonempty Y] {p : Law Y} (hp : ∀ i, 0 < p.val i) (q : Vector J)
    (hc : ∀ j i, ∀ᵐ y ∂M.law i, y ≠ q j) (hm : ∀ j, Knot.mass (M.mix p) (q j) = s.α j)
    (hi : ∀ u : Law Y, (∀ j, Knot.mass (M.mix u) (q j) = s.α j) →
      (∑ i, u.val i * M.row s q i) = ∑ i, p.val i * M.row s q i → u = p)
    (h : Value.Via obs (fun z => s.value (M.mix z)) E) : Fintype.card Y - 1 ≤ finrank ℝ E := by
  exact M.rank s hp q ((M.component s p q).mpr fun j =>
    (Knot.optimal (M.finite p) (M.ae (hc j) p) (s.pos j)).mpr (hm j))
      (fun u hu => hi u fun j => hu j (hc j)) h

end ConvexReports.Targets.Experiment
