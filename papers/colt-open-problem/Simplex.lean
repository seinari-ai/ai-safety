import Twist
import Geometry
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# A smooth, identifiable two-dimensional property on the entire four-outcome simplex

Write `x = 20 p₀ − 5`, `y = 20 p₁ − 5`, `z = 20 p₂ − 5`. These are expectations of
bounded random variables. We study `(x + f(z)y, z)` on the full simplex. At `f = id`
it has affine fibers, no exact finite trade, and an obstruction on the interior box
`|x| ≤ 2, |y| ≤ 1, |z| ≤ 1`. This allows arbitrary real losses, including discontinuous ones.
-/

noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal

namespace Elicitation.Twist

abbrev Law := ProbabilityMeasure (Fin 4)

def coord (p : Law) (i : Fin 4) : ℝ := 20 * p.toMeasure.real {i} - 5

def twisted (f : ℝ → ℝ) (P : Set Law) (p : P) : ℝ × ℝ :=
  (coord p.val 0 + f (coord p.val 2) * coord p.val 1, coord p.val 2)

/-- Each level set is exactly the intersection with two affine equations. -/
theorem twisted_cell (f : ℝ → ℝ) (P : Set Law) (a z : ℝ) :
    cells (twisted f P) (a, z) =
    {p | coord p.val 0 + f z * coord p.val 1 = a ∧ coord p.val 2 = z} := by
  ext p
  simp only [cells, mem_ofPred_eq, twisted, Prod.mk.injEq]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by simpa only [h₂] using h₁, h₂⟩

private def weights (x y z : ℝ) : Fin 4 → ℝ :=
  ![(x+5)/20, (y+5)/20, (z+5)/20, (5-x-y-z)/20]

theorem in_simplex {x y z : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    ∃ p : Law, coord p 0 = x ∧ coord p 1 = y ∧ coord p 2 = z := by
  have pos (i : Fin 4) : 0 ≤ weights x y z i := by
    rw [abs_le] at hx hy hz
    fin_cases i <;> norm_num [weights] <;> linarith
  have one : ∑ i, weights x y z i = 1 := by
    rw [Fin.sum_univ_four]
    change (x+5)/20 + (y+5)/20 + (z+5)/20 + (5-x-y-z)/20 = 1
    ring
  have sum : ∑ i, ENNReal.ofReal (weights x y z i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => pos i), one, ENNReal.ofReal_one]
  let m := PMF.ofFintype (fun i => ENNReal.ofReal (weights x y z i)) sum
  let p : Law := ⟨m.toMeasure, inferInstance⟩
  have h (i : Fin 4) : p.toMeasure.real {i} = weights x y z i := by
    change (m.toMeasure {i}).toReal = _
    rw [m.toMeasure_apply_singleton _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (pos i)
  refine ⟨p, ?_⟩
  simp only [coord, h]
  change 20*((x+5)/20)-5 = x ∧ 20*((y+5)/20)-5 = y ∧ 20*((z+5)/20)-5 = z
  exact ⟨by ring, by ring, by ring⟩

theorem mass (p : Law) : p.toMeasure.real {0} + p.toMeasure.real {1} +
    p.toMeasure.real {2} + p.toMeasure.real {3} = 1 := by
  simpa only [Fin.sum_univ_four, Finset.coe_univ, probReal_univ] using
    (sum_measureReal_singleton (μ := p.toMeasure) Finset.univ)

/-- Every loss on four outcomes induces affine scores in our chart. -/
def fromLoss (L : ℝ × ℝ → Fin 4 → ℝ) : Scores where
  A a z := (L (a,z) 3 - L (a,z) 0)/20
  B a z := (L (a,z) 3 - L (a,z) 1)/20
  C a z := (L (a,z) 3 - L (a,z) 2)/20
  D a z := -(L (a,z) 0 + L (a,z) 1 + L (a,z) 2 + L (a,z) 3)/4

theorem fromLoss_eval (L : ℝ × ℝ → Fin 4 → ℝ) (p : Law) (a z : ℝ) :
    (fromLoss L).eval a z (coord p 0) (coord p 1) (coord p 2) =
      -(∫ i, L (a,z) i ∂p.toMeasure) := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_four]
  simp only [fromLoss, Scores.eval, smul_eq_mul, coord]
  linarith only [congrArg (fun t => t * L (a,z) 3) (mass p)]

/-- All bounded twists on the inner height interval obey this necessary condition;
`f` can behave arbitrarily outside it. -/
theorem simplex_rigid (f : ℝ → ℝ) (hf : ∀ z ∈ Ioo (-1) 1, |f z| ≤ 1)
    (he : Elicitable (twisted f univ)) {z w : ℝ} (hz : z ∈ Ioo (-1) 1)
    (hw : w ∈ Ioo (-1) 1) : f z = f w := by
  obtain ⟨L, _, hL⟩ := he
  have win (a : ℝ) (ha : a ∈ band) (t : ℝ) (ht : t ∈ Ioo (-1) 1) (y : ℝ) (hy : y ∈ band)
      (b u : ℝ) (ne : (a,t) ≠ (b,u)) :
      (fromLoss L).eval b u (a - f t*y) y t < (fromLoss L).eval a t (a - f t*y) y t := by
    have hxy : |a - f t * y| ≤ 2 := by
      have aux := abs_sub_le a 0 (f t * y)
      rw [sub_zero, zero_sub, abs_neg, abs_mul] at aux
      have hmul := mul_le_one₀ (hf t ht) (abs_nonneg y) (abs_le.mpr hy)
      linarith only [aux, hmul, abs_le.mpr ha]
    obtain ⟨p, h₁, h₂, h₃⟩ := in_simplex hxy (abs_le.mpr hy) (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)
    let p' : (univ : Set Law) := ⟨p, mem_univ _⟩
    have eq : twisted f univ p' = (a,t) := by
      simp only [twisted, p', h₁, h₂, h₃, sub_add_cancel]
    have h := (singleton_min_iff (fun r => ∫ i, L r i ∂p.toMeasure) _).mp (hL p')
    rw [eq] at h
    rw [← h₁, ← h₂, ← h₃, fromLoss_eval, fromLoss_eval, neg_lt_neg_iff, h₃]
    exact h _ ne
  apply Scores.rigid (s := fromLoss L) _ _ hz hw
  · intro a ha t ht b _ u _ y hy
    rcases eq_or_ne (a,t) (b,u) with eq | ne
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact le_rfl
    · exact (win _ ha _ ht _ hy b u ne).le
  · intro t ht
    constructor
    · simpa using win (-1) (by norm_num [band]) t ht 0 (by norm_num [band]) 0 t (by simp)
    · simpa using win 1 (by norm_num [band]) t ht 0 (by norm_num [band]) 0 t (by simp)

theorem full_simplex : ¬ Elicitable (twisted id univ) := by
  intro h
  have he := simplex_rigid id (fun _ hx => abs_le.mpr ⟨hx.1.le,hx.2.le⟩) h
    (z := 0) (w := 1/2) (by norm_num) (by norm_num)
  norm_num at he

/-- An affine observable with the indicated coordinate as mean. -/
private def X (P : Set Law) (i : Fin 4) : Tests P :=
  ⟨fun j => (if j = i then 20 else 0) - 5, measurable_of_finite _, fun _ => Integrable.of_finite⟩

private theorem mean_X {P : Set Law} (p : P) (i : Fin 4) :
    expect p (X P i) = coord p.val i := by
  change (∫ j, ((if j = i then 20 else 0) - (5:ℝ)) ∂p.val.toMeasure) = _
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul, sum_measureReal_singleton,
    Finset.coe_univ, probReal_univ, coord, one_mul]
  ring

private def linearLoss {P : Set Law} (X : Tests P) (r : ℝ) : Tests P :=
  ⟨fun _ => r^2, measurable_const, fun _ => integrable_const _⟩ - (2*r) • X

private theorem mean_loss {P : Set Law} (p : P) (X : Tests P) (r : ℝ) :
    expect p (linearLoss X r) = r^2 - 2*r * expect p X := by
  rw [linearLoss, map_sub, map_smul, smul_eq_mul]
  congr 1
  change (∫ _ : Fin 4, r^2 ∂p.val.toMeasure) = _
  rw [integral_const, probReal_univ, one_smul]

/-- Every finite trade fails, for arbitrary `f`: prioritize getting `z` right,
then elicit the now fixed linear coordinate `x + f(z)y`. -/
theorem no_finite_trade (f : ℝ → ℝ) (P : Set Law) : NoExactBalance (twisted f P) := by
  apply lexicographic _ (fun r => linearLoss (X P 2) r.2)
    (fun r => linearLoss (X P 0 + f r.2 • X P 1) r.1)
  · intro p q
    simp only [twisted, mean_loss, mean_X]
    linarith only [sq_nonneg (coord p.val 2 - coord q.val 2)]
  · intro p q ne eq
    simp only [twisted, mean_loss, mean_X] at eq
    have hz : coord p.val 2 = coord q.val 2 := by
      by_contra h
      linarith only [eq, sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
    simp only [twisted, mean_loss, map_add, map_smul, smul_eq_mul, mean_X, ← hz] at ne ⊢
    have h₁ : coord p.val 0 + f (coord p.val 2) * coord p.val 1 ≠
        coord q.val 0 + f (coord p.val 2) * coord q.val 1 := fun h => ne (by rw [h])
    linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h₁)]

/-- The finite-to-infinite failure occurs on the entire four-outcome simplex. -/
theorem finite_vs_all : (∀ P : Set Law, P.Finite → Elicitable (twisted id P)) ∧
    NoExactBalance (twisted id univ) ∧ ¬ Elicitable (twisted id univ) := by
  refine ⟨fun P hP => ?_, no_finite_trade _ _, full_simplex⟩
  have : Finite P := hP.to_subtype
  exact (finite_laws _).mpr (no_finite_trade _ _)

end Elicitation.Twist
