import ConvexReports.Panel

/-!
# Affine interpolation under prescribed heights

An array of panels is enough to construct the outcome functions. The upper
bound condition on the array is automatic for finite experiments.
-/

noncomputable section
open Set Module
open scoped Classical
namespace ConvexReports

variable {J I Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Panel

/-- Global finiteness of every outcome envelope. -/
def Bounded (D : J → Panel Y E) :=
  ∀ y u, BddAbove (range (fun j => (D j).eval y u))

/-- The smallest loss meeting all the lower constraints. -/
def roof (D : J → Panel Y E) : Loss Y E :=
  fun y u => sSup (range (fun j => (D j).eval y u))

theorem bounded_finite [Finite J] (D : J → Panel Y E) : Bounded D :=
  fun _ _ => (finite_range _).bddAbove

theorem bounded_of_under {D : J → Panel Y E} {L : Loss Y E}
    (h : ∀ j, (D j).Under L) : Bounded D := by
  refine fun y u => ⟨L y u, ?_⟩
  rintro _ ⟨j,rfl⟩
  exact h j y u

theorem under_roof {D : J → Panel Y E} (h : Bounded D) (j : J) : (D j).Under (roof D) :=
  fun y u => le_csSup (h y u) (mem_range_self j)

variable [Nonempty J]

theorem roof_le {D : J → Panel Y E} {y : Y} {u : E} {b : ℝ} (h : ∀ j, (D j).eval y u ≤ b) :
    roof D y u ≤ b := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨j,rfl⟩
  exact h j

theorem roof_convex {D : J → Panel Y E} (h : Bounded D) : ConvexLoss (roof D) := by
  refine fun y => ⟨convex_univ, fun x _ z _ a b ha hb hab => roof_le fun j => ?_⟩
  rw [eval_mix _ _ _ _ _ _ hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (under_roof h j y x) ha)
    (mul_le_mul_of_nonneg_left (under_roof h j y z) hb)

end Panel

/-- A geometric upper constraint at a marked report, one height per outcome. -/
structure Marks (Y I E : Type*) where
  site : I → E
  height : I → Vector Y

namespace Marks
variable (M : Marks Y I E)

def admits (D : Panel Y E) := ∀ i y, D.eval y (M.site i) ≤ M.height i y

variable [Fintype Y]

def cost (P : I → Vector Y) (i : I) := ∑ y, P i y * M.height i y

theorem anchored [Nonempty J] {P : I → Vector Y} (hp : ∀ i y, 0 ≤ P i y)
    {D : J → Panel Y E} (h : ∀ j, M.admits (D j)) (i : I) :
    risk (Panel.roof D) (P i) (M.site i) ≤ M.cost P i := by
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (Panel.roof_le (fun j => h j i y)) (hp i y)

end Marks

/-- One balancing floor per law, independent of the cuts separating incompatible
families. This prevents an unbounded-below risk on any promised law. -/
structure Floors [Fintype Y] (P : I → Vector Y) (M : Marks Y I E) where
  atLaw : I → Panel Y E
  balance : ∀ i, (atLaw i).price (P i) = 0
  valid : ∀ i, M.admits (atLaw i)

variable [Fintype Y]

/-- Extraction from an arbitrary convex surrogate. The optional equality of
anchor cost and floor is used for exact, attained indirect elicitation. -/
theorem extract_floors [FiniteDimensional ℝ E] {P : I → Vector Y} (hp : ∀ i y, 0 ≤ P i y)
    {L : Loss Y E} (hL : ConvexLoss L) (hfin : ∀ i, FiniteRisk L (P i)) (v : I → E) :
    ∃ F : Floors P (⟨v, fun i y => L y (v i)⟩ : Marks Y I E),
      (∀ i, (F.atLaw i).Under L) ∧
      ∀ i, Best L (P i) (v i) → risk L (P i) (v i) ≤ (F.atLaw i).value (P i) := by
  let b (i : I) := sInf (range (risk L (P i)))
  have h (i : I) := support hL (hp i) (b i) (fun u => csInf_le (hfin i) (mem_range_self u))
  choose D hu hz hd using h
  refine ⟨⟨D,hz,fun i k y => hu i y (v k)⟩,hu,fun i hi => le_trans ?_ (hd i)⟩
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨u,rfl⟩
  exact hi u

end ConvexReports
