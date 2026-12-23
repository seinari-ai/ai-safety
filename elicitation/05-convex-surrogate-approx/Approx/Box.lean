import Approx.Sweep
import Approx.Moments

/-! # A continuous antipodal box of relevance laws

Two product laws have complementary inclusion probabilities. Both laws
have at least one certain hit and one certain miss. This realizes the full
range of marginal differences, independently of alphabet size.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.Box
open Targets Targets.Sphere Chain

variable {X : Type*} [Fintype X] [DecidableEq X]

def mass (p : Vector X) (s : Finset X) := (∏ i ∈ s, p i) * ∏ i ∈ sᶜ, (1 - p i)

theorem total (p : Vector X) : ∑ s, mass p s = 1 := by
  simpa [mass] using (Fintype.prod_add p (fun i => 1-p i)).symm

theorem marginal (p : Vector X) (i : X) : ∑ s, (if i ∈ s then mass p s else 0) = p i := by
  let q (j : X) := if i = j then 0 else 1-p j
  have he (s : Finset X) : (if i ∈ s then mass p s else 0) =
      (∏ j ∈ s, p j) * ∏ j ∈ sᶜ, q j := by
    by_cases hi : i ∈ s
    · rw [if_pos hi,mass]; congr 1
      exact prod_congr rfl fun j hj => (if_neg (show i ≠ j from fun h =>
        (mem_compl.mp hj) (h ▸ hi))).symm
    rw [if_neg hi,prod_eq_zero (mem_compl.mpr hi) (show q i = 0 from if_pos rfl),mul_zero]
  simp_rw [he]
  rw [← Fintype.prod_add,← mul_prod_erase _ _ (mem_univ i)]
  have h : (∏ j ∈ univ.erase i, (p j + q j)) = 1 := by
    apply prod_eq_one; intro j hj
    simp [q,Ne.symm (mem_erase.mp hj).1]
  simp [h,q]

/-- Independent inclusions lift any continuous family of marginals to laws. -/
def independent (p : Vector X) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : Law (Finset X) :=
  ⟨mass p,fun _ => mul_nonneg (prod_nonneg fun i _ => (hp i).1)
    (prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2),total _⟩

theorem lift_continuous {Z : Type*} [TopologicalSpace Z] {p : Z → Vector X}
    (hp : ∀ x i, 0 ≤ p x i ∧ p x i ≤ 1) (hc : ∀ i, Continuous (fun x => p x i)) :
    Continuous (obs ∘ fun x => independent (p x) (hp x)) :=
  continuous_pi fun _ => (continuous_finsetProd _ fun j _ => hc j).mul
    (continuous_finsetProd _ fun j _ => continuous_const.sub (hc j))

variable [Nonempty X]

def prob (x : Directions X) (i : X) := (1 + min 1 (max (-1) (Sweep.swing x i)))/2

omit [DecidableEq X] [Nonempty X] in
theorem range (x : Directions X) (i : X) : 0 ≤ prob x i ∧ prob x i ≤ 1 := by
  unfold prob
  constructor
  · have h : (-1:ℝ) ≤ min 1 (max (-1) (Sweep.swing x i)) := le_min (by norm_num) (le_max_left ..)
    linarith
  linarith [min_le_left (1:ℝ) (max (-1) (Sweep.swing x i))]

omit [DecidableEq X] [Nonempty X] in
theorem add (x : Directions X) (i : X) : prob x i + prob (-x) i = 1 := by
  simp only [prob,Sweep.odd]; rcases le_total (Sweep.swing x i) (-1) with h|h
  · rw [max_eq_left h,min_eq_right (by norm_num : (-1:ℝ) ≤ 1),min_eq_left
      (le_max_of_le_right (by linarith : 1 ≤ -Sweep.swing x i))]; norm_num
  rcases le_total (Sweep.swing x i) 1 with h'|h'
  · rw [max_eq_right h,min_eq_right h',max_eq_right (by linarith : -1 ≤ -Sweep.swing x i),
      min_eq_right (by linarith : -Sweep.swing x i ≤ 1)]; ring
  rw [max_eq_right h,min_eq_left h',max_eq_left (by linarith : -Sweep.swing x i ≤ -1),
    min_eq_right (by norm_num : (-1:ℝ) ≤ 1)]; norm_num

omit [DecidableEq X] in
theorem extreme (x : Directions X) : ∃ i, prob x i = 1 := by
  obtain ⟨i,hi⟩ := Sweep.extreme x
  have h : (1:ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  refine ⟨i,?_⟩
  rw [prob,min_eq_left (le_max_of_le_right (h.trans hi))]; norm_num

def law (x : Directions X) : Law (Finset X) :=
  independent (prob x) (range x)

omit [Nonempty X] in
theorem continuous : Continuous (obs ∘ law (X := X)) := by
  exact lift_continuous range fun i =>
    (continuous_const.add (continuous_const.min (continuous_const.max (Sweep.flow i)))).div_const _

omit [Nonempty X] in
theorem included (p : Vector X) (i : X) : contain (fun _ => 1) (mass p) {i} = p i := by
  let F := (LinearMap.proj {i}).comp (contain (X := X) (fun _ => 1))
  change F (mass p) = _
  rw [← sum_basis _ F]
  simpa [F,contain_atom,mul_ite] using marginal p i

end ConvexReports.Approx.Box
