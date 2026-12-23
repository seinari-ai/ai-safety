import SmoothRates.Round
import SmoothRates.Interpolation

/-!
# Same-space smoothing of every finite polyhedral loss

The envelope here is sectionwise: each outcome uses its own proximal point.
The rounding is joint, so it passes through every nonnegative mixture.
-/

noncomputable section
open Set Module ConvexReports
namespace SmoothRates.Polyhedral
open Interpolation

variable {E Y J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Finite J] [Nonempty J]
  (D : J → Panel Y E) {M α B ρ : ℝ}

/-- Deflate each affine piece so that admissible caps are exactly the points
of the original epigraph, in center-height coordinates. -/
def lowered (M : ℝ) (y : Y) (j : J) (x : E) :=
  (D j).eval y x - M * ‖offset D 0 M y 0 j‖^2

omit [Finite J] [Nonempty J] in
theorem convex_lowered (M : ℝ) (y : Y) (j : J) : ConvexOn ℝ univ (lowered D M y j) := by
  apply of_tangents
  refine fun x => ⟨(D j).slope y,fun z => ?_⟩
  rw [lowered,lowered,Panel.eval,Panel.eval,map_sub]; linarith

omit [Finite J] [Nonempty J] in
theorem plane_test (hM : 0 < M) (y : Y) (j : J) (a : E) (b : ℝ) :
    (∀ u, lowered D M y j u ≤ b + M * ‖u-a‖^2) ↔ (D j).eval y a ≤ b := by
  have h := cost_test (D := D) hM y 0 j a (b + M * ‖offset D 0 M y 0 j‖^2)
  simp only [obstacle,zero_mul,add_zero,sub_zero,add_le_add_iff_right] at h
  rw [← h]; apply forall_congr'; intro u
  unfold lowered; constructor <;> intro hu <;> linarith

omit [Nonempty J] in
def cap (hM : 0 < M) (y : Y) (a : E) : Caps.Cap (lowered D M y) M :=
  ⟨a,Panel.roof D y a,fun j => (plane_test D hM y j a _).mpr (under D j y a)⟩

def moreau (M : ℝ) : Loss Y E := fun y => Caps.roof (lowered D M y) M

theorem window (hM : 0 < M) (y : Y) : Window 0 M (moreau D M y) := by
  have : Nonempty (Caps.Cap (lowered D M y) M) := ⟨cap D hM y 0⟩
  exact Caps.window (convex_lowered D M y) hM.le

theorem trial (hM : 0 < M) (y : Y) (x h : E) :
    moreau D M y x ≤ Panel.roof D y (x+h) + M * ‖h‖^2 := by
  have he := Caps.upper (cap D hM y (x+h)) x
  simpa [moreau,Caps.value,cap] using he

theorem floor (hM : 0 < M) (y : Y) (x : E) (b : ℝ)
    (hb : ∀ h, b ≤ Panel.roof D y (x+h) + M * ‖h‖^2) : b ≤ moreau D M y x := by
  have : Nonempty (Caps.Cap (lowered D M y) M) := ⟨cap D hM y 0⟩
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨q,rfl⟩
  have hl : Panel.roof D y q.center ≤ q.height :=
    Panel.roof_le fun j => (plane_test D hM y j q.center _).mp (q.above j)
  have hh := hb (q.center-x)
  rw [add_sub_cancel,norm_sub_rev] at hh
  exact hh.trans (add_le_add_left hl _)

/-- The two inequalities pin down the infimum without any proximal choice. -/
theorem formula (hM : 0 < M) (y : Y) (x : E) :
    moreau D M y x = sInf (range (fun h => Panel.roof D y (x+h) + M * ‖h‖^2)) := by
  have hl : moreau D M y x ∈ lowerBounds
      (range (fun h => Panel.roof D y (x+h) + M * ‖h‖^2)) := by
    rintro _ ⟨h,rfl⟩; exact trial D hM y x h
  exact le_antisymm (le_csInf (range_nonempty _) hl)
    (floor D hM y x _ fun h => csInf_le ⟨_,hl⟩ (mem_range_self h))

theorem near_floor (hM : 0 < M) (hB : BoundedSlopes D B) (hr : 0 < ρ) (hc : B ≤ M*ρ)
    (y : Y) (x : E) (b : ℝ)
    (hb : ∀ h, ‖h‖ ≤ ρ → b ≤ Panel.roof D y (x+h) + M * ‖h‖^2) : b ≤ moreau D M y x := by
  apply floor D hM
  intro h
  rcases le_total ‖h‖ ρ with he|he
  · exact hb h he
  have ho : b ≤ Panel.roof D y x := by simpa using hb 0 (by simpa using hr.le)
  have hl := hc.trans (mul_le_mul_of_nonneg_left he hM.le)
  linarith [movement D hB y x h,mul_le_mul_of_nonneg_right hl (norm_nonneg h)]

theorem proximity (hM : 0 < M) (hB : BoundedSlopes D B) (y : Y) (x : E) :
    Panel.roof D y x - B^2 / (4*M) ≤ moreau D M y x ∧ moreau D M y x ≤ Panel.roof D y x := by
  refine ⟨floor D hM y x _ (fun h => ?_),by simpa using trial D hM y x 0⟩
  have hs : B * ‖h‖ - M * ‖h‖^2 ≤ B^2 / (4*M) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [sq_nonneg (B - 2*M*‖h‖)]
  linarith [movement D hB y x h]

variable [Finite Y]

/-- A single rounding map works for every sufficiently small Moreau parameter
`1/(2*M)` and every distribution. -/
theorem comparison (ha : 0 < α) (hb : α < 1) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∃ R : E → E, ∀ M ≥ M₀, ∀ x v y,
      moreau D M y (x + α • (v - R x)) ≤ moreau D M y x +
        α * (Panel.roof D y v - Panel.roof D y (R x)) := by
  obtain ⟨B,hp,hB⟩ := bound D
  obtain ⟨ρ,hr,h⟩ := robust D ha hb hp hB
  choose R hR using h
  refine ⟨B/ρ,div_pos hp hr,R,fun M hM x v y => ?_⟩
  have hm := (div_pos hp hr).trans_le hM
  rw [← sub_le_iff_le_add]
  apply near_floor D hm hB hr ((div_le_iff₀ hr).mp hM)
  intro k hk
  linarith [hR x v y k hk,trial D hm y (x + α • (v - R x)) k]

end SmoothRates.Polyhedral
