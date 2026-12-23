import SmoothRates.Shells
import SmoothRates.Geometry

/-! A single ordinary square loss solves the shell experiment at the root rate. -/

noncomputable section
open Set Module ConvexReports
open scoped Classical
namespace SmoothRates

theorem square_window (a : ℝ) : Window 1 1 (fun u : ℝ => (u-a)^2) := by
  intro x
  refine ⟨(2*(x-a)) • LinearMap.id,fun z => ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs,sq_abs]
  constructor <;> linarith

namespace Shells
variable {J : Type*} [Fintype J] {j : J}

def code (j : J) (y : Outcome J) : ℝ :=
  if y.1 = j then (if y.2 then Fintype.card J else -(Fintype.card J : ℝ)) else 0

def scalar (j : J) (y : Outcome J) (r : ℝ) := (r-code j y)^2

theorem regular (j : J) (y : Outcome J) :
    Window 1 1 (scalar j y) ∧ Smooth 2 (scalar j y) ∧ ConvexOn ℝ univ (scalar j y) := by
  have h : Window 1 1 (scalar j y) := square_window _
  exact ⟨h,by simpa using h.smooth zero_le_one zero_le_one,h.convex zero_le_one⟩

theorem code_mean (j : J) (x : Vector J) :
    ∑ y, weights x y * code j y = 2 * Fintype.card J * x j := by
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single j]
  · simp [code,yes,no]; ring
  · intro i hi; simp [code,hi]

theorem square_risk (j : J) (x : Vector J) (r : ℝ) :
    risk (scalar j) (weights x) r - risk (scalar j) (weights x) (x j) =
      2 * Fintype.card J * (r-x j)^2 := by
  have e (y : Outcome J) : weights x y * scalar j y r - weights x y * scalar j y (x j) =
      weights x y * (r^2 - x j^2) - weights x y * code j y * (2*(r-x j)) := by
    unfold scalar; ring
  simp only [risk,← Finset.sum_sub_distrib]
  simp_rw [e, Finset.sum_sub_distrib,← Finset.sum_mul,total,code_mean]; ring

def read (J : Type*) [Fintype J] (u : ℝ) : Action J :=
  if h : ∃ a : Action J, band a u then h.choose else fun _ => false

theorem decoded {u : ℝ} {a : Action J} (h : band a u) : read J u = a := by
  have he : ∃ a : Action J, band a u := ⟨a,h⟩
  rw [read,dif_pos he]
  exact unique he.choose_spec h

theorem near (d : Law j) (u : ℝ) (hu : |u-d.bias j| < |d.bias j|/4) :
    read J u = answers d.bias := by
  obtain ⟨n,hl,hh⟩ := d.tagged
  apply decoded
  obtain ⟨hl',hh'⟩ := abs_lt.mp ((abs_abs_sub_abs_le_abs_sub u (d.bias j)).trans_lt hu)
  exact ⟨n,by linarith [d.largest.1],by linarith [d.largest.1]⟩

theorem upper_gap (d : Law j) (u : ℝ) : gap d (read J u) ≤ 4 * Fintype.card J * |u-d.bias j| := by
  by_cases h : read J u = answers d.bias
  · simp only [gap,regret,err,h,if_true,Finset.sum_const_zero]; positivity
  have hs := le_of_not_gt (fun he => h (near d u he))
  have hh (i : J) (_ : i ∈ Finset.univ) : err d.bias (read J u) i ≤ |d.bias j| := by
    unfold err; split
    · exact abs_nonneg _
    · exact d.largest.2 i
  have hle := Finset.sum_le_card_nsmul _ _ _ hh
  rw [Finset.card_univ,nsmul_eq_mul] at hle
  apply hle.trans
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (Fintype.card J))]

theorem root_rate (j : J) :
    Transfer (P (j := j)) (Root gap) (scalar j) (read J) (1/(8 * Fintype.card J)) := by
  have : Nonempty J := ⟨j⟩
  have hp : 0 < (Fintype.card J : ℝ) := by positivity
  refine ⟨by positivity,fun d => ?_,fun d b hb u => ?_⟩
  · refine ⟨risk (scalar j) (P d) (d.bias j),?_⟩
    rintro _ ⟨v,rfl⟩
    apply sub_nonneg.mp
    rw [P,square_risk]; positivity
  · have he := pow_le_pow_left₀ (gap_nonneg _ _) (upper_gap d u) 2
    rw [mul_pow,sq_abs] at he
    apply le_trans (add_le_add_left (hb (d.bias j)) _)
    rw [← le_sub_iff_add_le',P,square_risk,Root]
    field_simp; linarith

end Shells
end SmoothRates
