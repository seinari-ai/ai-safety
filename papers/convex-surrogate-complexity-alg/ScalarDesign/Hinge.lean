import ScalarDesign.Pieces
import ScalarDesign.Sign

/-!
A simplex with its d+1 facets charged to distinct outcomes. A linear tilt
selects the origin at the center and a nonzero vertex at other laws. The
link reads the sum of coordinates; its gap holds on the entire report space.
-/

open ConvexReports Finset
open scoped Classical
noncomputable section
namespace ScalarDesign.Hinge
open Center Pieces

variable {Y K : Type*} [Fintype Y] [Fintype K]

def intercept : Option K → ℝ
  | none => -1
  | some _ => 0

def normal : Option K → V K →ₗ[ℝ] ℝ
  | none => ∑ k, LinearMap.proj k
  | some k => -LinearMap.proj k

def penalty (i : Option K) (u : V K) := max 0 (intercept i + normal i u)

structure Design (Y K : Type*) where
  own : Option K ↪ Y
  a : Y → V K
  W : ℝ
  pos : 0 < W

namespace Design
variable (D : Design Y K)

def slope (y : Y) : V K →ₗ[ℝ] ℝ := -(∑ k, D.a y k • LinearMap.proj k)

def fine (y : Y) (u : V K) :=
  ∑ i, if D.own i = y then D.W * penalty i u else 0

def loss (y : Y) (u : V K) := D.slope y u + D.fine y u

def tilt (q : V Y) (k : K) := ∑ y, q y * D.a y k

def weight (q : V Y) (i : Option K) := q (D.own i) * D.W

omit [Fintype Y] in
theorem own_fine (i : Option K) (u : V K) : D.fine (D.own i) u = D.W * penalty i u := by
  simp [fine,D.own.injective.eq_iff]

omit [Fintype Y] in
theorem free_fine (y : Y) (hy : ¬∃ i, D.own i = y) (u : V K) : D.fine y u = 0 := by
  exact sum_eq_zero (fun i _ => if_neg (fun h => hy ⟨i,h⟩))

omit [Fintype Y] in
theorem convex : ConvexLoss D.loss := by
  intro y
  refine (D.slope y).convexOn convex_univ |>.add (g := D.fine y) ?_
  by_cases he : ∃ i, D.own i = y
  · obtain ⟨i,rfl⟩ := he
    have hh := (convexOn_const (0:ℝ) (convex_univ (𝕜 := ℝ) (E := V K))).sup
      ((convexOn_const (intercept i) convex_univ).add ((normal i).convexOn convex_univ))
    rw [show D.fine (D.own i) = fun u => D.W * penalty i u from funext (D.own_fine i)]
    exact hh.smul D.pos.le
  rw [show D.fine y = fun _ => 0 from funext (D.free_fine y he)]
  exact convexOn_const _ convex_univ

/-- An explicit Chart with d+1 extra forms and one or zero per outcome. -/
def chart : Chart D.loss (Option K) where
  D := LinearMap.pi (fun i => D.W • normal i)
  a := fun i => D.W * intercept i
  owner := D.own
  b := 0
  s := D.slope
  le := by
    intro y u r
    simp only [loss,Pi.zero_apply,zero_add,add_le_add_iff_left,LinearMap.pi_apply,
      LinearMap.smul_apply,smul_eq_mul]
    by_cases he : ∃ i, D.own i = y
    · obtain ⟨i,rfl⟩ := he
      rw [D.own_fine,penalty,mul_max_of_nonneg _ _ D.pos.le,mul_zero,mul_add,max_le_iff]
      simp [D.own.injective.eq_iff]
    rw [D.free_fine y he]
    exact ⟨fun h => ⟨h,fun i hi => (he ⟨i,hi⟩).elim⟩,fun h => h.1⟩

theorem formula (q : V Y) (u : V K) : risk D.loss q u =
    D.weight q none * max 0 ((∑ k, u k) - 1) +
    ∑ k, (D.weight q (some k) * max 0 (-u k) - D.tilt q k * u k) := by
  have hlin : ∑ y, q y * D.slope y u = -(∑ k, D.tilt q k * u k) := by
    simp only [slope,LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.proj_apply,smul_eq_mul,mul_neg,sum_neg_distrib,mul_sum,tilt,sum_mul,mul_assoc]
    rw [sum_comm]
  have hpen : ∑ y, q y * D.fine y u = ∑ i, D.weight q i * penalty i u := by
    simp only [fine,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    simp [weight,mul_assoc]
  simp only [risk,loss,mul_add,sum_add_distrib,hlin,hpen,Fintype.sum_option,penalty,
    intercept,normal,LinearMap.sum_apply,LinearMap.proj_apply,LinearMap.neg_apply,
    zero_add,sum_sub_distrib]
  rw [neg_add_eq_sub]; ring_nf

theorem lower (q : V Y) (u : V K) (t : ℝ)
    (hl : ∀ k, D.tilt q k ≤ t) (hu : ∀ k, t - D.tilt q k ≤ D.weight q (some k)) :
    D.weight q none * max 0 ((∑ k, u k) - 1) - t * (∑ k, u k) ≤ risk D.loss q u := by
  rw [D.formula,sub_eq_add_neg,mul_sum,← sum_neg_distrib]
  refine add_le_add_right (sum_le_sum ?_) _
  intro k _
  rcases le_total (u k) 0 with he|he
  · rw [max_eq_right (by linarith : 0 ≤ -u k)]
    nlinarith [mul_le_mul_of_nonneg_right (hu k) (neg_nonneg.mpr he)]
  rw [max_eq_left (neg_nonpos.mpr he),mul_zero]
  linarith [mul_le_mul_of_nonneg_right (hl k) he]

theorem origin (q : V Y) : risk D.loss q 0 = 0 := by simp [D.formula]

theorem site (q : V Y) (i : K) : risk D.loss q (Sign.e i) = -D.tilt q i := by
  rw [D.formula]
  have hn (k : K) : max 0 (-(Sign.e i k)) = 0 := max_eq_left (neg_nonpos.mpr (by
    unfold Sign.e; split <;> norm_num))
  simp only [hn,mul_zero,zero_sub,sum_neg_distrib]
  simp [Sign.e,mul_ite]

/-- Upper bounds on the tilts and the price paid for leaving the simplex. -/
def Valid (q : V Y) (t : ℝ) :=
  (∀ k, D.tilt q k ≤ t) ∧ (∀ k, t - D.tilt q k ≤ D.weight q (some k)) ∧
    t ≤ D.weight q none

def link (u : V K) := decide (1/2 < ∑ k, u k)

theorem bound {q : V Y} {t : ℝ} (h : D.Valid q t) (ht : 0 ≤ t) (u : V K) :
    -t ≤ risk D.loss q u := by
  have hp := mul_le_mul_of_nonneg_right h.2.2 (le_max_left 0 ((∑ k, u k) - 1))
  have hq := mul_le_mul_of_nonneg_left (le_max_right 0 ((∑ k, u k) - 1)) ht
  linarith [D.lower q u t h.1 h.2.1]

theorem calibrates {p : V Y} {S : Set (V Y)} (h₀ : D.Valid p 0)
    (hp : ∃ t, t < 0 ∧ ∀ k, D.tilt p k ≤ t)
    (hq : ∀ q ∈ S, ∃ k, 0 < D.tilt q k ∧ D.Valid q (D.tilt q k)) :
    Calibrated (law p S) (truth S) D.loss link := by
  intro i
  cases i with
  | none =>
    obtain ⟨t,ht,ha⟩ := hp
    have hu (k) : t - D.tilt p k ≤ D.weight p (some k) := by linarith [h₀.2.1 k]
    refine ⟨⟨-0,by rintro _ ⟨u,rfl⟩; exact D.bound h₀ le_rfl u⟩,0,-t/2,by linarith,fun u hw => ?_⟩
    have hs : 1/2 < ∑ k, u k := by simpa [truth,link] using hw
    change risk D.loss p 0 + _ ≤ risk D.loss p u
    rw [D.origin]
    have he := mul_nonneg h₀.2.2 (le_max_left 0 ((∑ k, u k) - 1))
    linarith [D.lower p u t ha hu,mul_le_mul_of_nonpos_left hs.le ht.le]
  | some q =>
    obtain ⟨k,hk,hv⟩ := hq q.val q.property
    refine ⟨⟨-D.tilt q.val k,by rintro _ ⟨u,rfl⟩; exact D.bound hv hk.le u⟩,
      Sign.e k,D.tilt q.val k/2,by positivity,fun u hw => ?_⟩
    have hs : (∑ k, u k) ≤ 1/2 := by simpa [truth,link] using hw
    change risk D.loss q.val (Sign.e k) + _ ≤ risk D.loss q.val u
    rw [D.site]
    have he := mul_nonneg (hk.le.trans hv.2.2) (le_max_left 0 ((∑ k, u k) - 1))
    linarith [D.lower q.val u _ hv.1 hv.2.1,mul_le_mul_of_nonneg_left hs hk.le]

end Design
end ScalarDesign.Hinge
