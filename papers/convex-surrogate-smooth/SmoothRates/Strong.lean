import SmoothRates.Pinball
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Strong convexity and the matching upper bound

A common positive curvature gives attainment without differentiability.
The upper bound regresses *differences of costs*, one reference deleted.
-/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates
variable {Y E : Type*} [Fintype Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Loss Y E} {m : ℝ}

omit [FiniteDimensional ℝ E] in
theorem strong_risk (h : ∀ y, StrongConvexOn univ m (L y)) (p : Law Y) :
    StrongConvexOn univ m (risk L (mass p)) := by
  rw [strongConvexOn_iff_convex]
  have hc := convex_risk (L := fun y x => L y x - m / 2 * ‖x‖ ^ 2)
    (fun y => strongConvexOn_iff_convex.mp (h y)) p
  have he : ∑ y, mass p y = 1 := p.property.2
  unfold risk at hc
  simpa only [risk,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,he,one_mul] using hc

theorem strong_min {f : E → ℝ} (hm : 0 < m) (hf : StrongConvexOn univ m f) :
    ∃ x, ∀ z, f x ≤ f z := by
  obtain ⟨g,b,hg,he⟩ := outcome_support (strongConvexOn_iff_convex.mp hf) 0
  have hc := continuousOn_univ.mp ((hf.strictConvexOn hm).convexOn.continuousOn isOpen_univ)
  have : ProperSpace E := FiniteDimensional.proper_real E
  let G := LinearMap.toContinuousLinearMap g
  let r := ‖G‖/(m/2)
  have hr : 0 ≤ r := by unfold r; positivity
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:E) r).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self hr⟩ hc.continuousOn
  refine ⟨x,fun z => ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0:E) r
  · exact hx hz
  apply (hx (Metric.mem_closedBall_self hr)).trans
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hz
  have hl := mul_le_mul_of_nonneg_right ((div_lt_iff₀ (by positivity : 0 < m/2)).mp hz).le
    (norm_nonneg z)
  have h := G.le_opNorm z
  change ‖g z‖ ≤ ‖G‖ * ‖z‖ at h
  rw [Real.norm_eq_abs] at h
  simp only [map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at he
  linarith [(abs_le.mp h).1,hg z]

/-- General mean regression, in the norm used by the curvature theorem. -/
def square (f : Y → E) : Loss Y E := fun y u => ‖u-f y‖^2

def mean (f : Y → E) (p : Law Y) : E := ∑ y, mass p y • f y

omit [Fintype Y] [FiniteDimensional ℝ E] in
theorem square_jet (f : Y → E) (y : Y) : Window 1 1 (square f y) := by
  refine fun x => ⟨tilt 1 (x-f y),fun z => ?_⟩
  have he := tilt_eq 1 (x-f y) (z-f y)
  simp only [sub_sub_sub_cancel_right,one_mul] at he
  unfold square; rw [one_mul]; exact ⟨he.ge,he.le⟩

omit [FiniteDimensional ℝ E] in
theorem variance (f : Y → E) (p : Law Y) (u : E) :
    risk (square f) (mass p) u - risk (square f) (mass p) (mean f p) = ‖u-mean f p‖^2 := by
  let v := mean f p
  have he (y : Y) : mass p y * square f y u - mass p y * square f y v =
      mass p y * (‖u‖^2-‖v‖^2) - 2 * inner ℝ (mass p y • f y) (u-v) := by
    unfold square
    rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_left,inner_sub_right,
      real_inner_comm u (f y),real_inner_comm v (f y)]; ring
  have hp : ∑ y, mass p y = 1 := p.property.2
  change risk (square f) (mass p) u - risk (square f) (mass p) v = ‖u-v‖^2
  simp only [risk,← Finset.sum_sub_distrib]
  simp_rw [he,Finset.sum_sub_distrib,← Finset.sum_mul,hp,← Finset.mul_sum,← sum_inner]
  change 1 * _ - 2 * inner ℝ v (u-v) = _
  rw [inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm u v,norm_sub_sq_real]; ring

namespace Ordinal
variable {n : ℕ} {τ : ℝ} {K : Loss (Label n) E} {ψ : E → Label n}

theorem strong_lower (ht : 0 < τ) (hu : τ < 1) (hm : 0 < m)
    (h : ∀ y, StrongConvexOn univ m (K y)) (hc : Calibrated mass (target τ) K ψ) :
    n ≤ finrank ℝ E := by
  exact strict_lower ht hu (fun y => (h y).strictConvexOn hm) (strong_min hm (strong_risk h _)) hc

abbrev Report (n : ℕ) := EuclideanSpace ℝ (Fin n)

def feature (τ : ℝ) (y : Label n) : Report n := WithLp.toLp 2
  fun i : Fin n => pin τ y i.val - pin τ y n

def estimate (u : Report n) (a : Label n) : ℝ := Fin.lastCases 0 (fun i => u i) a

def decode (u : Report n) := pick (estimate u)

theorem score (p : Sample n) (a : Label n) :
    estimate (mean (feature τ) p) a = price τ p a.val - price τ p n := by
  induction a using Fin.lastCases with
  | last => simp [estimate]
  | cast i =>
    rw [estimate,Fin.lastCases_castSucc,Fin.val_castSucc]
    let π : StrongDual ℝ (Report n) := EuclideanSpace.proj i
    change π (∑ y, mass p y • feature τ y) = _
    rw [map_sum,price,price,risk,risk,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [map_smul]
    change mass p y * (pin τ y i.val - pin τ y n) = _
    rw [mul_sub]

theorem error (u v : Report n) (a : Label n) : |estimate u a - estimate v a| ≤ ‖u-v‖ := by
  induction a using Fin.lastCases with
  | last => simp [estimate]
  | cast i =>
    rw [estimate,estimate,Fin.lastCases_castSucc,Fin.lastCases_castSucc]
    simpa only [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (u-v) i

theorem root_upper (n : ℕ) (τ : ℝ) : Transfer mass (Root (gap (n := n) τ))
    (square (feature τ)) decode (1/4) := by
  let f := feature (n := n) τ
  refine ⟨by norm_num,fun p => ?_,fun p b hb u => ?_⟩
  · refine ⟨0,?_⟩
    rintro _ ⟨u,rfl⟩
    exact Finset.sum_nonneg fun y _ => mul_nonneg (p.property.1 _) (sq_nonneg _)
  have hp := hb (mean f p)
  have e := variance f p u
  have h1 := (abs_le.mp (error u (mean f p) (decode u))).1
  have h2 := (abs_le.mp (error u (mean f p) (opt τ p))).2
  unfold f at *
  rw [score] at h1 h2
  have he : gap τ p (decode u) ≤ 2*‖u - mean (feature τ) p‖ := by
    unfold gap; linarith [show estimate u (decode u) ≤ estimate u (opt τ p) from picked _ _]
  have hn : 0 ≤ gap τ p (decode u) := sub_nonneg.mpr (cheapest _ _)
  unfold Root; linarith [pow_le_pow_left₀ hn he 2]

theorem sharp (hu : τ < 1) (n : ℕ) :
    ∃ (L : Loss (Label n) (Report n)) (φ : Report n → Label n),
      (∀ y, StrongConvexOn univ 2 (L y) ∧ Smooth 2 (L y)) ∧
      Transfer mass (Root (gap τ)) L φ (1/4) ∧ Calibrated mass (target τ) L φ := by
  have h := root_upper n τ
  refine ⟨_,_,?_,h,h.calibration fun p a ha => pow_pos ((gap_iff hu p a).mpr ha) _⟩
  intro y
  simpa using (window_iff zero_le_one zero_le_one).mp (square_jet (feature (n := n) τ) y)

end Ordinal
end SmoothRates
