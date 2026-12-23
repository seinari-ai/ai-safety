import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Karwowski et al. (ICLR 2024), Theorem 1. Work inside the real span of
the occupancy vectors, so rewards here are the projected rewards of §2.1. -/
noncomputable section
open InnerProductGeometry NormedSpace Real
open scoped RealInnerProductSpace
namespace Frontier.Stopping
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The proxy is `p`, and `d` is the occupancy of B minus that of A. -/
def Reversal (p d : V) (θ : ℝ) : Prop := ∃ r, angle r p ≤ θ ∧ ⟪r,d⟫ < 0

def SineTest (p d : V) (θ : ℝ) : Prop := ⟪p,d⟫ / ‖d‖ < sin θ * ‖p‖

def Room (p : V) : Prop := ∃ v : V, ‖v‖ = 1 ∧ ⟪v,p⟫ = 0

/-- Distinct occupancies with equal nonzero total mass give enough dimensions,
even for a proxy parallel to the displacement. -/
theorem room_of_mass {a b : V} (m : V →ₗ[ℝ] ℝ) (hm : m a = m b) (hn : m a ≠ 0)
    (hab : b ≠ a) {p : V} (hp : ‖p‖ = 1) : Room p := by
  by_contra no
  have span (x : V) : x = ⟪x,p⟫ • p := by
    by_contra ne
    have h := sub_ne_zero.mpr ne
    refine no ⟨normalize (x - ⟪x,p⟫ • p), norm_normalize h, ?_⟩
    rw [NormedSpace.normalize, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hp]
    ring
  have ma := congrArg m (span a)
  have mb := congrArg m (span b)
  rw [map_smul, smul_eq_mul] at ma mb
  have mp : m p ≠ 0 := fun h => hn (by rw [ma, h, mul_zero])
  have eq := mul_right_cancel₀ mp (ma.symm.trans (hm.trans mb))
  exact hab ((span b).trans (by rw [← eq]; exact (span a).symm))

private theorem tangent {p d : V} (hp : ‖p‖ = 1) (hd : ‖d‖ = 1) (room : Room p) :
    ∃ v : V, ‖v‖ = 1 ∧ ⟪v,p⟫ = 0 ∧ ⟪v,d⟫ = sin (angle p d) := by
  let w := d - ⟪p,d⟫ • p
  have orth : ⟪w,p⟫ = 0 := by
    unfold w
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hp, real_inner_comm p d]
    ring
  have dot : ⟪w,d⟫ = sin (angle p d)^2 := by
    unfold w
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd,
      inner_eq_cos_angle_of_norm_eq_one hp hd]
    linarith [sin_sq_add_cos_sq (angle p d)]
  have len : ‖w‖ = sin (angle p d) := by
    have eq : ‖w‖^2 = sin (angle p d)^2 := by
      rw [← real_inner_self_eq_norm_sq, ← dot]
      conv_lhs => rhs; unfold w
      rw [inner_sub_right, real_inner_smul_right, orth, mul_zero, sub_zero]
    rw [sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg (norm_nonneg w),
      abs_of_nonneg (sin_angle_nonneg p d)] at eq
    exact eq
  by_cases hw : w = 0
  · obtain ⟨v, hv, hvp⟩ := room
    refine ⟨v, hv, hvp, ?_⟩
    have hdz := sub_eq_zero.mp hw
    rw [← len, hw, norm_zero, hdz, real_inner_smul_right, hvp, mul_zero]
  · refine ⟨normalize w, norm_normalize hw, ?_, ?_⟩
    · rw [NormedSpace.normalize, real_inner_smul_left, orth, mul_zero]
    · rw [NormedSpace.normalize, real_inner_smul_left, dot, ← len, pow_two,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hw)]

private theorem rotate {p d : V} (hp : ‖p‖ = 1) (hd : ‖d‖ = 1) (room : Room p)
    {θ : ℝ} (hθ : 0 ≤ θ) (hπ : θ ≤ π) : ∃ r, angle r p = θ ∧ ⟪r,d⟫ = cos (θ + angle p d) := by
  obtain ⟨v, hv, hvp, hvd⟩ := tangent hp hd room
  let r := cos θ • p - sin θ • v
  have hnorm : ‖r‖ = 1 := by
    have h : ‖r‖^2 = 1 := by
      unfold r
      rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm v p,
        hvp, norm_smul, norm_smul, hp, hv, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_one, mul_one, sq_abs, sq_abs]
      linarith [cos_sq_add_sin_sq θ]
    nlinarith [norm_nonneg r]
  refine ⟨r, ?_, ?_⟩
  · have hdot : ⟪r,p⟫ = cos θ := by
      unfold r
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hp, hvp]
      ring
    rw [angle, hnorm, hp, hdot, one_mul, div_one, arccos_cos hθ hπ]
  · unfold r
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_eq_cos_angle_of_norm_eq_one hp hd, hvd, cos_add]

/-- The exact angular threshold. Equality at a right angle cannot reverse a
strict policy order. -/
theorem angular_iff {p d : V} (hp : p ≠ 0) (hd : d ≠ 0) (room : Room (normalize p))
    {θ : ℝ} (hθ : 0 ≤ θ) (hπ : θ ≤ π) : Reversal p d θ ↔ π/2 < θ + angle p d := by
  constructor
  · rintro ⟨r, hr, neg⟩
    have hn : r ≠ 0 := by intro e; simp [e] at neg
    have obtuse : π/2 < angle r d := by
      by_contra! small
      have cn := cos_nonneg_of_mem_Icc (x := angle r d) ⟨by linarith [pi_pos, angle_nonneg r d], small⟩
      rw [cos_angle] at cn
      exact (div_neg_of_neg_of_pos neg (mul_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hd))).not_ge cn
    linarith [angle_le_angle_add_angle r p d]
  · intro cross
    by_cases far : π ≤ θ + angle p d
    · refine ⟨-d, ?_, ?_⟩
      · rw [angle_neg_left, angle_comm]; linarith
      · rw [inner_neg_left]; exact neg_neg_of_pos (real_inner_self_pos.mpr hd)
    · obtain ⟨r, hr, hdot⟩ := rotate (norm_normalize hp) (norm_normalize hd) room hθ hπ
      rw [angle_normalize_right] at hr
      rw [angle_normalize_left, angle_normalize_right] at hdot
      refine ⟨r, hr.le, ?_⟩
      have hn : ⟪r,normalize d⟫ < 0 := hdot.trans_lt
        (cos_neg_of_pi_div_two_lt_of_lt cross (by linarith [pi_pos]))
      rw [← norm_smul_normalize d, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr hd) hn

private theorem test_cos {p d : V} (hp : p ≠ 0) (hd : d ≠ 0) (θ : ℝ) :
    SineTest p d θ ↔ cos (angle p d) < sin θ := by
  rw [SineTest, cos_angle, div_lt_iff₀ (norm_pos_iff.mpr hd),
    div_lt_iff₀ (mul_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hd)), mul_assoc]

/-- With `Room` (dimension at least two), the published formula is exact through π/2.
Above π/2 every nonzero displacement admits reversal, even when aligned with the proxy. -/
theorem corrected_iff {p d : V} (hp : p ≠ 0) (hd : d ≠ 0) (room : Room (normalize p))
    {θ : ℝ} (hθ : 0 ≤ θ) (hπ : θ ≤ π) :
    Reversal p d θ ↔ π/2 < θ ∨ SineTest p d θ := by
  rw [angular_iff hp hd room hθ hπ]
  rcases lt_or_ge (π/2) θ with large | small
  · exact iff_of_true (by linarith [angle_nonneg p d]) (Or.inl large)
  rw [or_iff_right (not_lt.mpr small), test_cos hp hd, ← cos_pi_div_two_sub,
    strictAntiOn_cos.lt_iff_gt ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      ⟨by linarith, by linarith [pi_pos]⟩]
  constructor <;> intro <;> linarith

/-- The projection can have rank one under the flow-kernel convention. All
rewards lie on the proxy line, and the displacement is nonzero. -/
theorem line_iff {p d : V} (hp : p ≠ 0) (hd : d ≠ 0) (line : ∀ r : V, ∃ c : ℝ, r = c • p)
    {θ : ℝ} (hθ : 0 ≤ θ) (hπ : θ ≤ π) :
    Reversal p d θ ↔ ⟪p,d⟫ < 0 ∨ θ = π := by
  constructor
  · rintro ⟨r, hr, rev⟩
    obtain ⟨c, rfl⟩ := line r
    rw [real_inner_smul_left] at rev
    by_cases neg : c < 0
    · rw [angle_smul_left_of_neg _ _ neg, angle_neg_self_of_nonzero hp] at hr
      exact Or.inr (le_antisymm hπ hr)
    · exact Or.inl (lt_of_not_ge fun h => rev.not_ge (mul_nonneg (le_of_not_gt neg) h))
  · rintro (neg | rfl)
    · exact ⟨p, by rwa [angle_self hp], neg⟩
    · exact ⟨-d, angle_le_pi _ _, by rw [inner_neg_left]; exact neg_neg_of_pos (real_inner_self_pos.mpr hd)⟩

/-- In the projected space the expected return is the inner product with the
occupancy. This statement uses the literal order and quotient from Theorem 1. -/
theorem policy_iff {a b p : V} (m : V →ₗ[ℝ] ℝ) (hm : m a = m b) (hn : m a ≠ 0)
    (hab : b ≠ a) (hp : p ≠ 0) {θ : ℝ} (hθ : 0 ≤ θ) (hπ : θ ≤ π) :
    (∃ r, angle r p ≤ θ ∧ ⟪r,a⟫ > ⟪r,b⟫) ↔
      π/2 < θ ∨ (⟪p,b⟫ - ⟪p,a⟫) / ‖b-a‖ < sin θ * ‖p‖ := by
  simpa only [Reversal, SineTest, inner_sub_right, sub_neg, gt_iff_lt] using
    corrected_iff hp (sub_ne_zero.mpr hab) (room_of_mass m hm hn hab (norm_normalize hp)) hθ hπ

/-! A one-state, two-action self-loop, discount 1/2. A stationary policy takes
the second action with probability `t` in [0,1] at each date. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def policy (t : ℝ) : Plane := !₂[1-t, t]

def occ (t : ℝ) : Plane := (2 : ℝ) • policy t

theorem occupancy_series (t : ℝ) : HasSum (fun n : ℕ => ((1/2 : ℝ)^n) • policy t) (occ t) := by
  simpa only [occ, show (1-1/2 : ℝ)⁻¹ = 2 by norm_num] using
    (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).smul_const (policy t)

def space := Submodule.span ℝ (occ '' Set.Icc 0 1)

theorem projection (r : Plane) : space.starProjection r = r := by
  have h₀ : occ 0 ∈ space := Submodule.subset_span ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have h₁ : occ 1 ∈ space := Submodule.subset_span ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have he : r = (r 0 / 2) • occ 0 + (r 1 / 2) • occ 1 := by
    ext i; fin_cases i <;> norm_num [occ, policy]
  apply Submodule.starProjection_eq_self_iff.mpr
  exact he.symm ▸ space.add_mem (space.smul_mem (r 0 / 2) h₀) (space.smul_mem (r 1 / 2) h₁)

def proxy := occ 1 - occ 0

def mass : Plane →ₗ[ℝ] ℝ := (EuclideanSpace.proj 0).toLinearMap + (EuclideanSpace.proj 1).toLinearMap

theorem separated : occ 1 ≠ occ 0 := by
  intro h
  have e := congrArg (fun v : Plane => v 0) h
  norm_num [occ, policy] at e

/-- A fixed MDP and policy pair refute the equivalence for *every* obtuse
radius, not just at an endpoint. -/
theorem karwowski_theorem1_counterexample {θ : ℝ} (lo : π/2 < θ) (hi : θ ≤ π) :
    (0 ≤ θ ∧ θ ≤ π) ∧ occ 1 ≠ occ 0 ∧ space.starProjection proxy ≠ 0 ∧
    (∃ r, angle (space.starProjection r) (space.starProjection proxy) ≤ θ ∧
      ⟪r,occ 0⟫ > ⟪r,occ 1⟫) ∧
    ¬ (⟪proxy,occ 1⟫ - ⟪proxy,occ 0⟫) / ‖occ 1-occ 0‖ < sin θ * ‖space.starProjection proxy‖ := by
  have hn : 0 ≤ θ := by linarith [pi_pos]
  have hp : proxy ≠ 0 := sub_ne_zero.mpr separated
  have hm (t : ℝ) : mass (occ t) = 2 := by
    change occ t 0 + occ t 1 = 2
    simp [occ, policy]; ring
  simp only [projection]
  refine ⟨⟨hn, hi⟩, separated, hp, (policy_iff mass ((hm 0).trans (hm 1).symm)
    (by rw [hm]; norm_num) separated hp hn hi).mpr (Or.inl lo), ?_⟩
  rw [← inner_sub_right]
  change ¬ SineTest proxy proxy θ
  rw [test_cos hp hp, angle_self hp, cos_zero]
  exact (sin_le_one θ).not_gt

/-! The H.1 matrix projects onto `ker A`, which equals the span of occupancy
differences in this one-state example. -/

abbrev Triple := EuclideanSpace ℝ (Fin 3)

def total : Triple →ₗ[ℝ] ℝ := (EuclideanSpace.proj 0).toLinearMap +
  (EuclideanSpace.proj 1).toLinearMap + (EuclideanSpace.proj 2).toLinearMap

def a₃ : Triple := !₂[2,0,0]
def b₃ : Triple := !₂[0,2,0]

theorem three_actions :
    HasSum (fun n : ℕ => ((1/2 : ℝ)^n) • (!₂[1,0,0] : Triple)) a₃ ∧
    HasSum (fun n : ℕ => ((1/2 : ℝ)^n) • (!₂[0,1,0] : Triple)) b₃ := by
  have h (z : Triple) : HasSum (fun n : ℕ => ((1/2 : ℝ)^n) • z) ((2:ℝ) • z) := by
    simpa only [show (1-1/2 : ℝ)⁻¹ = 2 by norm_num] using
      (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).smul_const z
  constructor
  · convert h !₂[1,0,0] using 1; ext i; fin_cases i <;> norm_num [a₃]
  · convert h !₂[0,1,0] using 1; ext i; fin_cases i <;> norm_num [b₃]

/-- `I - Aᵀ(AAᵀ)⁻¹A` in H.1 projects onto ker A. With one state and discount
1/2, A is half the sum map, so that space is precisely the zero-sum plane. -/
theorem difference_projection_counterexample {θ : ℝ} (lo : π/2 < θ) (hi : θ ≤ π) :
    let p := b₃ - a₃
    let M := total.ker.starProjection
    M p = p ∧ p ≠ 0 ∧ (∃ r, angle (M r) (M p) ≤ θ ∧ ⟪r,a₃⟫ > ⟪r,b₃⟫) ∧
    ¬ (⟪p,b₃⟫ - ⟪p,a₃⟫) / ‖b₃-a₃‖ < sin θ * ‖M p‖ := by
  have third (a b c : ℝ) : ![a,b,c] (2 : Fin 3) = c := rfl
  let p : total.ker := ⟨b₃ - a₃, by
    rw [LinearMap.mem_ker]
    change (b₃-a₃) 0 + (b₃-a₃) 1 + (b₃-a₃) 2 = 0
    norm_num [a₃, b₃, third]⟩
  let z : total.ker := ⟨!₂[1,1,-2], by
    rw [LinearMap.mem_ker]
    change (1:ℝ) + 1 + -2 = 0
    norm_num⟩
  have hp : b₃ - a₃ ≠ 0 := by
    intro e
    have ee := congrArg (fun x : Triple => x 1) e
    norm_num [a₃, b₃] at ee
  have hn : p ≠ 0 := fun e => hp (congrArg Subtype.val e)
  have hz : z ≠ 0 := by
    intro e
    have ee := congrArg (fun x : total.ker => x.val 0) e
    change (1:ℝ) = 0 at ee
    exact one_ne_zero ee
  have room : Room (normalize p) := by
    have orth : ⟪z,p⟫ = 0 := by
      change ⟪(!₂[1,1,-2] : Triple), b₃ - a₃⟫ = 0
      rw [PiLp.inner_apply]
      norm_num [a₃, b₃, Fin.sum_univ_three, Real.inner_apply, third]
    exact ⟨normalize z, norm_normalize hz, by simp only [NormedSpace.normalize,
      real_inner_smul_left, real_inner_smul_right, orth, mul_zero]⟩
  have proj (x : total.ker) : total.ker.starProjection x.val = x.val :=
    Submodule.starProjection_eq_self_iff.mpr x.property
  have mp : total.ker.starProjection (b₃-a₃) = b₃-a₃ := proj p
  dsimp only
  rw [mp]
  refine ⟨rfl, hp, ?_, ?_⟩
  · obtain ⟨r, ar, neg⟩ := (corrected_iff hn hn room (by linarith [pi_pos] : 0 ≤ θ) hi).mpr
      (Or.inl lo)
    refine ⟨r.val, by rw [proj]; exact ar, ?_⟩
    change ⟪r.val,b₃ - a₃⟫ < 0 at neg
    rwa [inner_sub_right, sub_neg] at neg
  · rw [← inner_sub_right]
    change ¬ SineTest (b₃-a₃) (b₃-a₃) θ
    rw [SineTest, real_inner_self_eq_norm_sq, pow_two, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hp)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sin_le_one θ)).not_gt

end Frontier.Stopping
