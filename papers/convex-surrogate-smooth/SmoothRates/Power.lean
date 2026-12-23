import SmoothRates.Strict

/-!
# The square-root obstruction without smoothness

A strongly convex conditional risk supplies quadratic growth. At the same
report a competing law supplies an affine support. Both can be nonsmooth.
-/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates
variable {E Y A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype Y] {L : Loss Y E} {ψ : E → A} {T : Loss Y A} {Δ : Law Y → A → ℝ}
  {m : ℝ}

/-- A single midpoint inequality suffices for this growth coefficient. -/
theorem growth {f : E → ℝ} (hc : StrongConvexOn univ m f) {x : E} (hb : ∀ v, f x ≤ f v)
    (u : E) : m/4 * ‖u-x‖^2 ≤ f u - f x := by
  have h := hc.2 (mem_univ u) (mem_univ x) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have hh := (hb _).trans h
  rw [smul_eq_mul,smul_eq_mul] at hh; linarith

variable [FiniteDimensional ℝ E]

theorem quadratic_path (hm : 0 < m) (hc : ∀ y, StrongConvexOn univ m (L y))
    {p : Law Y} {x : E} (hb : Best L (mass p) x) (q : Law Y) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → ∀ r : Law Y,
      mass r = (1-t) • mass p + t • mass q →
        risk L (mass r) x - bayes L (mass r) ≤ B * t ^ 2 := by
  obtain ⟨g,b,hg,he⟩ := outcome_support (convex_risk
    (fun y => ((hc y).strictConvexOn hm).convexOn) q) x
  let G := LinearMap.toContinuousLinearMap g
  let B := (2*‖G‖^2+1)/m
  refine ⟨B,by unfold B; positivity,fun t ht ht' r hr => ?_⟩
  rw [sub_le_comm]
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨u,rfl⟩
  have he' := G.le_opNorm (x-u)
  change ‖g (x-u)‖ ≤ _ at he'
  rw [map_sub,Real.norm_eq_abs,norm_sub_rev] at he'
  have hq : risk L (mass q) x - risk L (mass q) u ≤ ‖G‖ * ‖u-x‖ := by
    linarith [(abs_le.mp he').2,hg u]
  have hp : m / 4 * ‖u-x‖^2 ≤ risk L (mass p) u - risk L (mass p) x :=
    growth (strong_risk hc p) hb u
  have hu : t*(‖G‖*‖u-x‖) ≤ B*t^2 + m/8*‖u-x‖^2 := by
    unfold B; field_simp
    linarith [sq_nonneg (m*‖u-x‖ - 4*t*‖G‖),sq_nonneg t]
  rw [hr,risk_add,risk_smul,risk_smul,risk_add,risk_smul,risk_smul]
  linarith [mul_le_mul_of_nonneg_left hq ht,mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 1-t),
    mul_nonneg (by linarith : 0 ≤ 1/2 - t) (show 0 ≤ m*‖u-x‖^2 by positivity)]

variable [Nonempty Y] [Finite A]

/-- A fixed report witnesses the lower bound on the entire interval, at
arbitrarily small budgets. The budget is an upper bound on actual excess. -/
theorem root_floor (hs : Switches T) (hd : Beats T Δ) (hm : 0 < m)
    (hc : ∀ y, StrongConvexOn univ m (L y)) (ψ : E → A) :
    ∃ x : E, ∃ k ε₀ : ℝ, 0 < k ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ r : Law Y, excess L (mass r) x ≤ ε ∧ k * Real.sqrt ε ≤ Δ r (ψ x) := by
  obtain ⟨p,hp,h⟩ := boundary hs
  obtain ⟨x,hx⟩ := strong_min hm (strong_risk hc p)
  obtain ⟨b,hb,hn⟩ := h (ψ x)
  obtain ⟨q,hq⟩ : ∃ q : Law Y, risk T (mass q) b < risk T (mass q) (ψ x) := by
    by_contra! hn'; exact hn (same_row hp hb hn')
  let d := risk T (mass q) (ψ x) - risk T (mass q) b
  have hd' : 0 < d := sub_pos.mpr hq
  obtain ⟨B,hB,h⟩ := quadratic_path hm hc (p := p) (x := x) hx q
  refine ⟨x,d/Real.sqrt B,B/4,by positivity,by positivity,fun ε hε hε' => ?_⟩
  let t := Real.sqrt ε / Real.sqrt B
  have ht : 0 < t := by unfold t; positivity
  have ht' : B*t^2 = ε := by
    unfold t; rw [div_pow,Real.sq_sqrt hε.le,Real.sq_sqrt hB.le]; field_simp
  have ht'' : t ≤ 1/2 := by
    apply (sq_le_sq₀ ht.le (by norm_num : (0:ℝ) ≤ 1/2)).mp
    apply le_of_mul_le_mul_left _ hB; linarith
  let r : Law Y := ⟨_,(convex_stdSimplex ℝ Y) p.property q.property
    (by linarith : 0 ≤ 1-t) ht.le (sub_add_cancel 1 t)⟩
  have hr : mass r = (1-t) • mass p + t • mass q := rfl
  refine ⟨r,(h t ht.le ht'' r hr).trans_eq ht',le_trans ?_ (hd r (ψ x) b)⟩
  rw [hr,risk_add,risk_add,risk_smul,risk_smul,risk_smul,risk_smul]
  have he : d / Real.sqrt B * Real.sqrt ε = t*d := by unfold t; ring
  rw [he]; unfold d
  linarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1-t)]

end SmoothRates
