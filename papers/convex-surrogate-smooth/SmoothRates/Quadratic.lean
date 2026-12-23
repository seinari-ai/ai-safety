import SmoothRates.Geometry

/-! Square completion, strong-convex attainment, and the two convex envelopes. -/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates

section Attainment
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m M : ℝ} {f : E → ℝ}

/-- Minimize after any tilt, by comparing the boundary of a compact ball to 0. -/
theorem Window.minimum (h : Window m M f) (hm : 0 < m) (a : Dual ℝ E) :
    ∃ x, ∀ z, f x - a x ≤ f z - a z := by
  let F (u : E) := f u - a u
  obtain ⟨g,hg⟩ := h 0
  let k := LinearMap.toContinuousLinearMap (a-g)
  let r := ‖k‖ / m
  have hr : 0 ≤ r := by unfold r; positivity
  have hd : Continuous F := (continuousOn_univ.mp ((h.convex hm.le).continuousOn isOpen_univ)).sub
    a.continuous_of_finiteDimensional
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:E) r).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self hr⟩ hd.continuousOn
  refine ⟨x,fun z => ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0:E) r
  · exact hx hz
  apply (hx (Metric.mem_closedBall_self hr)).trans
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hz
  have hl := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hm).mp hz).le (norm_nonneg z)
  have he := k.le_opNorm z
  change ‖a z - g z‖ ≤ _ at he
  rw [Real.norm_eq_abs] at he
  have hb := (hg z).1
  rw [sub_zero] at hb
  change f 0 - a 0 ≤ _
  rw [map_zero]
  linarith [(abs_le.mp he).2]

/-- A minorizing plane lifts to a minorizing paraboloid with the same
global curvature lower bound. The center can be different for each plane. -/
theorem Window.lift_floor (h : Window m M f) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (a : Dual ℝ E) (b : ℝ) (ha : ∀ x, b + a x ≤ f x) :
    ∃ u, ∀ x, b + a x + m * ‖x-u‖^2 ≤ f x := by
  rcases hm.eq_or_lt with he|hp
  · exact ⟨0,fun x => by simpa [← he] using ha x⟩
  obtain ⟨u,hu⟩ := h.minimum hp a
  let k := LinearMap.toContinuousLinearMap a
  have hl : IsMinOn (f - ⇑k) univ u := fun x _ => hu x
  have hd := h.canonical hp.le hM u
  have he := sub_eq_zero.mp ((hl.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
    (hd.1.hasFDerivAt.sub k.hasFDerivAt))
  refine ⟨u,fun x => ?_⟩
  have hw := (hd.2 x).1
  rw [he,map_sub] at hw
  change m * _ ≤ f x - f u - (a x - a u) at hw
  linarith [ha u]

end Attainment

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m M : ℝ} {f : E → ℝ}

def tilt (m : ℝ) (x : E) : Dual ℝ E := (2*m) • innerₗ E x

theorem tilt_eq (m : ℝ) (x z : E) :
    m * ‖z‖^2 - m * ‖x‖^2 - tilt m x (z-x) = m * ‖z-x‖^2 := by
  simp only [tilt,LinearMap.smul_apply,smul_eq_mul,innerₗ_apply_apply,
    inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real]
  rw [real_inner_comm x z]; ring

theorem square_convex (hm : 0 ≤ m) : ConvexOn ℝ univ (fun u : E => m * ‖u‖^2) := by
  apply of_tangents
  exact fun x => ⟨tilt m x,fun z => (tilt_eq m x z).symm ▸ mul_nonneg hm (sq_nonneg _)⟩

theorem Window.shift (h : Window m M f) (a : ℝ) :
    Window (m+a) (M+a) (fun u => f u + a*‖u‖^2) := by
  intro x
  obtain ⟨g,hg⟩ := h x
  refine ⟨g + tilt a x, fun z => ?_⟩
  rw [LinearMap.add_apply]
  constructor <;> linarith [(hg z).1,(hg z).2,tilt_eq a x z]

theorem Window.center (h : Window m M f) :
    Window 0 (M-m) (fun u => f u - m*‖u‖^2) := by
  simpa only [add_neg_cancel,neg_mul,← sub_eq_add_neg] using h.shift (-m)

theorem Window.strong (h : Window m M f) : StrongConvexOn univ (2*m) f := by
  rw [strongConvexOn_iff_convex, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact h.center.convex le_rfl

variable [FiniteDimensional ℝ E]

/-- The sum of the two supporting functionals is uniquely determined. -/
theorem sandwich (hM : 0 ≤ M) (hc : ConvexOn ℝ univ f)
    (hu : ConvexOn ℝ univ (fun x => M * ‖x‖^2 - f x)) : Window 0 M f := by
  intro x
  obtain ⟨g,a,hg,he⟩ := outcome_support hc x
  obtain ⟨k,b,hk,hb⟩ := outcome_support hu x
  have hl : IsMinOn ((fun z : E => M * ‖z‖^2) - ⇑(LinearMap.toContinuousLinearMap (g+k))) univ x := by
    intro z _
    change M * ‖x‖^2 - (g x + k x) ≤ M * ‖z‖^2 - (g z + k z)
    linarith [hg z,hk z]
  have hd := jet_deriv (f := fun z : E => M * ‖z‖^2) (g := tilt M x) hM hM
    (fun z => ⟨(tilt_eq M x z).ge,(tilt_eq M x z).le⟩)
  have hk' : tilt M x = g+k := LinearMap.toContinuousLinearMap.injective (sub_eq_zero.mp
    ((hl.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
      (hd.sub (LinearMap.toContinuousLinearMap (g+k)).hasFDerivAt)))
  refine ⟨g,fun z => ?_⟩
  have ht := tilt_eq M x z
  rw [hk',LinearMap.add_apply,map_sub,map_sub] at ht
  rw [map_sub]
  constructor <;> linarith [hg z,hk z]

/-- Every quadratic jet can be written as a translated square plus a scalar. -/
theorem complete_square (hM : 0 < M) (x : E) (g : Dual ℝ E) (v : ℝ) :
    ∃ c : E, ∃ b : ℝ, ∀ u, v + g (u-x) + M * ‖u-x‖^2 = b + M * ‖u-c‖^2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let a := (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap g)
  have he (z : E) : inner ℝ a z = g z := InnerProductSpace.toDual_symm_apply
  let d := (2*M)⁻¹ • a
  refine ⟨x-d,v-M*‖d‖^2,fun u => ?_⟩
  rw [show u - (x-d) = u-x+d by abel, norm_add_sq_real,real_inner_comm d (u-x)]
  have hy : inner ℝ d (u-x) = (2*M)⁻¹ * g (u-x) := by unfold d; rw [real_inner_smul_left,he]
  rw [hy]
  field_simp; ring

end Hilbert
end SmoothRates
