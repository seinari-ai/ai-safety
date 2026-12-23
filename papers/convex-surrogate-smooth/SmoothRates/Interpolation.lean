import SmoothRates.Envelope

/-!
# Exact dimension with bounded curvature

One translated square per (site, outcome) and one center per (panel, outcome)
suffice. Compatibility is pairwise domination between two quadratics.
-/

noncomputable section
open Set Module ConvexReports
namespace SmoothRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m M : ℝ} {f : E → ℝ}

/-- Midpoint bootstrapping recovers the exact half-Lipschitz Taylor constant. -/
theorem Smooth.sharp (h : Smooth (2*M) f) (hc : ConvexOn ℝ univ f) (hM : 0 ≤ M) :
    ∀ x z, f z - f x - fderiv ℝ f x (z-x) ≤ M * ‖z-x‖^2 := by
  let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x z, f z - f x - fderiv ℝ f x (z-x) ≤ a * ‖z-x‖^2}
  have hn : S.Nonempty := ⟨2*M,by positivity,fun x z =>
    (((h.window hc).canonical le_rfl (by positivity) x).2 z).2⟩
  let k := sInf S
  have hp : 0 ≤ k := le_csInf hn fun _ h => h.1
  have hg (x z : E) : f z - f x - fderiv ℝ f x (z-x) ≤ k * ‖z-x‖^2 := by
    by_cases he : z = x
    · simp [he]
    have hs : 0 < ‖z-x‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) _
    rw [← div_le_iff₀ hs]
    exact le_csInf hn fun _ ha => (div_le_iff₀ hs).mpr (ha.2 x z)
  have hb : (k+M)/2 ∈ S := by
    refine ⟨by positivity,fun x z => ?_⟩
    let y := midpoint ℝ z x
    have hx : ‖y-x‖ = ‖z-x‖/2 := by
      rw [← dist_eq_norm,← dist_eq_norm,dist_midpoint_right]; norm_num; ring
    have hz : ‖z-y‖ = ‖z-x‖/2 := by
      rw [← dist_eq_norm,← dist_eq_norm,dist_comm,dist_midpoint_left]; norm_num; ring
    have ht := ContinuousLinearMap.le_of_opNorm_le _ (h.2 y x) (z-y)
    rw [Real.norm_eq_abs,sub_apply,hx,hz] at ht
    have h₁ := hg x y
    have h₂ := hg y z
    rw [hx] at h₁
    rw [hz] at h₂
    have he : fderiv ℝ f x (z-x) = fderiv ℝ f x (z-y) + fderiv ℝ f x (y-x) := by
      rw [← map_add,sub_add_sub_cancel]
    rw [he]; linarith [(abs_le.mp ht).2]
  have hk : k ≤ (k+M)/2 := csInf_le ⟨0,fun _ h => h.1⟩ hb
  exact fun x z => (hg x z).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- Both constants have their ordinary analytic meaning. -/
theorem window_iff (hm : 0 ≤ m) (hM : 0 ≤ M) :
    Window m M f ↔ StrongConvexOn univ (2*m) f ∧ Smooth (2*M) f := by
  refine ⟨fun h => ⟨h.strong,h.smooth hm hM⟩,?_⟩
  rintro ⟨hs,hd⟩
  rw [strongConvexOn_iff_convex, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hs
  have hc : ConvexOn ℝ univ f := by
    simpa only [← Pi.sub_def,sub_add_cancel] using hs.add (square_convex hm)
  refine fun x => ⟨(fderiv ℝ f x).toLinearMap,fun z => ⟨?_,hd.sharp hc hM x z⟩⟩
  have hq := jet_deriv (f := fun z : E => m * ‖z‖^2) (g := tilt m x) hm hm
    (fun z => ⟨(tilt_eq m x z).ge,(tilt_eq m x z).le⟩)
  have hg := (hd.1 x).hasFDerivAt.sub hq
  have he := support_deriv (f := f - fun u => m * ‖u‖^2) hs hg.differentiableAt z
  rw [hg.fderiv,sub_apply] at he
  change 0 ≤ f z - m*‖z‖^2 - (f x - m*‖x‖^2) - (fderiv ℝ f x (z-x) - tilt m x (z-x)) at he
  change _ ≤ f z - f x - fderiv ℝ f x (z-x)
  linarith [tilt_eq m x z]

namespace Interpolation
variable {I J Y A : Type*} {D : J → Panel Y E} {T : Marks Y I E}

/-- The strong floor after deducting the common squared norm. -/
def obstacle (D : J → Panel Y E) (m : ℝ) (y : Y) (w : J → E) (j : J) (u : E) :=
  (D j).eval y u + m * ‖u-w j‖^2 - m * ‖u‖^2

omit [FiniteDimensional ℝ E] in
theorem affine (D : J → Panel Y E) (m : ℝ) (y : Y) (w : J → E) (j : J) :
    ConvexOn ℝ univ (obstacle D m y w j) := by
  apply of_tangents
  intro x
  refine ⟨(D j).slope y - tilt m (w j),fun z => ?_⟩
  simp only [obstacle,Panel.eval,LinearMap.sub_apply,tilt,LinearMap.smul_apply,
    smul_eq_mul,innerₗ_apply_apply,map_sub,norm_sub_sq_real]
  rw [real_inner_comm (w j) z,real_inner_comm (w j) x]; linarith

/-- Geometric compatibility. In each outcome choose one strong floor center
per panel, then one cap per mark simultaneously above all the floors. -/
def Fits (m M : ℝ) (D : J → Panel Y E) (T : Marks Y I E) :=
  ∀ y, ∃ w : J → E, ∀ i, ∃ q : Caps.Cap (obstacle D m y w) (M-m),
    Caps.value q (T.site i) ≤ T.height i y - m*‖T.site i‖^2

variable [Nonempty J] [Nonempty I]

theorem iff_loss (hm : 0 ≤ m) (hM : m < M) :
    Fits m M D T ↔ ∃ L : Loss Y E, (∀ y, Window m M (L y)) ∧
      (∀ j, (D j).Under L) ∧ (∀ i y, L y (T.site i) ≤ T.height i y) := by
  constructor
  · intro h
    choose w hw using h
    have hf (y : Y) := (Caps.interpolate (site := T.site)
      (height := fun i => T.height i y - m*‖T.site i‖^2)
      (affine D m y (w y)) (sub_pos.mpr hM)).mpr (hw y)
    choose F hf' hl hu using hf
    refine ⟨fun y u => F y u + m*‖u‖^2,fun y => ?_,fun j y x => ?_,fun i y => ?_⟩
    · simpa only [zero_add,sub_add_cancel] using (hf' y).shift m
    · have hh := hl y j x
      unfold obstacle at hh
      linarith [mul_nonneg hm (sq_nonneg (‖x - w y j‖))]
    · linarith [hu y i]
  · rintro ⟨L,hL,hl,hu⟩ y
    choose w hw using fun j => (hL y).lift_floor hm (hm.trans hM.le)
      ((D j).slope y) ((D j).offset y) (hl j y)
    refine ⟨w,(Caps.interpolate (site := T.site)
      (height := fun i => T.height i y - m*‖T.site i‖^2) (affine D m y w) (sub_pos.mpr hM)).mp ?_⟩
    exact ⟨_,(hL y).center,fun j x => sub_le_sub_right (hw j x) _,
      fun i => sub_le_sub_right (hu i y) _⟩

variable [Fintype Y] {P : I → Vector Y} {Γ : I → Set A}

/-- Calibration at prescribed smoothness and strong convexity, via exactly the
same small cuts as unconstrained calibration. -/
theorem calibration_iff (hp : ∀ i y, 0 ≤ P i y) (hf : FiniteWitness Γ)
    (hm : 0 ≤ m) (hM : m < M) :
    (∃ (L : Loss Y E) (ψ : E → A),
      (∀ y, StrongConvexOn univ (2*m) (L y) ∧ Smooth (2*M) (L y)) ∧ Calibrated P Γ L ψ) ↔
    ∃ D : Design P Γ E, Fits m M D.panels D.marks := by
  constructor
  · rintro ⟨L,ψ,hL,hc⟩
    have hw (y : Y) := (window_iff hm (hm.trans hM.le)).mpr (hL y)
    obtain ⟨d,hd,ha⟩ := extract_design_at_sites hp (fun y => (hw y).convex hm) hc
    exact ⟨d,(iff_loss hm hM).mpr ⟨L,hw,hd,fun i y => (ha i y).le⟩⟩
  · rintro ⟨d,h⟩
    obtain ⟨L,hL,hl,hu⟩ := (iff_loss hm hM).mp h
    choose ψ hψ using d.decode hf hp hl
    refine ⟨L,ψ,fun y => (window_iff hm (hm.trans hM.le)).mp (hL y),fun i =>
      ⟨?_,d.marks.site i,d.b i - d.marks.cost P i,sub_pos.mpr (d.gap i),fun u hi => ?_⟩⟩
    · refine ⟨(d.floors.atLaw i).value (P i),?_⟩
      rintro _ ⟨x,rfl⟩
      exact (d.floors.atLaw i).lower (hl (.inl i)) (hp i) (d.floors.balance i) x
    · have ha : risk L (P i) (d.marks.site i) ≤ d.marks.cost P i :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hu i y) (hp i y)
      have hb := le_of_not_gt fun he => hi (hψ u i he)
      linarith


/-- `a` records the original slope in Euclidean coordinates. -/
def coordinates (D : J → Panel Y E) (y : Y) (j : J) : E :=
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap ((D j).slope y))

def offset (D : J → Panel Y E) (m M : ℝ) (y : Y) (w : J → E) (j : J) : E :=
  (2*(M-m))⁻¹ • (coordinates D y j - (2*m) • w j)

omit [Nonempty J] [Fintype Y] in
theorem cost_test (hM : m < M) (y : Y) (w : J → E) (j : J) (a : E) (b : ℝ) :
    (∀ u, obstacle D m y w j u ≤ b + (M-m)*‖u-a‖^2) ↔
    obstacle D m y w j a + (M-m)*‖offset D m M y w j‖^2 ≤ b := by
  let v := offset D m M y w j
  have hd : 0 < M-m := sub_pos.mpr hM
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have he (u : E) : inner ℝ (coordinates D y j) u = (D j).slope y u :=
    InnerProductSpace.toDual_symm_apply
  have hv (u : E) : 2*(M-m)*inner ℝ v u = (D j).slope y u - 2*m*inner ℝ (w j) u := by
    unfold v offset
    rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,he,
      mul_inv_cancel_left₀ (by positivity)]
  have eq (u : E) : obstacle D m y w j u - (M-m)*‖u-a‖^2 =
      obstacle D m y w j a + (M-m)*‖v‖^2 - (M-m)*‖u-a-v‖^2 := by
    rw [norm_sub_sq_real (u-a) v,real_inner_comm v (u-a),inner_sub_right]
    unfold obstacle Panel.eval
    rw [norm_sub_sq_real u (w j),norm_sub_sq_real a (w j),
      real_inner_comm (w j) u,real_inner_comm (w j) a]
    linarith [hv u,hv a]
  constructor
  · intro h
    have ht := eq (a+v)
    rw [add_sub_cancel_left,sub_self,norm_zero] at ht
    change _ + (M-m)*‖v‖^2 ≤ b
    have hh := h (a+v)
    rw [add_sub_cancel_left] at hh
    linarith
  · intro h u
    rw [← sub_le_iff_le_add,eq]
    exact (sub_le_self _ (mul_nonneg hd.le (sq_nonneg _))).trans h

omit [Nonempty J] [Nonempty I] [Fintype Y] in
/-- Eliminate every universally quantified report. The variables added to
an existing design are one vector per lower panel and one per mark, per
outcome. Every test is a quadratic inequality in these added variables. -/
theorem pairwise (hM : m < M) : Fits m M D T ↔
    ∀ y, ∃ (w : J → E) (a : I → E), ∀ i j,
      obstacle D m y w j (a i) + (M-m)*‖offset D m M y w j‖^2 +
        (M-m)*‖T.site i - a i‖^2 ≤ T.height i y - m*‖T.site i‖^2 := by
  constructor
  · intro h y
    obtain ⟨w,hw⟩ := h y
    choose q hq using hw
    refine ⟨w,fun i => (q i).center,fun i j => ?_⟩
    exact (add_le_add_left ((cost_test hM y w j _ _).mp ((q i).above j)) _).trans (hq i)
  · intro h y
    obtain ⟨w,a,hw⟩ := h y
    refine ⟨w,fun i => ⟨⟨a i,T.height i y - m*‖T.site i‖^2 - (M-m)*‖T.site i-a i‖^2,
      fun j => (cost_test hM y w j _ _).mpr (le_sub_iff_add_le.mpr (hw i j))⟩,?_⟩⟩
    simp [Caps.value]

end Interpolation
end SmoothRates
