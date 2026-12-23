import Prices

/-! # Two local dual potentials from an equality-flat field

A common barrier keeps every minimizer in the same compact set. Projecting
through two different base points and subtracting gives a potential for the
lift itself. A unique transverse support supplies strict contact of the first
dual potential. We first work in coordinates centered at that support.
-/
noncomputable section
open Set Module Filter Metric
open scoped Topology Classical RealInnerProductSpace
namespace EDim

variable {E S : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] {V : Set E} {U : Set S} {A : Type*}
    {J : S × E → A} {k : ℕ} {a : E → E} {d : S}

/-- The family stores minimizers over the *same* primal chart throughout an
    open ball of prices. The slopes are measured relative to zero. -/
structure Window (s : Atlas (U ×ˢ V) J k) where
  D : Set E
  op : IsOpen D
  cv : Convex ℝ D
  origin : (0:E) ∈ D
  r : ℝ
  pos : 0 < r
  sub : closedBall (0:E) r ⊆ V
  choose : ∀ w ∈ D, {q : Minimum (shift s (innerSL ℝ w)) // q.r = r}

namespace Window
variable {s : Atlas (U ×ˢ V) J k} (b : Window s)

def m (d : S) (w : E) := if h : w ∈ b.D then (b.choose w h).val.m d else 0

lemma m_eq {w : E} (hw : w ∈ b.D) (d : S) : b.m d w = (b.choose w hw).val.m d := by
  rw [m,dif_pos hw]

lemma mem (hd : d ∈ U) {w : E} (hw : w ∈ b.D) : b.m d w ∈ V := by
  rw [b.m_eq hw]; exact (b.choose w hw).val.mem hd

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma unique (hd : d ∈ U) {w y : E} (hw : w ∈ b.D) (hy : y ∈ V) (hne : y ≠ b.m d w) :
    ⟪w,y⟫ - s.f (d,y) < ⟪w,b.m d w⟫ - s.f (d,b.m d w) := by
  rw [b.m_eq hw] at hne ⊢
  by_contra! he
  apply hne
  apply (b.choose w hw).val.unique hd hy
  change s.f (d,y) - ⟪w,y⟫ ≤ s.f (d,(b.choose w hw).val.m d) - ⟪w,(b.choose w hw).val.m d⟫
  linarith

lemma dual (hd : d ∈ U) : Dual E b.D (fun y => s.f (d,y)) (b.m d) := by
  let := FiniteDimensional.proper_real E
  have q := (b.choose 0 b.origin).val
  refine ⟨b.op,closedBall 0 b.r,isCompact_closedBall _ _,?_,?_,
    fun w hw y hy => b.unique hd hw (b.sub hy)⟩
  · exact (s.cv.continuousOn (q.baseOpen.prod q.vertOpen)).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hd,b.sub hy⟩)
  · intro w hw
    rw [b.m_eq hw]
    exact closedBall_subset_closedBall (b.choose w hw).property.le
      (ball_subset_closedBall ((b.choose w hw).val.interior d hd))

include b in
/-- The second dual potential tests an arbitrary, possibly very long displacement
    by scaling it into the window and dividing back out. -/
theorem centered [CompleteSpace E] (h0 : (0:S) ∈ U) (hz : (0:E) ∈ V)
    (gap : ∀ y ∈ V, y ≠ 0 → s.f (0,0) < s.f (0,y))
    (one : ∀ w, Bids V (fun y => s.f (0,y)) 0 w → w = 0)
    (lift : ∀ y ∈ V, (d,a y) ∈ s.K (0,y)) : Nonempty (Probe V a 0) := by
  have q := (b.choose 0 b.origin).val
  have center : b.m 0 0 = 0 := by
    by_contra h
    have he := b.unique h0 b.origin hz (Ne.symm h)
    simp only [inner_zero_left,zero_sub,neg_lt_neg_iff] at he
    exact he.not_ge (gap _ (b.mem h0 b.origin) h).le
  have nz (w : E) (hw : w ∈ b.D) (hn : w ≠ 0) : b.m 0 w ≠ 0 := by
    intro e
    apply hn
    apply one
    intro y hy
    change s.f (0,0) + ⟪w,y-0⟫ ≤ s.f (0,y)
    rw [sub_zero]
    by_cases he : y = 0
    · simp [he]
    have h := b.unique h0 hw hy (by rwa [e])
    rw [e,inner_zero_right] at h
    linarith
  obtain ⟨c,hc,hcd⟩ := (along q.baseOpen h0 d).exists_gt
  rw [zero_add] at hcd
  let φ (v : S) := Dual.val (fun y => s.f (v,y)) (b.m v)
  refine ⟨b.D,b.op,b.cv,b.origin,b.m 0,center,fun _ hw => b.mem h0 hw,
    (b.dual h0).continuous,φ 0,fun _ hw => (b.dual h0).gradient hw,?_,
    fun w => c⁻¹ * (φ (c • d) w - φ 0 w),fun w hw => ?_⟩
  · intro w hw hn
    have h := b.unique h0 hw hz (nz w hw hn).symm
    simp only [φ,Dual.val,center,inner_zero_left,inner_zero_right,add_zero] at h ⊢
    linarith
  · have dh : b.m (c • d) w - b.m 0 w = c • a (b.m 0 w) := by
      have mem0 := (b.choose w hw).val.mem h0
      rw [b.m_eq hw,b.m_eq hw]
      apply (b.choose w hw).val.lift h0 hcd
      rw [sub_zero,← Prod.smul_mk]
      exact (s.K _).smul_mem c (lift _ mem0)
    have hg := grad_scale c⁻¹ (grad_sub ((b.dual hcd).gradient hw) ((b.dual h0).gradient hw))
    rwa [dh,inv_smul_smul₀ hc.ne'] at hg

end Window

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ E] [CompleteSpace E]

/-- The common barrier is supplied by compactness of a single transverse sphere. -/
theorem centered_probe (s : Atlas (U ×ˢ V) J k) (uo : IsOpen U) (vo : IsOpen V) (vc : Convex ℝ V)
    (h0 : (0:S) ∈ U) (hz : (0:E) ∈ V)
    (gap : ∀ y ∈ V, y ≠ 0 → s.f (0,0) < s.f (0,y))
    (one : ∀ w, Bids V (fun y => s.f (0,y)) 0 w → w = 0)
    (lift : ∀ y ∈ V, (d,a y) ∈ s.K (0,y)) : Nonempty (Probe V a 0) := by
  obtain ⟨r,hr,sub,W,hw,wo,wc,sw,ev⟩ := windows s.cv uo vo h0 hz gap
  let t := s.restrict (prod_mono sw (Subset.refl V)) (wc.prod vc)
  have lim : Tendsto (fun w : E => innerSL ℝ w) (𝓝 0) (𝓝 0) := by
    simpa using (innerSL ℝ (E := E)).continuous.tendsto 0
  obtain ⟨ρ,hρ,ed⟩ := Metric.mem_nhds_iff.mp (lim.eventually ev)
  have pick (w : E) (hw : w ∈ ball (0:E) ρ) :
      Nonempty {q : Minimum (shift t (innerSL ℝ w)) // q.r = r} := by
    have gw : ∀ x ∈ W, ∀ y ∈ sphere (0:E) r,
        (shift t (innerSL ℝ w)).f (x,0) < (shift t (innerSL ℝ w)).f (x,y) := by
      intro x hx y hy
      change s.f (x,0) - (innerSL ℝ w) 0 < s.f (x,y) - (innerSL ℝ w) y
      rw [map_zero,sub_zero]
      exact ed hw x hx y hy
    obtain ⟨q,hq⟩ := Minimum.exists_of_gap _ wo wc vo vc hr sub gw
    exact ⟨q,hq⟩
  let b : Window t := ⟨_,isOpen_ball,convex_ball _ _,mem_ball_self hρ,r,hr,sub,
    fun w h => (pick w h).some⟩
  exact b.centered (mem_of_mem_nhds hw) hz gap one lift

omit [FiniteDimensional ℝ E] in
/-- Translating the origin in the primal space adds an affine function to
    the first dual potential and leaves the second gradient unchanged. -/
lemma Probe.translate {x : E} (b : Probe {y | x+y ∈ V} (fun y => a (x+y)) 0) :
    Nonempty (Probe V a x) := by
  refine ⟨b.D,b.op,b.cv,b.origin,fun w => x+b.p w,by simp [b.center],fun _ h => b.sub h,
    continuousOn_const.add b.cp,fun w => ⟪x,w⟫ + b.φ w,fun w hw => ?_,?_,b.Q,b.dq⟩
  · have h : HasGradientAt (fun y => ⟪x,y⟫) x w := (innerSL ℝ x).hasFDerivAt
    exact grad_add h (b.dp w hw)
  · intro w hw hn
    have h := b.strict w hw hn
    rw [inner_zero_left,add_zero] at h
    rw [inner_zero_right]; linarith

end EDim
