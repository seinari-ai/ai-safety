import AffineModel
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # Eliminating a transverse cost

A strict minimum on one vertical slice gives a compact barrier, stable under
small changes in both base point and vertical price. Minimize on the vertical
slice throughout that window. The new equality flats are *full* projections
of the old ones: an attempted lift beyond the chart would cross the barrier.
-/

noncomputable section
open Set Module Filter Metric
open scoped Topology Classical
namespace EDim

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A B : Type*}
  {U W : Set E} {V : Set F} {G : E → A} {k : ℕ}

namespace Atlas
variable (s : Atlas U G k)

def restrict (sub : W ⊆ U) (hc : Convex ℝ W) : Atlas W G k where
  f := s.f
  cv := s.cv.subset sub hc
  K := s.K
  size x hx := s.size x (sub hx)
  cell x hx y hy := s.cell x (sub hx) y (sub hy)
  refines x hx y hy := s.refines x (sub hx) y (sub hy)

def tilt (p : E →ₗ[ℝ] ℝ) : Atlas U G k where
  f x := s.f x - p x
  cv := s.cv.sub (p.concaveOn s.cv.1)
  K := s.K
  size := s.size
  cell x hx y hy := by
    rw [← s.cell x hx y hy]
    simp only [Flat, mid_smul, map_add, map_smul, smul_eq_mul]
    constructor <;> intro h <;> linarith
  refines x hx y hy h := by
    apply s.refines x hx y hy
    simp only [Flat, mid_smul, map_add, map_smul, smul_eq_mul] at h ⊢
    linarith

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Arbitrary affine restriction, retaining the same dimension budget. -/
def pull (j : F →ᵃ[ℝ] E) (sub : MapsTo j V U) (hc : Convex ℝ V)
    {H : F → B} (link : ∀ x ∈ V, ∀ y ∈ V, G (j x) = G (j y) → H x = H y) :
    Atlas V H k where
  f := s.f ∘ j
  cv := (s.cv.comp_affineMap j).subset sub hc
  K x := (s.K (j x)).comap j.linear
  size x hx := by
    obtain ⟨v,hv⟩ := s.equations (sub hx)
    have he : (s.K (j x)).comap j.linear = LinearMap.ker (v.comp j.linear) := by
      ext d
      rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.comp_apply, hv]
    have hr := (v.comp j.linear).range.finrank_le
    have hr' : finrank ℝ (v.comp j.linear).range ≤ k := by simpa [Vec] using hr
    rw [he]
    exact (v.comp j.linear).finrank_range_add_finrank_ker.ge.trans (Nat.add_le_add_right hr' _)
  cell x hx y hy := by
    have hd : j.linear (y-x) = j y - j x := by
      rw [eq_sub_iff_add_eq]
      change j.linear (y-x) +ᵥ j x = j y
      rw [← j.map_vadd, vadd_eq_add, sub_add_cancel]
    rw [Submodule.mem_comap, hd, ← s.cell _ (sub hx) _ (sub hy)]
    unfold Flat
    simp only [Function.comp_apply, j.map_midpoint]
  refines x hx y hy h := by
    apply link x hx y hy (s.refines _ (sub hx) _ (sub hy) _)
    simpa only [Flat, Function.comp_apply, j.map_midpoint] using h

end Atlas

variable {J : E × F → B} {s : Atlas (U ×ˢ V) J k}

/-- A uniform barrier for perturbations by all sufficiently small linear prices. -/
theorem windows [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E × F → ℝ} (hf : ConvexOn ℝ (U ×ˢ V) f)
    (ho : IsOpen U) (hv : IsOpen V) {a : E} (ha : a ∈ U) (hz : (0:F) ∈ V)
    (gap : ∀ y ∈ V, y ≠ 0 → f (a,0) < f (a,y)) :
    ∃ r > 0, closedBall (0:F) r ⊆ V ∧ ∃ W ∈ 𝓝 a, IsOpen W ∧ Convex ℝ W ∧ W ⊆ U ∧
      ∀ᶠ p : F →L[ℝ] ℝ in 𝓝 0, ∀ x ∈ W, ∀ y ∈ sphere (0:F) r,
        f (x,0) < f (x,y) - p y := by
  let := FiniteDimensional.proper_real F
  obtain ⟨r,hr,hrv⟩ := nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds hz)
  let S : Set ((E × (F →L[ℝ] ℝ)) × F) := {z | z.1.1 ∈ U ∧ z.2 ∈ V ∧
    f (z.1.1,0) < f (z.1.1,z.2) - z.1.2 z.2}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z h
    have c := hf.continuousOn (ho.prod hv)
    have c₁ := c.continuousAt ((ho.prod hv).mem_nhds (show (z.1.1,(0:F)) ∈ U ×ˢ V from ⟨h.1,hz⟩))
    have c₂ := c.continuousAt ((ho.prod hv).mem_nhds (show (z.1.1,z.2) ∈ U ×ˢ V from ⟨h.1,h.2.1⟩))
    have cx : ContinuousAt (fun u : (E × (F →L[ℝ] ℝ)) × F => u.1.1) z :=
      (continuous_fst.fst).continuousAt
    have cp : ContinuousAt (fun u : (E × (F →L[ℝ] ℝ)) × F => u.1.2) z :=
      (continuous_fst.snd).continuousAt
    have h₁ : ContinuousAt (fun u : (E × (F →L[ℝ] ℝ)) × F => f (u.1.1,0)) z :=
      ContinuousAt.comp (f := fun u : (E × (F →L[ℝ] ℝ)) × F => (u.1.1,(0:F))) c₁ (cx.prodMk continuousAt_const)
    have h₂ : ContinuousAt (fun u : (E × (F →L[ℝ] ℝ)) × F => f (u.1.1,u.2)) z :=
      ContinuousAt.comp (f := fun u : (E × (F →L[ℝ] ℝ)) × F => (u.1.1,u.2)) c₂ (cx.prodMk continuousAt_snd)
    exact (cx.eventually (ho.eventually_mem h.1)).and
      ((continuousAt_snd.eventually (hv.eventually_mem h.2.1)).and
        (h₁.eventually_lt (h₂.sub (cp.clm_apply continuousAt_snd)) h.2.2))
  have hsub : {(a,(0 : F →L[ℝ] ℝ))} ×ˢ sphere (0:F) r ⊆ S := by
    rintro ⟨z,y⟩ ⟨(e : z = _),hy⟩
    subst z
    have h := hrv (sphere_subset_closedBall hy)
    refine ⟨ha,h,?_⟩
    have ne : y ≠ 0 := by
      intro he
      change y ∈ sphere (0:F) r at hy
      rw [he, mem_sphere, dist_self] at hy
      exact hr.ne hy
    simpa using gap y h ne
  obtain ⟨T,D,hT,_,ht,hd,hTD⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere 0 r) hs hsub
  obtain ⟨X,hX,P,hP,hxp⟩ := mem_nhds_prod_iff.mp (hT.mem_nhds (ht (mem_singleton _)))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hX (ho.mem_nhds ha))
  refine ⟨r,hr,hrv,ball a ε,ball_mem_nhds _ hε,isOpen_ball,convex_ball _ _,
    fun _ hw => (hball hw).2,?_⟩
  filter_upwards [hP] with p hp x hx y hy
  exact (hTD (show ((x,p),y) ∈ T ×ˢ D from ⟨hxp ⟨(hball hx).1,hp⟩,hd hy⟩)).2.2

/-- The radius controls how far any lifted flat can travel in a vertical slice. -/
structure Minimum (s : Atlas (U ×ˢ V) J k) where
  baseOpen : IsOpen U
  baseConvex : Convex ℝ U
  vertOpen : IsOpen V
  vertConvex : Convex ℝ V
  r : ℝ
  pos : 0 < r
  sub : closedBall (0:F) r ⊆ V
  gap : ∀ x ∈ U, ∀ y ∈ sphere (0:F) r, s.f (x,0) < s.f (x,y)
  m : E → F
  interior : ∀ x ∈ U, m x ∈ ball (0:F) r
  least : ∀ x ∈ U, ∀ y ∈ V, s.f (x,m x) ≤ s.f (x,y)

namespace Minimum
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem exists_of_gap (s : Atlas (U ×ˢ V) J k) (ho : IsOpen U) (hc : Convex ℝ U)
    (vo : IsOpen V) (vc : Convex ℝ V) {r : ℝ} (hr : 0 < r) (sub : closedBall (0:F) r ⊆ V)
    (gap : ∀ x ∈ U, ∀ y ∈ sphere (0:F) r, s.f (x,0) < s.f (x,y)) : ∃ q : Minimum s, q.r = r := by
  let := FiniteDimensional.proper_real F
  have chooseM (x : E) : ∃ y, x ∈ U → y ∈ ball (0:F) r ∧ ∀ t ∈ V, s.f (x,y) ≤ s.f (x,t) := by
    by_cases hx : x ∈ U
    · let f (y : F) := s.f (x,y)
      have cf : ConvexOn ℝ V f := by
        refine ⟨vc, fun y hy z hz a b ha hb hab => ?_⟩
        have h := s.cv.2 (show (x,y) ∈ U ×ˢ V from ⟨hx,hy⟩)
          (show (x,z) ∈ U ×ˢ V from ⟨hx,hz⟩) ha hb hab
        rwa [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul] at h
      have hzero : (0:F) ∈ closedBall 0 r := mem_closedBall_self hr.le
      obtain ⟨y,hy,hmin⟩ := (isCompact_closedBall (0:F) r).exists_isMinOn ⟨0,hzero⟩
        ((cf.continuousOn vo).mono sub)
      have hb : y ∈ ball (0:F) r := by
        apply mem_ball.mpr
        exact (mem_closedBall.mp hy).lt_of_ne fun eq =>
          (gap x hx y (mem_sphere.mpr eq)).not_ge (hmin hzero)
      refine ⟨y,fun _ => ⟨hb, fun t ht => ?_⟩⟩
      have hl := hmin.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds hb) ball_subset_closedBall)
      exact IsMinOn.of_isLocalMinOn_of_convexOn (sub hy) (hl.on V) cf ht
    exact ⟨0,fun h => (hx h).elim⟩
  choose m hm using chooseM
  exact ⟨⟨ho,hc,vo,vc,r,hr,sub,gap,m,fun x hx => (hm x hx).1,fun x hx => (hm x hx).2⟩,rfl⟩

variable (q : Minimum s)
omit [FiniteDimensional ℝ F]

def value (x : E) := s.f (x,q.m x)

omit [FiniteDimensional ℝ E] in
lemma mem {x : E} (hx : x ∈ U) : q.m x ∈ V := q.sub (ball_subset_closedBall (q.interior x hx))

omit [FiniteDimensional ℝ E] in
lemma cv : ConvexOn ℝ U q.value := by
  refine ⟨q.baseConvex, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (q.least _ (q.baseConvex hx hy ha hb hab) _
    (q.vertConvex (q.mem hx) (q.mem hy) ha hb hab)).trans
    (s.cv.2 (show (x,q.m x) ∈ U ×ˢ V from ⟨hx,q.mem hx⟩)
      (show (y,q.m y) ∈ U ×ˢ V from ⟨hy,q.mem hy⟩) ha hb hab)

omit [FiniteDimensional ℝ E] in
lemma support {x : E} {p : E →ₗ[ℝ] ℝ} (hp : Supports U q.value x p) :
    Supports (U ×ˢ V) s.f (x,q.m x) (p.comp (LinearMap.fst ℝ E F)) := by
  intro z hz
  exact (hp _ hz.1).trans (q.least _ hz.1 _ hz.2)

/-- No projected flat can cross the barrier even when the putative endpoint
of its lift lies outside the original domain. -/
theorem inside {x y : E} (hx : x ∈ U) (hy : y ∈ U) {v : F}
    (hv : (y-x,v) ∈ s.K (x,q.m x)) : q.m x + v ∈ ball (0:F) q.r := by
  obtain ⟨p,hp⟩ := supporting q.baseOpen q.cv hx
  by_contra hb
  have hstart := mem_ball.mp (q.interior x hx)
  rw [mem_ball, dist_zero_right, not_lt] at hb
  rw [dist_zero_right] at hstart
  obtain ⟨w,⟨a,b,ha,hb',hab,he⟩,hw⟩ := (convex_segment (𝕜 := ℝ) (q.m x) (q.m x + v)).isPreconnected.intermediate_value
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) continuous_norm.continuousOn
    (show q.r ∈ Icc ‖q.m x‖ ‖q.m x + v‖ from ⟨hstart.le,hb⟩)
  have hw' : w ∈ sphere (0:F) q.r := mem_sphere.mpr ((dist_zero_right w).trans hw)
  let z := a • x + b • y
  have hz : z ∈ U := q.baseConvex hx hy ha hb' hab
  have hz' : (z,w) ∈ U ×ˢ V := ⟨hz,q.sub (sphere_subset_closedBall hw')⟩
  have heq : (z,w) - (x,q.m x) = b • (y-x,v) := by
    rw [Prod.mk_sub_mk, Prod.smul_mk, ← he]
    have ha' : a = 1-b := by linarith
    unfold z
    rw [ha']
    congr 1 <;> module
  have hx' : (x,q.m x) ∈ U ×ˢ V := ⟨hx,q.mem hx⟩
  have hprice := s.price (q.baseOpen.prod q.vertOpen) hx' hz' (q.support hp)
    ((s.cell _ hx' _ hz').mpr (by rw [heq]; exact (s.K _).smul_mem b hv))
  change q.value x + p (z-x) = s.f (z,w) at hprice
  have hsmall : q.value z < s.f (z,w) := (q.least z hz 0 (q.sub (mem_closedBall_self q.pos.le))).trans_lt
    (q.gap z hz w hw')
  exact hsmall.not_ge (hprice ▸ hp z hz)

/-- The first projection is injective on every lifted direction space. -/
theorem vertical {x : E} (hx : x ∈ U) {v : F} (hv : (0,v) ∈ s.K (x,q.m x)) : v = 0 := by
  by_contra h
  let t := 2 * q.r / ‖v‖
  have hn := norm_pos_iff.mpr h
  have ht : 0 < t := div_pos (mul_pos (by norm_num) q.pos) hn
  have hh : (x-x,t • v) ∈ s.K (x,q.m x) := by
    simpa using (s.K _).smul_mem t hv
  have ha := mem_ball.mp (q.inside hx hx hh)
  have hb := mem_ball.mp (q.interior x hx)
  rw [dist_zero_right] at ha hb
  have hc := norm_sub_le (q.m x + t • v) (q.m x)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht, show t * ‖v‖ = 2 * q.r
    from div_mul_cancel₀ _ hn.ne'] at hc
  linarith

/-- Equality of the minimized potential precisely detects equality of the two lifts. -/
lemma flat_iff {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    Flat q.value x y ↔ (y-x,q.m y-q.m x) ∈ s.K (x,q.m x) := by
  have hx' : (x,q.m x) ∈ U ×ˢ V := ⟨hx,q.mem hx⟩
  have hy' : (y,q.m y) ∈ U ×ˢ V := ⟨hy,q.mem hy⟩
  rw [← Prod.mk_sub_mk, ← s.cell _ hx' _ hy']
  have hlow := q.least _ (q.baseConvex.midpoint_mem hx hy) _ (q.vertConvex.midpoint_mem (q.mem hx) (q.mem hy))
  have mid : midpoint ℝ (x,q.m x) (y,q.m y) = (midpoint ℝ x y,midpoint ℝ (q.m x) (q.m y)) := by
    simp only [mid_smul, Prod.smul_mk, Prod.mk_add_mk]
  unfold Flat
  rw [mid]
  have hhigh := mid_le s.cv hx' hy'
  rw [mid] at hhigh
  constructor
  · unfold value
    intro h
    linarith
  · intro h
    obtain ⟨b,hb⟩ := supporting q.baseOpen q.cv hx
    have H := q.support hb
    apply tied_flat q.cv hx hy hb
    apply s.price (q.baseOpen.prod q.vertOpen) hx' hy' H
    unfold Flat
    rwa [mid]

/-- Each projected direction has its prescribed lift at *every* endpoint. -/
theorem lift {x y : E} (hx : x ∈ U) (hy : y ∈ U) {v : F}
    (hv : (y-x,v) ∈ s.K (x,q.m x)) : q.m y - q.m x = v := by
  obtain ⟨p,hp⟩ := supporting q.baseOpen q.cv hx
  have hx' : (x,q.m x) ∈ U ×ˢ V := ⟨hx,q.mem hx⟩
  have hy' : (y,q.m x + v) ∈ U ×ˢ V := ⟨hy,q.sub (ball_subset_closedBall (q.inside hx hy hv))⟩
  have he := s.price (q.baseOpen.prod q.vertOpen) hx' hy' (q.support hp)
    ((s.cell _ hx' _ hy').mpr (by simpa using hv))
  change q.value x + p (y-x) = s.f (y,q.m x + v) at he
  have he' : q.value x + p (y-x) = q.value y :=
    le_antisymm (hp _ hy) ((q.least _ hy _ hy'.2).trans he.ge)
  have htrue := (q.flat_iff hx hy).mp (tied_flat q.cv hx hy hp he')
  apply sub_eq_zero.mp
  apply q.vertical hx
  simpa using (s.K _).sub_mem htrue hv

def dir (x : E) := (s.K (x,q.m x)).map (LinearMap.fst ℝ E F)

theorem dim {x : E} (hx : x ∈ U) : finrank ℝ (q.dir x) = finrank ℝ (s.K (x,q.m x)) := by
  let T := s.K (x,q.m x)
  let j := (LinearMap.fst ℝ E F).comp T.subtype
  have hi : Function.Injective j := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨⟨u,v⟩,h⟩ (hu : u = 0)
    subst u
    exact Subtype.ext (Prod.ext rfl (q.vertical hx h))
  have h : q.dir x = j.range := by
    ext w
    constructor
    · rintro ⟨v,hv,e⟩
      exact ⟨⟨v,hv⟩,e⟩
    · rintro ⟨⟨v,hv⟩,e⟩
      exact ⟨v,hv,e⟩
  rw [h]
  exact LinearMap.finrank_range_of_inj hi

theorem cell {x y : E} (hx : x ∈ U) (hy : y ∈ U) : Flat q.value x y ↔ y-x ∈ q.dir x := by
  rw [q.flat_iff hx hy]
  constructor
  · exact fun h => ⟨(y-x,q.m y-q.m x),h,rfl⟩
  · rintro ⟨⟨u,v⟩,h,(e : u = y-x)⟩
    subst u
    rwa [q.lift hx hy h]

/-- The base pays the joint budget minus the full dimension of the eliminated space. -/
def project {d : ℕ} (bound : k ≤ d + finrank ℝ F)
    (link : ∀ x ∈ U, ∀ y ∈ U, J (x,q.m x) = J (y,q.m y) → G x = G y) : Atlas U G d where
  f := q.value
  cv := q.cv
  K := q.dir
  size x hx := by
    have h := s.size (x,q.m x) ⟨hx,q.mem hx⟩
    rw [finrank_prod] at h
    rw [q.dim hx]
    omega
  cell _ hx _ hy := q.cell hx hy
  refines x hx y hy h := link x hx y hy (s.refines _ ⟨hx,q.mem hx⟩ _ ⟨hy,q.mem hy⟩
    ((s.cell _ ⟨hx,q.mem hx⟩ _ ⟨hy,q.mem hy⟩).mpr ((q.flat_iff hx hy).mp h)))

end Minimum
end EDim
