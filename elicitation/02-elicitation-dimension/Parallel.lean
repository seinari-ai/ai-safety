import Products

/-! # Parallel transport of equality directions

If every small vertical tilt projects to a potential affine along a fixed
base displacement, the minimizing lift of that displacement is independent of
the base point. No regularity of the original report or its coefficients enters.
-/
noncomputable section
open Set Module Filter Metric
open scoped Topology Classical
namespace EDim

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Type*}
  {U : Set E} {V : Set F} {J : E × F → A} {k : ℕ}

/-- Two functions on a convex set with a common supporting selection have
identical increments. Bisection cancels the intermediate linear form. -/
theorem shared_increments {g h : E → ℝ} (hc : Convex ℝ U)
    (price : ∀ x ∈ U, ∃ p : E →ₗ[ℝ] ℝ, Supports U g x p ∧ Supports U h x p)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) : g x - h x = g y - h y := by
  let P (u : E) (hu : u ∈ U) := (price u hu).choose
  have bound (n : ℕ) : ∀ u, ∀ hu : u ∈ U, ∀ v, ∀ hv : v ∈ U,
      (2:ℝ)^n * |(g u - h u) - (g v - h v)| ≤ (P v hv - P u hu) (v-u) := by
    induction n with
    | zero =>
      intro u hu v hv
      have h₁ : g u + P u hu (v-u) ≤ g v := (price u hu).choose_spec.1 _ hv
      have h₂ : h u + P u hu (v-u) ≤ h v := (price u hu).choose_spec.2 _ hv
      have h₃ : g v + P v hv (u-v) ≤ g u := (price v hv).choose_spec.1 _ hu
      have h₄ : h v + P v hv (u-v) ≤ h u := (price v hv).choose_spec.2 _ hu
      rw [pow_zero,one_mul,LinearMap.sub_apply,abs_le]
      simp only [map_sub] at *
      constructor <;> linarith
    | succ n ih =>
      intro u hu v hv
      let m := midpoint ℝ u v
      have hm : m ∈ U := hc.midpoint_mem hu hv
      have h₁ := ih u hu m hm
      have h₂ := ih m hm v hv
      have htri := mul_le_mul_of_nonneg_left (abs_sub_le (g u-h u) (g m-h m) (g v-h v))
        (show 0 ≤ (2:ℝ)^n by positivity)
      have hleft : m-u = (1/2:ℝ) • (v-u) := by unfold m; rw [mid_smul]; module
      have hright : v-m = (1/2:ℝ) • (v-u) := by unfold m; rw [mid_smul]; module
      rw [hleft,map_smul,smul_eq_mul,LinearMap.sub_apply] at h₁
      rw [hright,map_smul,smul_eq_mul,LinearMap.sub_apply] at h₂
      rw [pow_succ,LinearMap.sub_apply]
      linarith only [h₁,h₂,htri]
  by_contra he
  have hp := abs_pos.mpr (sub_ne_zero.mpr he)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt
    ((P y hy - P x hx) (y-x) / |(g x-h x) - (g y-h y)|) (show (1:ℝ)<2 by norm_num)
  exact ((div_lt_iff₀ hp).mp hn).not_ge (bound n _ hx _ hy)

namespace Minimum
variable {s : Atlas (U ×ˢ V) J k} (q : Minimum s) [FiniteDimensional ℝ E]

lemma unique {x : E} (hx : x ∈ U) {u : F} (hu : u ∈ V)
    (he : s.f (x,u) ≤ q.value x) : u = q.m x := by
  obtain ⟨p,hp⟩ := supporting q.baseOpen q.cv hx
  have hx' : (x,q.m x) ∈ U ×ˢ V := ⟨hx,q.mem hx⟩
  have hu' : (x,u) ∈ U ×ˢ V := ⟨hx,hu⟩
  have hh := q.support hp
  have ht : s.f (x,q.m x) + (p.comp (LinearMap.fst ℝ E F)) ((x,u)-(x,q.m x)) = s.f (x,u) := by
    apply (hh _ hu').antisymm
    simpa [value] using he
  have h := (s.cell _ hx' _ hu').mp (tied_flat s.cv hx' hu' hh ht)
  exact sub_eq_zero.mp (q.vertical hx (by simpa using h))

/-- A flat parallel family downstairs has constant value increments. -/
lemma increments {d x y : E} (hx : x ∈ U) (hy : y ∈ U) (hxd : x+d ∈ U) (hyd : y+d ∈ U)
    (flat : ∀ z ∈ U, z+d ∈ U → Flat q.value z (z+d)) :
    q.value (x+d) - q.value x = q.value (y+d) - q.value y := by
  let W := U ∩ (fun x => x+d) ⁻¹' U
  have hw : Convex ℝ W := by
    refine q.baseConvex.inter ?_
    intro a ha b hb u v hu hv huv
    have h := q.baseConvex (show a+d ∈ U from ha) (show b+d ∈ U from hb) hu hv huv
    rwa [smul_add,smul_add,add_add_add_comm,← add_smul,huv,one_smul] at h
  refine shared_increments (g := fun z => q.value (z+d)) (h := q.value) hw ?_ ⟨hx,hxd⟩ ⟨hy,hyd⟩
  intro z hz
  obtain ⟨p,hp⟩ := supporting q.baseOpen q.cv hz.1
  have hz' : (z,q.m z) ∈ U ×ˢ V := ⟨hz.1,q.mem hz.1⟩
  have hd' : (z+d,q.m (z+d)) ∈ U ×ˢ V := ⟨hz.2,q.mem hz.2⟩
  have hprice : q.value z + p ((z+d)-z) = q.value (z+d) :=
    s.price (q.baseOpen.prod q.vertOpen) hz' hd' (q.support hp)
      ((s.cell _ hz' _ hd').mpr ((q.flat_iff hz.1 hz.2).mp (flat _ hz.1 hz.2)))
  refine ⟨p,?_,fun _ hu => hp _ hu.1⟩
  intro u hu
  have ht := Atlas.transfer hp hprice (u+d) hu.2
  rwa [add_sub_add_right_eq_sub] at ht

end Minimum

/-- A tilt in the eliminated coordinates, expressed in the dual norm topology. -/
def shift (s : Atlas (U ×ˢ V) J k) (p : F →L[ℝ] ℝ) :=
  s.tilt (p.toLinearMap.comp (LinearMap.snd ℝ E F))

variable {s : Atlas (U ×ˢ V) J k} [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A one-sided envelope bound. The unperturbed minimizer is unique. On the
compact part where a linear price would improve by at least ε, optimality has
a positive gap; that same gap excludes all small perturbations. -/
theorem envelope (q : Minimum s) {x : E} (hx : x ∈ U) (L : F →L[ℝ] ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → ∀ b : Minimum (shift s (t • L)), b.r = q.r →
      q.value x - t * (L (q.m x) + ε) ≤ b.value x ∧ b.value x ≤ q.value x - t * L (q.m x) := by
  let := FiniteDimensional.proper_real F
  let D := closedBall (0:F) q.r ∩ {u | L (q.m x) + ε ≤ L u}
  let T : Set (ℝ × F) := {z | z.2 ∈ V ∧ q.value x - z.1 * L (q.m x) < s.f (x,z.2) - z.1 * L z.2}
  have hd : IsCompact D := (isCompact_closedBall 0 q.r).inter_right
    (isClosed_le continuous_const L.continuous)
  have ht : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have c := s.cv.continuousOn (q.baseOpen.prod q.vertOpen)
    have hz' : (x,z.2) ∈ U ×ˢ V := ⟨hx,hz.1⟩
    have cf : ContinuousAt (fun u : ℝ × F => s.f (x,u.2)) z :=
      ContinuousAt.comp (f := fun u : ℝ × F => (x,u.2))
        (c.continuousAt ((q.baseOpen.prod q.vertOpen).mem_nhds hz'))
        (continuousAt_const.prodMk continuousAt_snd)
    exact (continuousAt_snd.eventually (q.vertOpen.eventually_mem hz.1)).and
      ((continuous_const.sub (continuous_fst.mul continuous_const)).continuousAt.eventually_lt (cf.sub (continuous_fst.mul
        (L.continuous.comp continuous_snd)).continuousAt) hz.2)
  have hsub : {(0:ℝ)} ×ˢ D ⊆ T := by
    rintro ⟨t,u⟩ ⟨(e : t = 0),hu⟩
    subst t
    have hu' := q.sub hu.1
    refine ⟨hu',?_⟩
    change q.value x - 0 * L (q.m x) < s.f (x,u) - 0 * L u
    simp only [zero_mul,sub_zero]
    by_contra! h
    have ee : u = q.m x := q.unique hx hu' h
    have hh : L (q.m x) + ε ≤ L u := hu.2
    rw [ee] at hh
    linarith
  obtain ⟨X,Y,hx',_,hx0,hy,hxy⟩ := generalized_tube_lemma isCompact_singleton hd ht hsub
  filter_upwards [hx'.mem_nhds (hx0 (mem_singleton _))] with t ht' htpos b hr
  have hmin : b.value x ≤ q.value x - t * L (q.m x) := b.least x hx _ (q.mem hx)
  refine ⟨?_,hmin⟩
  change q.value x - t * (L (q.m x) + ε) ≤ s.f (x,b.m x) - t * L (b.m x)
  by_cases h : L (q.m x) + ε ≤ L (b.m x)
  · have hm : b.m x ∈ D := ⟨by rw [← hr]; exact ball_subset_closedBall (b.interior _ hx),h⟩
    have hlt : q.value x - t * L (q.m x) < b.value x :=
      (hxy (show (t,b.m x) ∈ X ×ˢ Y from ⟨ht',hy hm⟩)).2
    exact (hlt.not_ge hmin).elim
  · have hh : q.value x ≤ s.f (x,b.m x) := q.least _ hx _ (b.mem hx)
    exact sub_le_sub hh (mul_le_mul_of_nonneg_left (lt_of_not_ge h).le htpos.le)

/-- A family of complete projected flats at all small prices forces the same
lifted increment at every base point. -/
theorem transport (q : Minimum s) {d x y : E} (hx : x ∈ U) (hy : y ∈ U)
    (hxd : x+d ∈ U) (hyd : y+d ∈ U)
    (flat : ∀ z ∈ U, z+d ∈ U → Flat q.value z (z+d))
    (all : ∀ᶠ p : F →L[ℝ] ℝ in 𝓝 0, ∃ b : Minimum (shift s p), b.r = q.r ∧
      ∀ z ∈ U, z+d ∈ U → Flat b.value z (z+d)) :
    q.m (x+d) - q.m x = q.m (y+d) - q.m y := by
  by_contra h
  obtain ⟨L,hL⟩ := geometric_hahn_banach_point_point h
  rw [map_sub,map_sub] at hL
  let ε := (L (q.m (y+d)) - L (q.m y) - (L (q.m (x+d)) - L (q.m x))) / 4
  have he : 0 < ε := by unfold ε; linarith
  have cp : Continuous (fun t : ℝ => t • L) := continuous_id.smul continuous_const
  have hp : Tendsto (fun t : ℝ => t • L) (𝓝 0) (𝓝 0) := by
    simpa using (cp.tendsto 0)
  obtain ⟨t,ht,⟨b,hr,hb⟩,ha,hc,hd,hf⟩ := ((hp.eventually all).and
    ((envelope q hx L he).and ((envelope q hy L he).and
      ((envelope q hxd L he).and (envelope q hyd L he))))).exists_gt
  have a := q.increments hx hy hxd hyd flat
  have z := b.increments hx hy hxd hyd hb
  have hc' := (hc ht b hr).1
  have hd' := (hd ht b hr).1
  have ha' := (ha ht b hr).2
  have hf' := (hf ht b hr).2
  have et : 0 < t * ε := mul_pos ht he
  unfold ε at et hc' hd'
  linarith only [a,z,hc',hd',ha',hf',et]

end EDim
