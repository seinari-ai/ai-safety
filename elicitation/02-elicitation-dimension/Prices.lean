import Coefficients
import Branches

/-! # Unique prices and differentiability of the partial dual

A quadratic upper touch gives a unique supporting price. For fixed base, the
negative tilted minimum has gradient equal to its unique minimizer, by two
competitive inequalities. No differentiability of the primal potential is used.
-/
noncomputable section
open Set Module Filter Metric
open scoped Topology Classical RealInnerProductSpace
namespace EDim

variable {E S : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] {V : Set E} {U : Set S}

/-- A supporting price in Euclidean coordinates. -/
def Bids (V : Set E) (g : E → ℝ) (x p : E) := ∀ y ∈ V, g x + ⟪p,y-x⟫ ≤ g y

def Priced (V : Set E) (g : E → ℝ) (x : E) :=
  x ∈ V ∧ ∃ p, Bids V g x p ∧ ∀ q, Bids V g x q → q = p

/-- All supports agree at a contact from above by a differentiable function. -/
lemma contact_unique {g f : E → ℝ} {x p q : E} (ho : IsOpen V) (hx : x ∈ V)
    (hp : Bids V g x p) (hq : Bids V g x q) (df : DifferentiableAt ℝ f x)
    (hm : IsLocalMax (fun z => g z - f z) x) : q = p := by
  have bound (v : E) (hv : Bids V g x v) : fderiv ℝ f x = innerSL ℝ v := by
    have hmin : IsLocalMin (fun z => f z - ⟪v,z⟫) x := by
      change ∀ᶠ z in 𝓝 x, f x - ⟪v,x⟫ ≤ f z - ⟪v,z⟫
      change ∀ᶠ z in 𝓝 x, g z - f z ≤ g x - f x at hm
      filter_upwards [hm,ho.eventually_mem hx] with z hz hu
      have he := hv z hu
      rw [inner_sub_right] at he
      linarith
    exact sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero (df.hasFDerivAt.fun_sub
      (innerSL ℝ v).hasFDerivAt))
  have eq := DFunLike.congr_fun ((bound q hq).symm.trans (bound p hp)) (q-p)
  have h : ‖q-p‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left]
    exact sub_eq_zero.mpr eq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

variable [FiniteDimensional ℝ E]

/-- Dense uniqueness of support, proved by maximizing above a paraboloid. -/
theorem frequent_price [CompleteSpace E] {g : E → ℝ} (ho : IsOpen V) (hg : ConvexOn ℝ V g)
    {x : E} (hx : x ∈ V) : ∃ᶠ y in 𝓝 x, Priced V g y := by
  let := FiniteDimensional.proper_real E
  apply frequently_iff.mpr
  intro W hw
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hw (ho.mem_nhds hx))
  have sub : closedBall x r ⊆ V := fun _ h => (hsub h).2
  have hc := (hg.continuousOn ho).mono sub
  obtain ⟨b,hb⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hc
  let M := (b-g x + 1) / r^2
  let f (y : E) := M * ‖y-x‖^2
  have cf : Continuous f := continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  have h0 : x ∈ closedBall x r := mem_closedBall_self hr.le
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall x r).exists_isMaxOn ⟨x,h0⟩ (hc.sub cf.continuousOn)
  have hi : y ∈ ball x r := by
    apply mem_ball.mpr
    apply (mem_closedBall.mp hy).lt_of_ne
    intro he
    have hl : g x - f x ≤ g y - f y := hm h0
    have he' : f y = b-g x+1 := by
      unfold f M
      rw [← dist_eq_norm,he,div_mul_cancel₀ _ (by positivity)]
    have hz : f x = 0 := by simp [f]
    have hb' := hb y hy
    rw [Real.norm_eq_abs] at hb'
    linarith [le_abs_self (g y)]
  have df : DifferentiableAt ℝ f y :=
    ((((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).norm_sq).const_mul M).differentiableAt
  have ml := hm.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hi) ball_subset_closedBall)
  obtain ⟨l,hl⟩ := supporting ho hg (sub hy)
  let p := (InnerProductSpace.toDual ℝ E).symm l.toContinuousLinearMap
  have hp : Bids V g y p := by
    intro z hz
    rw [show ⟪p,z-y⟫ = l (z-y) from InnerProductSpace.toDual_symm_apply]
    exact hl _ hz
  exact ⟨y,(hsub hy).1,sub hy,p,hp,fun q hq => contact_unique ho (sub hy) hp hq df ml⟩

/-- A compact, uniquely maximizing choice. Off-domain values will never be used. -/
structure Dual (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : Set E) (f : E → ℝ) (m : E → E) : Prop where
  op : IsOpen D
  compact : ∃ K : Set E, IsCompact K ∧ ContinuousOn f K ∧ (∀ w ∈ D, m w ∈ K) ∧
    ∀ w ∈ D, ∀ y ∈ K, y ≠ m w → ⟪w,y⟫ - f y < ⟪w,m w⟫ - f (m w)

namespace Dual
variable {D : Set E} {f : E → ℝ} {m : E → E} (b : Dual E D f m)

def val (f : E → ℝ) (m : E → E) (w : E) := ⟪w,m w⟫ - f (m w)

include b
omit [FiniteDimensional ℝ E] in
lemma continuous : ContinuousOn m D := by
  obtain ⟨K,k,cf,hm,hu⟩ := b.compact
  intro w hw
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let T := {z : K | ε ≤ dist (z:E) (m w)}
  have kt : IsCompact T := by
    let := isCompact_iff_compactSpace.mp k
    exact (isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)).isCompact
  have gap : ∀ᶠ v in 𝓝 w, ∀ z ∈ T,
      ⟪v,(z:E)⟫ - f z < ⟪v,m w⟫ - f (m w) := by
    apply uniform_near kt
    intro z hz
    have hn : (z:E) ≠ m w := dist_pos.mp (he.trans_le hz)
    have c : Continuous (fun b : E × K => ⟪b.1,(b.2:E)⟫ - f b.2) :=
      (continuous_fst.inner (continuous_subtype_val.comp continuous_snd)).sub
        (cf.domRestrict.comp continuous_snd)
    exact c.continuousAt.eventually_lt ((continuous_fst.inner continuous_const).sub
      continuous_const).continuousAt (hu w hw _ z.property hn)
  filter_upwards [gap,b.op.eventually_mem hw] with v hv hd
  by_contra! h
  have ht := hv (⟨m v,hm v hd⟩ : K) h
  change ⟪v,m v⟫ - f (m v) < ⟪v,m w⟫ - f (m w) at ht
  by_cases he : m w = m v
  · rw [he] at ht
    exact lt_irrefl _ ht
  exact ht.not_ge (hu v hd _ (hm w hw) he).le

omit [FiniteDimensional ℝ E] in
lemma tangent {w z : E} (hw : w ∈ D) (hz : z ∈ D) :
    val f m w + ⟪m w,z-w⟫ ≤ val f m z := by
  obtain ⟨K,_,_,hm,hu⟩ := b.compact
  unfold val
  rw [real_inner_comm (z-w),inner_sub_left]
  by_cases he : m w = m z
  · rw [he]; linarith
  linarith [hu z hz _ (hm w hw) he]

omit [FiniteDimensional ℝ E] in
theorem gradient [CompleteSpace E] {w : E} (hw : w ∈ D) : HasGradientAt (val f m) (m w) w := by
  rw [hasGradientAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε he
  have lim : Tendsto (fun h => w + h) (𝓝 (0:E)) (𝓝 w) := by
    have c : Continuous (fun h => w+h) := continuous_const.add continuous_id
    simpa only [add_zero] using c.tendsto 0
  have c := b.continuous.continuousAt (b.op.mem_nhds hw)
  filter_upwards [lim.eventually (b.op.eventually_mem hw),
    lim.eventually (Metric.tendsto_nhds.mp c ε he)] with h hz hs
  have h₁ := b.tangent hw hz
  have h₂ := b.tangent hz hw
  rw [add_sub_cancel_left] at h₁
  rw [show w - (w+h) = -h by abel,inner_neg_right] at h₂
  rw [dist_eq_norm] at hs
  rw [InnerProductSpace.toDual_apply_apply,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm (m (w+h)-m w) h)
  rw [inner_sub_left] at hh
  exact (show val f m (w+h) - val f m w - ⟪m w,h⟫ ≤ ‖m (w+h)-m w‖ * ‖h‖ by linarith).trans
    (mul_le_mul_of_nonneg_right hs.le (norm_nonneg _))

end Dual
end EDim
