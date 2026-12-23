import LocalDual

/-! # Testing a continuous field of flat directions

An atlas with directions transverse to the second factor has at most one
lift of a given first coordinate. Its lifts are continuous by compactifying
the possible errors, and have dual tests at every uniquely priced point.
-/
noncomputable section
open Set Module Filter Metric
open scoped Topology Classical RealInnerProductSpace
namespace EDim

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def offset (c : Y) (j : X →ₗ[ℝ] Y) : X →ᵃ[ℝ] Y :=
  ⟨fun x => c+j x,j,fun v x => by simp only [vadd_eq_add,map_add]; abel⟩

variable {E S : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] {V : Set E} {U : Set S} {A : Type*}
    {J : S × E → A} {k : ℕ} {a : E → E} {d : S}
    [FiniteDimensional ℝ S] [FiniteDimensional ℝ E]

namespace Atlas
variable (s : Atlas (U ×ˢ V) J k)

/-- Normalize the lift error to a unit vector. When the error exceeds ε the
normalizing scalar lies in a compact interval, including the limit zero. -/
lemma continuous_lift (uo : IsOpen U) (vo : IsOpen V) (h0 : (0:S) ∈ U)
    (vert : ∀ x ∈ V, ∀ v, (0,v) ∈ s.K (0,x) → v = 0)
    (lift : ∀ x ∈ V, (d,a x) ∈ s.K (0,x)) : ContinuousOn a V := by
  let := FiniteDimensional.proper_real E
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have bad : ∀ᶠ y in 𝓝 x, ∀ z ∈ Icc 0 (1/ε) ×ˢ sphere (0:E) 1,
      (z.1 • d, z.2 + z.1 • a x) ∉ s.K (0,y) := by
    apply uniform_near (isCompact_Icc.prod (isCompact_sphere _ _))
    rintro ⟨t,v⟩ ⟨_,hv⟩
    have ne : (t • d,v + t • a x) ∉ s.K (0,x) := by
      intro h
      have h' := (s.K (0,x)).sub_mem h ((s.K (0,x)).smul_mem t (lift x hx))
      rw [Prod.smul_mk,Prod.mk_sub_mk,sub_self,add_sub_cancel_right] at h'
      simp [vert x hx v h'] at hv
    let L (p : E × ℝ × E) := (((0:S),p.1),(p.2.1 • d,p.2.2 + p.2.1 • a x))
    have c : Continuous L := by unfold L; fun_prop
    have mem : L (x,t,v) ∈ {p | p.1 ∈ U ×ˢ V ∧ p.2 ∉ s.K p.1} := ⟨⟨h0,hx⟩,ne⟩
    exact (c.continuousAt.eventually ((s.open_gap (uo.prod vo)).eventually_mem mem)).mono
      (fun _ h => h.2)
  filter_upwards [bad,vo.eventually_mem hx] with y hy h
  rw [dist_eq_norm]
  by_contra! hl
  let t := 1 / ‖a y-a x‖
  have hp := he.trans_le hl
  have ht : 0 < t := by unfold t; positivity
  have hs : t • (a y-a x) ∈ sphere (0:E) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact div_mul_cancel₀ _ hp.ne'
  have hn := hy (t,t • (a y-a x)) ⟨⟨ht.le,one_div_le_one_div_of_le he hl⟩,hs⟩
  apply hn
  simp only [smul_sub,sub_add_cancel,← Prod.smul_mk]
  exact (s.K _).smul_mem t (lift _ h)

variable [CompleteSpace E]

/-- Translate a support to the origin, tilt out its price, and use the two
partial dual potentials. -/
theorem testable_lift (uo : IsOpen U) (uc : Convex ℝ U) (vo : IsOpen V) (vc : Convex ℝ V)
    (h0 : (0:S) ∈ U) (vert : ∀ x ∈ V, ∀ v, (0,v) ∈ s.K (0,x) → v = 0)
    (lift : ∀ x ∈ V, (d,a x) ∈ s.K (0,x)) : Testable V a := by
  let g (x : E) := s.f (0,x)
  have cg : ConvexOn ℝ V g := (s.cv.comp_affineMap (LinearMap.inr ℝ S E).toAffineMap).subset
    (fun _ h => ⟨h0,h⟩) vc
  refine ⟨vo,s.continuous_lift uo vo h0 vert lift,fun y hy => (frequent_price vo cg hy).mono ?_⟩
  rintro x ⟨hx,p,hp,hu⟩
  let W := {z | x+z ∈ V}
  have wo : IsOpen W := vo.preimage (continuous_const.add continuous_id)
  have wc : Convex ℝ W := vc.affine_preimage (offset x LinearMap.id)
  have wz : (0:E) ∈ W := by simpa [W] using hx
  let j : S × E →ᵃ[ℝ] S × E := offset (0,x) LinearMap.id
  have sub : MapsTo j (U ×ˢ W) (U ×ˢ V) := fun z hz => ⟨by simpa [j,offset] using hz.1,hz.2⟩
  let t := shift (s.pull j sub (uc.prod wc) (H := J ∘ j) (fun _ _ _ _ h => h)) (innerSL ℝ p)
  have eval (z : E) : t.f (0,z) = g (x+z) - ⟪p,z⟫ := by
    change s.f ((0:S)+0,x+z) - ⟪p,z⟫ = s.f (0,x+z) - ⟪p,z⟫
    rw [add_zero]
  have gap (z : E) (hz : z ∈ W) (hne : z ≠ 0) : t.f (0,0) < t.f (0,z) := by
    rw [eval,eval,add_zero,inner_zero_right,sub_zero,lt_sub_iff_add_lt]
    have h := hp (x+z) hz
    rw [add_sub_cancel_left] at h
    refine h.lt_of_ne fun he => hne (vert x hx z ?_)
    have hf : Flat g x (x+z) := tied_flat cg hx hz (p := (innerSL ℝ p).toLinearMap) hp
      (by rw [add_sub_cancel_left]; exact he)
    let i := (LinearMap.inr ℝ S E).toAffineMap
    have h' : Flat s.f (i x) (i (x+z)) := by
      unfold Flat
      rw [← i.map_midpoint]
      exact hf
    have hk := (s.cell (0,x) ⟨h0,hx⟩ (0,x+z) ⟨h0,hz⟩).mp h'
    change (0,x+z) - (0,x) ∈ s.K (0,x) at hk
    simpa using hk
  have one (w : E) (hw : Bids W (fun z => t.f (0,z)) 0 w) : w = 0 := by
    have hb : Bids V g x (p+w) := by
      intro z hz
      have h := hw (z-x) (by change x+(z-x) ∈ V; rwa [add_sub_cancel])
      simp only [eval,add_zero,sub_zero,inner_zero_right,add_sub_cancel] at h
      rw [inner_add_left]; linarith
    exact add_left_cancel ((hu _ hb).trans (add_zero p).symm)
  have hh (z : E) (hz : z ∈ W) : (d,a (x+z)) ∈ t.K (0,z) := by
    change (d,a (x+z)) ∈ s.K ((0:S)+0,x+z)
    rw [add_zero]; exact lift _ hz
  exact (centered_probe (a := fun z => a (x+z)) t uo wo wc h0 wz gap one hh).elim
    (fun b => b.translate)

end Atlas
end EDim
