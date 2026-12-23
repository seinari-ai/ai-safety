import BrouwerBall

/-! # Continuous secants and shrinking a neighborhood uniformly over a compact set -/

noncomputable section
open Set Module Filter Metric MeasureTheory
open scoped Topology Classical RealInnerProductSpace
namespace EDim

/-- The parameter may vary uniformly for all points of the compact set. -/
lemma uniform_near {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {K : Set B} (hk : IsCompact K) {a : A} {P : A → B → Prop}
    (h : ∀ b ∈ K, ∀ᶠ z : A × B in 𝓝 (a,b), P z.1 z.2) :
    ∀ᶠ u in 𝓝 a, ∀ b ∈ K, P u b := by
  let D := {z : A × B | P z.1 z.2}
  have sub : {a} ×ˢ K ⊆ interior D := by
    rintro ⟨c,b⟩ ⟨(he : c = a),hb⟩
    subst c
    exact mem_interior_iff_mem_nhds.mpr (h b hb)
  obtain ⟨U,V,hu,_,ha,hv,huv⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior sub
  filter_upwards [hu.mem_nhds (ha (mem_singleton _))] with u h b hb
  change (u,b) ∈ D
  exact interior_subset (huv (show (u,b) ∈ U ×ˢ V from ⟨h,hv hb⟩))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A continuous divided difference, evaluated by integrating the field on the chord. -/
def chord (a : E → E) (x y : E) := ∫ t in (0:ℝ)..1, a (x + t • (y - x))

omit [CompleteSpace E] in
lemma chord_cont {a : E → E} (ha : Continuous a) :
    Continuous fun z : E × E => chord a z.1 z.2 := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z : E × E => fun t : ℝ => a (z.1 + t • (z.2-z.1))) _ continuous_const
  exact ha.comp (continuous_fst.fst.add (continuous_snd.smul
    (continuous_fst.snd.sub continuous_fst.fst)))

@[simp] lemma chord_self {a : E → E} {x : E} : chord a x x = a x := by simp [chord]

lemma chord_eval {f : E → ℝ} {a : E → E} {X : Set E} (hc : Convex ℝ X)
    (ha : Continuous a) (hd : ∀ x ∈ X, HasGradientAt f (a x) x) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    f y - f x = ⟪chord a x y, y-x⟫ := by
  let d := y-x
  let p (t : ℝ) := x + t • d
  have cp : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  let L := innerSL ℝ d
  have he : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (f ∘ p) (L (a (p t))) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have ht' : HasDerivAt p d t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
    have hp : p t ∈ X := hc.add_smul_sub_mem hx hy ht
    apply ((hd (p t) hp).hasFDerivAt.comp_hasDerivAt t ht').congr_deriv
    rw [InnerProductSpace.toDual_apply_apply]
    exact real_inner_comm _ _
  have hi := L.intervalIntegral_comp_comm ((ha.comp cp).intervalIntegrable (μ := volume) 0 1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt he
    ((L.continuous.comp (ha.comp cp)).intervalIntegrable 0 1)
  have heq : L (chord a x y) = f (p 1) - f (p 0) := hi.symm.trans h
  rw [real_inner_comm]
  simpa only [p,one_smul,zero_smul,d,add_zero,add_sub_cancel,L,innerSL_apply_apply] using heq.symm

/-- On a closed ball the field can be extended continuously before taking secants. -/
lemma chord_local {f : E → ℝ} {a : E → E} {x : E} {r : ℝ} (hr : 0 < r)
    (ha : ContinuousOn a (closedBall x r))
    (hd : ∀ z ∈ closedBall x r, HasGradientAt f (a z) z) :
    ∃ A : E → E → E, Continuous (Function.uncurry A) ∧
      (∀ z ∈ closedBall x r, A z z = a z) ∧
      ∀ z ∈ closedBall x r, ∀ w ∈ closedBall x r, f w - f z = ⟪A z w,w-z⟫ := by
  have cc := ha.comp_continuous (clip_cont x hr) (clip_mem x hr)
  refine ⟨chord (a ∘ clip x r),chord_cont cc,fun z hz => ?_,fun z hz w hw => ?_⟩
  · rw [chord_self,Function.comp_apply,clip_eq hr hz]
  · apply chord_eval (convex_closedBall _ _) cc _ hz hw
    intro u hu
    rw [Function.comp_apply,clip_eq hr hu]
    exact hd u hu

end EDim
