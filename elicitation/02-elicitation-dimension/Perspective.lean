import Polynomial

/-! # Perspective invariance

Adding a common positive denominator is free. Multiplying an expected score
and each identification equation by it makes them affine again. Slicing at
a fixed denominator shows exact equality on germs for arbitrary targets.
-/
noncomputable section
open Set Module Filter Metric
open scoped Topology Classical
namespace EDim

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A ι : Type*}
    {G : X → A} {U : Set X} {V : Set (ℝ × X)} {k : ℕ}

def normalize (x : ℝ × X) := x.1⁻¹ • x.2

def homogeneous (a : X →ₗ[ℝ] Y) (b : Y) : ℝ × X →ₗ[ℝ] Y :=
  (LinearMap.toSpanSingleton ℝ Y b).coprod a

lemma homogeneous_eval (a : X →ₗ[ℝ] Y) (b : Y) (x : ℝ × X) (hx : 0 < x.1) :
    homogeneous a b x = x.1 • (a (normalize x) + b) := by
  rw [homogeneous,normalize,LinearMap.coprod_apply,LinearMap.toSpanSingleton_apply,
    map_smul,smul_add,smul_inv_smul₀ hx.ne',add_comm]

/-- The lifted score and lifted equations are both linear in the enlarged chart. -/
theorem Feasible.perspective (h : Feasible U G k) (pos : ∀ x ∈ V, 0 < x.1)
    (sub : MapsTo normalize V U) : Feasible V (G ∘ normalize) k := by
  obtain ⟨s⟩ := h
  refine ⟨⟨s.report ∘ normalize,fun r => homogeneous (s.a r) (s.b r),0,
    fun r => homogeneous (s.V r) (s.c r),0,?_,?_,fun x hx y hy => s.link _ (sub hx) _ (sub hy)⟩⟩
  · intro x hx y hy he
    rw [Pi.zero_apply,Pi.zero_apply,add_zero,add_zero,homogeneous_eval _ _ _ (pos _ hx),
      homogeneous_eval _ _ _ (pos _ hx)]
    exact mul_lt_mul_of_pos_left (s.truth _ (sub hx) _ (sub hy) he) (pos x hx)
  · intro x hx y hy
    rw [Pi.zero_apply,add_zero,homogeneous_eval _ _ _ (pos _ hy),
      smul_eq_zero_iff_right (pos _ hy).ne']
    exact s.identify _ (sub hx) _ (sub hy)

variable [FiniteDimensional ℝ X]

/-- Perspective invariance of germ complexity for an arbitrary property. -/
theorem normalize_germ (G : X → A) {p : ℝ × X} (hp : 0 < p.1) :
    germ (G ∘ normalize) p = germ G (normalize p) := by
  apply le_antisymm
  · obtain ⟨W,hw,wo,_,h⟩ := germ_works G (normalize p)
    have hn : ContinuousAt normalize p := (continuousAt_fst.inv₀ hp.ne').smul continuousAt_snd
    have ep : ∀ᶠ x in 𝓝 p, 0 < x.1 := continuousAt_const.eventually_lt continuousAt_fst hp
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (ep.and (hn.eventually (wo.eventually_mem hw)))
    exact Local.bound ⟨ball p r,mem_ball_self hr,isOpen_ball,convex_ball _ _,
      h.perspective (fun _ hx => (sub hx).1) (fun _ hx => (sub hx).2)⟩
  · obtain ⟨T,ht,to',tc,⟨s⟩⟩ := germ_works (G ∘ normalize) p
    let j := (AffineMap.const ℝ X p.1).prod ((p.1 • LinearMap.id : X →ₗ[ℝ] X).toAffineMap)
    have right (x : X) : normalize (j x) = x := inv_smul_smul₀ hp.ne' x
    have left : j (normalize p) = p := Prod.ext rfl (smul_inv_smul₀ hp.ne' p.2)
    have ho := to'.preimage j.continuous_of_finiteDimensional
    have hc := tc.affine_preimage j
    have hx : normalize p ∈ j ⁻¹' T := by change j (normalize p) ∈ T; rwa [left]
    let t := (s.atlas tc).pull j (mapsTo_preimage _ _) hc (H := G) fun x _ y _ h => by
      simpa only [Function.comp_apply,right] using h
    exact Local.bound ⟨_,hx,ho,hc,t.realize ho⟩

/-- A property with full complexity on every germ retains its cost on
arbitrary open convex perspective charts in the positive half-space. -/
theorem normalize_cost (ho : IsOpen V) (hc : Convex ℝ V) (hn : V.Nonempty)
    (pos : ∀ x ∈ V, 0 < x.1) (sub : MapsTo normalize V U)
    (tight : ∀ x ∈ U, germ G x = cost U G) : cost V (G ∘ normalize) = cost U G := by
  obtain ⟨x,hx⟩ := hn
  exact le_antisymm ((cost_works _ _).perspective pos sub).bound
    (((normalize_germ G (pos x hx)).trans (tight _ (sub hx))).symm.trans_le
      (germ_le_cost ho hc hx))

/-- Arbitrary polynomials in ratios with a shared positive denominator. -/
theorem projective_cost {P : X → ι → ℝ} (ho : IsOpen V) (hc : Convex ℝ V) (hn : V.Nonempty)
    (pos : ∀ x ∈ V, 0 < x.1) (hp : ∀ i, Algebraic X fun x => P x i) :
    cost V (P ∘ normalize) = finrank ℝ (rows univ P) := by
  have he := polynomial_cost isOpen_univ convex_univ univ_nonempty (subset_univ _) hp
  exact (normalize_cost ho hc hn pos (mapsTo_univ _ _) fun x _ =>
    (polynomial_germ hp x).trans he.symm).trans he

/-- The extreme case of the flat bound: a single point with no constant
line through it forces full dimension. -/
theorem full_at (ho : IsOpen U) (hc : Convex ℝ U) {x : X} (hx : x ∈ U)
    (line : ∀ d, (∀ᶠ t : ℝ in 𝓝 0, G x = G (x+t • d)) → d = 0) :
    cost U G = finrank ℝ X := by
  obtain ⟨s⟩ := (feasible_iff ho hc).mp (cost_works U G)
  have bot : s.K x = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    apply line
    filter_upwards [along ho hx v] with t ht
    apply s.refines x hx _ ht ((s.cell _ hx _ ht).mpr _)
    rw [add_sub_cancel_left]; exact (s.K _).smul_mem _ hv
  have h := s.size x hx
  rw [bot,finrank_bot,add_zero] at h
  exact le_antisymm (full _ _).bound h

lemma id_cost (ho : IsOpen U) (hc : Convex ℝ U) (hn : U.Nonempty) : cost U id = finrank ℝ X := by
  obtain ⟨x,hx⟩ := hn
  refine full_at ho hc hx fun v h => ?_
  obtain ⟨t,ht,he⟩ := h.exists_gt
  have hz : t • v = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
  exact (smul_eq_zero_iff_right ht.ne').mp hz

/-- Vector ratios, including the scalar quantile example. -/
theorem ratio_cost (ho : IsOpen V) (hc : Convex ℝ V) (hn : V.Nonempty)
    (pos : ∀ x ∈ V, 0 < x.1) : cost V normalize = finrank ℝ X := by
  have he := id_cost (X := X) isOpen_univ convex_univ univ_nonempty
  have hg (x : X) : germ id x = finrank ℝ X :=
    germ_of_cost isOpen_univ convex_univ (mem_univ x) fun _ _ o c h => id_cost o c ⟨_,h⟩
  exact (normalize_cost ho hc hn pos (mapsTo_univ _ _) fun x _ =>
    (hg x).trans he.symm).trans he

end EDim
