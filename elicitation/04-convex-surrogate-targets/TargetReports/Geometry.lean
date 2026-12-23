import ConvexReports.Rewards

/-! A statistic of dimension n−1 recovers the entire law. For the converse,
look along lines through an interior law. We need incompatible decisions at
two points on each line; neither point has to be the center. -/

noncomputable section
open Set Module Filter Topology
open scoped Classical
namespace ConvexReports.Targets

variable {Y I A E F : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {P : I → Vector Y} {Γ : I → Set A}

abbrev Law (Y : Type*) [Fintype Y] := Rewards.Simplex Y
abbrev obs (p : Law Y) := p.val

/-- Transport one loss, including its calibration gap, to a new linear chart. -/
theorem transport (h : BothVia P Γ E) (e : F ≃ₗ[ℝ] E) : BothVia P Γ F := by
  obtain ⟨L,ψ,hc,he,hg⟩ := h
  have eq (i : I) (u : F) : risk (fun y => L y ∘ e) (P i) u = risk L (P i) (e u) := rfl
  refine ⟨fun y => L y ∘ e, ψ ∘ e,fun y => ⟨convex_univ,?_⟩,fun i => ?_,fun i => ?_⟩
  · intro x _ z _ a b ha hb hab
    simp only [Function.comp_apply,map_add,map_smul]
    exact (hc y).2 (mem_univ _) (mem_univ _) ha hb hab
  · obtain ⟨⟨x,hx⟩,hi⟩ := he i
    refine ⟨⟨e.symm x,fun z => ?_⟩,fun z hz => hi _ fun w => ?_⟩
    · rw [eq,eq,e.apply_symm_apply]; exact hx _
    · simpa only [eq,e.apply_symm_apply] using hz (e.symm w)
  obtain ⟨⟨r,hr⟩,x,ε,hε,hx⟩ := hg i
  refine ⟨⟨r,?_⟩,e.symm x,ε,hε,fun w hw => ?_⟩
  · rintro _ ⟨z,rfl⟩; exact hr (mem_range_self (e z))
  · rw [eq,eq,e.apply_symm_apply]; exact hx (e w) hw

theorem zero (a : A) (h : ∀ i, a ∈ Γ i) : BothVia P Γ (Coord 0) := by
  refine both_of_excess (fun _ => a) (fun _ => 0) (L := fun _ _ => 0)
    (fun _ => convexOn_const _ convex_univ) (fun _ _ => le_rfl) ?_
  exact fun i => ⟨1,one_pos,fun _ _ => h i⟩

/-- Centering splits the fixed-mass affine hyperplane. -/
theorem reconstruction [Nonempty Y] :
    ∃ (f : Vector Y →ₗ[ℝ] Coord (Fintype.card Y - 1)) (g : Coord (Fintype.card Y - 1) → Vector Y),
      Continuous g ∧ ∀ p : Vector Y, ∑ y, p y = 1 → g (f p) = p := by
  let a : Vector Y := Pi.single (Classical.arbitrary Y) 1
  have ha : Bands.total Y a = 1 := by simp [a,Bands.total_apply]
  let T := Bands.total Y
  let M : Vector Y →ₗ[ℝ] Vector Y := LinearMap.id - T.smulRight a
  have hM (p) : M p ∈ T.ker := by
    rw [LinearMap.mem_ker]
    have ha' : T a = 1 := ha
    simp [M,ha']
  let e := LinearEquiv.ofFinrankEq T.ker (Coord (Fintype.card Y - 1))
    (Bands.dim.trans (dim_coord _).symm)
  let B := T.ker.subtype.comp e.symm.toLinearMap
  refine ⟨e.toLinearMap.comp (M.codRestrict T.ker hM),fun z => B z + a,
    B.continuous_of_finiteDimensional.add continuous_const, fun p hp => ?_⟩
  have he : T p = 1 := (Bands.total_apply p).trans hp
  simp [B,M,he]

/-- Every continuous finite score rule can use the same n−1 measurements. -/
theorem full_upper [Nonempty Y] [Fintype A] [Nonempty A] (z : Vector Y → A → ℝ)
    (hc : ∀ a, Continuous (fun p => z p a)) :
    BothVia obs (fun p : Law Y => winners (z p.val)) (Coord (Fintype.card Y - 1)) := by
  obtain ⟨f,g,hg,hf⟩ := reconstruction (Y := Y)
  let k (j) := (LinearMap.proj j).comp f
  refine reward_upper one_pos (fun i => i.property.2) k (fun r => z (g r))
    (fun a => (hc a).comp hg) (fun p => ?_)
  change winners (z (g (f p.val))) ⊆ _
  rw [hf p.val p.property.2]

/-- Test all tangent lines, with independent step sizes. -/
theorem full_lower [Nonempty Y] [FiniteDimensional ℝ E] {p : Vector Y}
    {G : Vector Y → Set A} (hp : ∀ y, 0 < p y) (ht : ∑ y, p y = 1)
    (hr : ∀ x : Vector Y, x ≠ 0 → ∑ y, x y = 0 → ∃ t s : ℝ, 0 < t ∧ 0 < s ∧
      (∀ y, 0 < (p + t • x) y) ∧ (∀ y, 0 < (p - s • x) y) ∧
      Disjoint (G (p + t • x)) (G (p - s • x)))
    (h : Via obs (fun i : Law Y => G i.val) E) : Fintype.card Y - 1 ≤ finrank ℝ E := by
  let J := {q : Law Y // ∀ y, 0 < q.val y}
  let a (i : J) := i.val.val
  have H : Radial a (fun i => G (a i)) p (Bands.total Y).ker.subtype := by
    refine ⟨hp,fun i => i.property,fun x hx => ?_⟩
    have hz := (Bands.total_apply x.val).symm.trans x.property
    obtain ⟨t,s,ht',hs,hi,hj,hd⟩ := hr x.val (fun he => hx (Subtype.ext he)) hz
    refine ⟨⟨⟨_,fun y => (hi y).le,?_⟩,hi⟩,⟨⟨_,fun y => (hj y).le,?_⟩,hj⟩,t,s,ht',hs,rfl,rfl,hd⟩
    · simp [Finset.sum_add_distrib,← Finset.mul_sum,ht,hz]
    · simp [Finset.sum_sub_distrib,← Finset.mul_sum,ht,hz]
  rw [← Bands.dim (Y := Y)]
  exact H.rank (h.restrict fun i : J => i.val)

/-- At a tied face, uniqueness of the zero first variation suffices. -/
theorem exposed [Nonempty Y] [Fintype A] [Nonempty A]
    (B : A → Vector Y →ₗ[ℝ] ℝ) {p : Vector Y} (hp : ∀ y, 0 < p y) (ht : ∑ y, p y = 1)
    (hsep : ∀ x : Vector Y, ∑ y, x y = 0 →
      (∀ i ∈ Rewards.optimal B p, ∀ j ∈ Rewards.optimal B p, B i x = B j x) → x = 0) :
    Exact obs (fun i : Law Y => Rewards.optimal B i.val) (Fintype.card Y - 1) := by
  refine ⟨full_upper (fun v a => B a v) (fun a => (B a).continuous_of_finiteDimensional),
    fun k h => ?_⟩
  rw [← dim_coord k]
  apply full_lower (G := Rewards.optimal B) hp ht _ h
  intro x hx hz
  have hs : ∀ᶠ t : ℝ in 𝓝 0, ∀ y, 0 < p y + t*x y ∧ 0 < p y - t*x y := by
    refine eventually_all.mpr fun y => ?_
    have hc : Continuous (fun t : ℝ => p y + t*x y) := by fun_prop
    have hd : Continuous (fun t : ℝ => p y - t*x y) := by fun_prop
    apply Filter.Eventually.and
    · exact (isOpen_lt continuous_const hc).mem_nhds (by simpa using hp y)
    · exact (isOpen_lt continuous_const hd).mem_nhds (by simpa using hp y)
  have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',he⟩ := (ht₀.and (hs.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,t,ht',ht',fun y => (he y).1,fun y => (he y).2,disjoint_left.mpr fun a ha hb => hx ?_⟩
  have eq (i : A) (hi : i ∈ Rewards.optimal B p) : B i x = B a x := by
    have hu := ha i
    have hv := hb i
    simp only [map_add,map_sub,map_smul,smul_eq_mul] at hu hv
    exact mul_left_cancel₀ ht'.ne' (show t*B i x = t*B a x by linarith [hi a])
  exact hsep x hz (fun i hi j hj => (eq i hi).trans (eq j hj).symm)

end ConvexReports.Targets
