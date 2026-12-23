import Geometry

/-! # Identifiable elicitation dimension of polynomial maps

The answer is the dimension spanned by the scalar differentials over the
chart, equivalently over the entire ambient space. The lower bound requires
that the polynomial map is frozen on every constant line of the target.
The matching upper bound requires that the map determines the target.
-/
noncomputable section
open Set Module Filter
open scoped Topology Classical
namespace EDim

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A B ι : Type*}
    {G : X → A} {P : X → ι → ℝ} {U V : Set X} {k : ℕ}

/-- All row covectors of the Jacobian at all points in `V`. -/
def rows (V : Set X) (P : X → ι → ℝ) : Submodule ℝ (Module.Dual ℝ X) :=
  Submodule.span ℝ {l | ∃ x ∈ V, ∃ i, l = (fderiv ℝ (fun z => P z i) x).toLinearMap}

/-- Recovering `P` from the endpoints of a constant line is weaker than
recovering `P` from the target value at an arbitrary individual point. -/
def Locks (U : Set X) (G : X → A) (P : X → ι → ℝ) :=
  ∀ x ∈ U, ∀ y ∈ U, (∀ t : ℝ, x+t • (y-x) ∈ U → G x = G (x+t • (y-x))) → P x = P y

lemma locks_self (U : Set X) (P : X → ι → ℝ) : Locks U P P := by
  intro x _ y hy h
  simpa using h 1 (by simpa using hy)

variable [FiniteDimensional ℝ X]

lemma Algebraic.differentiable {f : X → ℝ} (hf : Algebraic X f) : Differentiable ℝ f := by
  induction hf with
  | const => exact differentiable_const _
  | add _ _ p q => exact p.add q
  | times _ l c p => exact p.mul (l.toContinuousLinearMap.differentiable.add (differentiable_const c))

omit [FiniteDimensional ℝ X] in
/-- Locked polynomials are constant on every equality segment. This persists
when the atlas is restricted to a smaller ball, even for a global lock. -/
lemma Atlas.locked (s : Atlas U G k) (lock : Locks U G P) :
    ∀ x ∈ U, ∀ y ∈ U, Flat s.f x y → P x = P y := by
  intro x hx y hy h
  apply lock x hx y hy
  intro t ht
  apply s.refines x hx _ ht ((s.cell _ hx _ ht).mpr _)
  rw [add_sub_cancel_left]
  exact (s.K x).smul_mem t ((s.cell _ hx _ hy).mp h)

/-- Every differential of every locked polynomial vanishes on each thinnest
flat. The base point of the differential ranges over the entire space. -/
theorem Atlas.thin_rows (s : Atlas U G k) (ho : IsOpen U) {c : X} (hc : c ∈ U)
    (thin : ∀ x ∈ U, finrank ℝ (s.K c) ≤ finrank ℝ (s.K x))
    (hp : ∀ i, Algebraic X fun x => P x i)
    (link : ∀ x ∈ U, ∀ y ∈ U, Flat s.f x y → P x = P y) (V : Set X) :
    s.K c ≤ (rows V P).dualCoannihilator := by
  apply Submodule.le_dualAnnihilator_iff_le_dualCoannihilator.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨x,_,i,rfl⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro v hv
  have hcst (t : ℝ) : P (x+t • v) i = P x i :=
    s.rigidity ho hc thin (hp i) (fun a ha b hb e => congrFun (link a ha b hb e) i)
      _ ((s.K c).smul_mem t hv) x
  have h0 : HasLineDerivAt ℝ (fun z => P z i) 0 x v :=
    (hasDerivAt_const (0:ℝ) (P x i)).congr_of_eventuallyEq (Eventually.of_forall hcst)
  exact (((hp i).differentiable x).hasFDerivAt.hasLineDerivAt v).unique h0

theorem Atlas.row_bound (s : Atlas U G k) (ho : IsOpen U) (hn : U.Nonempty)
    (hp : ∀ i, Algebraic X fun x => P x i) (lock : Locks U G P) (V : Set X) :
    finrank ℝ (rows V P) ≤ k := by
  obtain ⟨W,sub,_,⟨c,hc⟩,hmin⟩ := s.thin_patch ho hn
  have h := Submodule.finrank_mono (s.thin_rows ho (sub hc) (hmin _ hc) hp (s.locked lock) V)
  have h' := Subspace.finrank_add_finrank_dualCoannihilator_eq (rows V P)
  have h'' := s.size _ (sub hc)
  omega

/-- In a rank-optimal atlas the common kernel lies in *every* flat. Equality
holds throughout some open subpatch of every open set, even when flat
dimensions jump at exceptional points. -/
theorem Atlas.optimal_kernel (s : Atlas U G k) (ho : IsOpen U)
    (hp : ∀ i, Algebraic X fun x => P x i) (lock : Locks U G P)
    (tight : k ≤ finrank ℝ (rows V P)) :
    (∀ x ∈ U, (rows V P).dualCoannihilator ≤ s.K x) ∧
    (∀ W ⊆ U, IsOpen W → W.Nonempty → ∃ B ⊆ W, IsOpen B ∧ B.Nonempty ∧
      ∀ x ∈ B, s.K x = (rows V P).dualCoannihilator) := by
  let N := (rows V P).dualCoannihilator
  have patch (W : Set X) (sub : W ⊆ U) (wo : IsOpen W) (wn : W.Nonempty) :
      ∃ B ⊆ W, IsOpen B ∧ B.Nonempty ∧ ∀ x ∈ B, s.K x = N := by
    obtain ⟨a,ha⟩ := wn
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp wo a ha
    let t := s.restrict (hb.trans sub) (convex_ball a r)
    obtain ⟨B,bs,bo,bn,thin⟩ := t.thin_patch Metric.isOpen_ball ⟨a,Metric.mem_ball_self hr⟩
    refine ⟨B,bs.trans hb,bo,bn,?_⟩
    intro x hx
    have incl := t.thin_rows Metric.isOpen_ball (bs hx) (thin x hx) hp
      (fun _ hy _ hz e => s.locked lock _ (sub (hb hy)) _ (sub (hb hz)) e) V
    apply Submodule.eq_of_le_of_finrank_le incl
    change finrank ℝ N ≤ finrank ℝ (s.K x)
    have h := s.size x (sub (hb (bs hx)))
    have h' : finrank ℝ (rows V P) + finrank ℝ N = finrank ℝ X :=
      Subspace.finrank_add_finrank_dualCoannihilator_eq _
    omega
  refine ⟨?_,patch⟩
  intro x hx v hv
  by_contra h
  let W := {y | y ∈ U ∧ v ∉ s.K y}
  have wo : IsOpen W := (s.open_gap ho).preimage (continuous_id.prodMk (continuous_const (y := v)))
  obtain ⟨B,bs,_,⟨y,hy⟩,eq⟩ := patch W (fun _ e => e.1) wo ⟨x,hx,h⟩
  exact (bs hy).2 ((eq y hy).symm ▸ (show v ∈ N from hv))

/-- Every report at the exact polynomial budget factors through the same
linear quotient, with no regularity hypothesis on its labels. -/
theorem Scheme.optimal_factors (s : Scheme U G k) (ho : IsOpen U) (hc : Convex ℝ U)
    (hp : ∀ i, Algebraic X fun x => P x i) (lock : Locks U G P)
    (tight : k ≤ finrank ℝ (rows V P)) {x y : X} (hx : x ∈ U) (hy : y ∈ U)
    (h : y-x ∈ (rows V P).dualCoannihilator) : s.report x = s.report y := by
  let t := s.atlas hc
  apply (s.equal_iff hc hx hy).mp
  apply (t.cell x hx y hy).mpr
  exact (t.optimal_kernel ho hp lock tight).1 _ hx h

/-- Observe a basis of the row span. This upper bound applies to arbitrary
maps differentiable on the chart. -/
theorem row_upper (ho : IsOpen U) (hc : Convex ℝ U) (sub : U ⊆ V)
    (hp : ∀ i, ∀ x ∈ U, DifferentiableAt ℝ (fun z => P z i) x)
    (recover : ∀ x ∈ U, ∀ y ∈ U, P x = P y → G x = G y) :
    Feasible U G (finrank ℝ (rows V P)) := by
  let D := (rows V P).dualCoannihilator
  have eq : finrank ℝ (rows V P) = finrank ℝ X - finrank ℝ D := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (rows V P)
    unfold D; omega
  rw [eq]
  apply quotient_upper
  intro x hx y hy hv
  apply recover x hx y hy
  funext i
  let j : ℝ →ᵃ[ℝ] X := offset x (LinearMap.toSpanSingleton ℝ X (y-x))
  let C := j ⁻¹' U
  have co : IsOpen C := ho.preimage j.continuous_of_finiteDimensional
  have cc : Convex ℝ C := hc.affine_preimage j
  have j0 : j 0 = x := by change x+(0:ℝ) • (y-x) = x; simp
  have j1 : j 1 = y := by change x+(1:ℝ) • (y-x) = y; simp
  have h0 : (0:ℝ) ∈ C := by change j 0 ∈ U; rwa [j0]
  have h1 : (1:ℝ) ∈ C := by change j 1 ∈ U; rwa [j1]
  have dj (t : ℝ) : HasDerivAt j (y-x) t := by
    have h := ((hasDerivAt_id' t).smul_const (y-x)).const_add x
    rw [one_smul] at h
    exact h
  have df (t : ℝ) (ht : t ∈ C) : HasDerivAt (fun u => P (j u) i) 0 t := by
    have he : fderiv ℝ (fun z => P z i) (j t) (y-x) = 0 :=
      (Submodule.mem_dualCoannihilator _).mp hv _
        (Submodule.subset_span ⟨j t,sub ht,i,rfl⟩)
    exact he ▸ (hp i _ ht).hasFDerivAt.comp_hasDerivAt t (dj t)
  have h := co.is_const_of_deriv_eq_zero cc.isPreconnected
    (fun t ht => (df t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (df t ht).deriv) h0 h1
  simpa only [j0,j1] using h

/-- Matching bounds from a polynomial family determining the answer and
constant on each constant line of the answer. -/
theorem locked_cost (ho : IsOpen U) (hc : Convex ℝ U) (hn : U.Nonempty) (sub : U ⊆ V)
    (hp : ∀ i, Algebraic X fun x => P x i) (lock : Locks U G P)
    (recover : ∀ x ∈ U, ∀ y ∈ U, P x = P y → G x = G y) :
    cost U G = finrank ℝ (rows V P) := by
  obtain ⟨s⟩ := (feasible_iff ho hc).mp (cost_works U G)
  exact le_antisymm (row_upper ho hc sub (fun i x _ => (hp i).differentiable x) recover).bound
    (s.row_bound ho hn hp lock V)

/-- **Polynomial dimension theorem.** One may take `V = U` or `V = univ`. -/
theorem polynomial_cost (ho : IsOpen U) (hc : Convex ℝ U) (hn : U.Nonempty)
    (sub : U ⊆ V) (hp : ∀ i, Algebraic X fun x => P x i) :
    cost U P = finrank ℝ (rows V P) :=
  locked_cost ho hc hn sub hp (locks_self _ _) (fun _ _ _ _ h => h)

theorem polynomial_germ (hp : ∀ i, Algebraic X fun x => P x i) (x : X) :
    germ P x = finrank ℝ (rows univ P) :=
  germ_of_cost isOpen_univ convex_univ (mem_univ x) fun _ sub ho hc hx =>
    polynomial_cost ho hc ⟨_,hx⟩ sub hp

/-- No cross-component sharing, even against an arbitrary target. -/
theorem polynomial_pair [FiniteDimensional ℝ Y] {T : Set Y}
    (ho : IsOpen U) (hc : Convex ℝ U) (hn : U.Nonempty) (hp : ∀ i, Algebraic X fun x => P x i)
    (to' : IsOpen T) (tc : Convex ℝ T) (tn : T.Nonempty) (H : Y → B) :
    cost (U ×ˢ T) (pair P H) = finrank ℝ (rows univ P) + cost T H := by
  obtain ⟨x,hx⟩ := hn
  have eq := polynomial_cost ho hc ⟨x,hx⟩ (subset_univ _) hp
  rw [cost_pair ho hc to' tc tn hx ((polynomial_germ hp x).trans eq.symm),eq]

end EDim
