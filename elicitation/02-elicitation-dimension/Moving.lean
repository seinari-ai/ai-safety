import Parallel

/-! # A rank rule for moving observations

An affine selector and a family of linear measurements of the remaining
coordinates have cost equal to the selector dimension plus the *joint* rank
of all measurement rows, provided the rows have the same joint span on each
open selector patch. A more general lower bound needs just a condition on
lines contained in a level set. It permits implicit recovery of the selector.
-/
noncomputable section
open Set Module Filter Metric
open scoped Topology Classical
namespace EDim

variable {E F D T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {A : Type*} {k : ℕ}

/-- A target fiber cannot contain a short line unless the selector is fixed
and the remaining displacement is killed by the observations there. -/
def LineBound (U : Set (E × F)) (G : E × F → A) (L : E → Submodule ℝ F) : Prop :=
  ∀ x ∈ U, ∀ v : E × F, (∀ᶠ t : ℝ in 𝓝 0, G x = G (x + t • v)) → v.1 = 0 ∧ v.2 ∈ L x.1

/-- The intersection of the kernels on a neighborhood, with the neighborhood
allowed to depend on the direction. -/
def localNull (L : E → Submodule ℝ F) (x : E) : Submodule ℝ F where
  carrier := {v | ∀ᶠ y in 𝓝 x, v ∈ L y}
  zero_mem' := Eventually.of_forall fun y => (L y).zero_mem
  add_mem' := by
    intro u v hu hv
    exact (hu.and hv).mono fun y h => (L y).add_mem h.1 h.2
  smul_mem' := by
    intro c v hv
    exact hv.mono fun y h => (L y).smul_mem c h

variable {U : Set (E × F)} {G : E × F → A} {L : E → Submodule ℝ F}

lemma LineBound.direction (h : LineBound U G L) (ho : IsOpen U) (s : Atlas U G k)
    {x : E × F} (hx : x ∈ U) {v : E × F} (hv : v ∈ s.K x) : v.1 = 0 ∧ v.2 ∈ L x.1 := by
  apply h _ hx
  filter_upwards [along ho hx v] with t ht
  apply s.refines x hx _ ht ((s.cell x hx _ ht).mpr _)
  simpa using (s.K x).smul_mem t hv

namespace Fiber
variable {W : Set (E × D)} {V : Set T} {J : (E × D) × T → A}
  {s : Atlas (W ×ˢ V) J k} [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
  [FiniteDimensional ℝ T]

omit [FiniteDimensional ℝ T] in
/-- A projection with the minimum possible dimension is forced to use every
direction of `D`. -/
lemma all_flat (q : Minimum s)
    (lower : ∀ z ∈ W ×ˢ V, finrank ℝ D ≤ finrank ℝ (s.K z))
    (fixed : ∀ z ∈ W ×ˢ V, ∀ v ∈ s.K z, v.1.1 = 0)
    (d : D) : ∀ x ∈ W, x+(0,d) ∈ W → Flat q.value x (x+(0,d)) := by
  intro x hx hd
  let P := (⊥ : Submodule ℝ E).prod (⊤ : Submodule ℝ D)
  have sub : q.dir x ≤ P := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨(Submodule.mem_bot ℝ).mpr (fixed _ ⟨hx,q.mem hx⟩ v hv), Submodule.mem_top⟩
  have rank : finrank ℝ P ≤ finrank ℝ (q.dir x) := by
    rw [q.dim hx]
    simpa [P,prod_rank] using lower _ ⟨hx,q.mem hx⟩
  rw [q.cell hx hd,add_sub_cancel_left,Submodule.eq_of_le_of_finrank_le sub rank]
  exact ⟨(Submodule.mem_bot ℝ).mpr rfl,Submodule.mem_top⟩

/-- In a product chart, all directions at the minimum-dimensional anchor
persist above every nearby selector. Uniformity in vertical price is what
rules out a rotation of the lifted directions. -/
theorem carry (s : Atlas (W ×ˢ V) J k) (wo : IsOpen W) (vo : IsOpen V) (vc : Convex ℝ V)
    {a : E} (ha : (a,(0:D)) ∈ W) (hz : (0:T) ∈ V)
    (lower : ∀ z ∈ W ×ˢ V, finrank ℝ D ≤ finrank ℝ (s.K z))
    (fixed : ∀ z ∈ W ×ˢ V, ∀ v ∈ s.K z, v.1.1 = 0)
    (base : ∀ d : D, ((0,d),0) ∈ s.K ((a,0),0))
    (vertical : ∀ t : T, (0,t) ∈ s.K ((a,0),0) → t = 0)
    (d : D) : ∀ᶠ z in 𝓝 a, ∃ p ∈ W ×ˢ V, p.1.1 = z ∧ ((0,d),0) ∈ s.K p := by
  let x : E × D := (a,0)
  have hx : (x,(0:T)) ∈ W ×ˢ V := ⟨ha,hz⟩
  obtain ⟨p,hp⟩ := supporting (wo.prod vo) s.cv hx
  let t := s.tilt p
  have gap : ∀ y ∈ V, y ≠ 0 → t.f (x,0) < t.f (x,y) := by
    intro y hy hn
    have hy' : (x,y) ∈ W ×ˢ V := ⟨ha,hy⟩
    have hlt : s.f (x,0) + p ((x,y)-(x,0)) < s.f (x,y) := by
      apply (hp _ hy').lt_of_ne
      intro h
      have he := (s.cell _ hx _ hy').mp (tied_flat s.cv hx hy' hp h)
      exact hn (vertical _ (by simpa [x] using he))
    rw [map_sub] at hlt
    change s.f (x,0) - p (x,0) < s.f (x,y) - p (x,y)
    linarith
  obtain ⟨r,hr,sub,X,hw,xo,xc,hsub,hwg⟩ := windows t.cv wo vo (show x ∈ W from ha) hz gap
  let u := t.restrict (prod_mono hsub (Subset.refl V)) (xc.prod vc)
  have gw : ∀ w ∈ X, ∀ y ∈ sphere (0:T) r, u.f (w,0) < u.f (w,y) := by
    intro w hw' y hy
    simpa [u,Atlas.restrict] using hwg.self_of_nhds w hw' y hy
  obtain ⟨q,hqr⟩ := Minimum.exists_of_gap u xo xc vo vc hr sub gw
  have hx' : x ∈ X := mem_of_mem_nhds hw
  have hq : q.m x = 0 := by
    by_contra h
    exact (gap _ (q.mem hx') h).not_ge (q.least _ hx' _ hz)
  obtain ⟨c,hc,hstep⟩ := (along xo hx' ((0:E),d)).exists_gt
  let d' := c • d
  have hxd : x + (0,d') ∈ X := by simpa [d'] using hstep
  have own : q.m (x+(0,d')) - q.m x = 0 := by
    apply q.lift hx' hxd
    rw [add_sub_cancel_left,hq]
    exact base _
  have lower' : ∀ z ∈ X ×ˢ V, finrank ℝ D ≤ finrank ℝ (u.K z) :=
    fun _ h => lower _ ⟨hsub h.1,h.2⟩
  have fixed' : ∀ z ∈ X ×ˢ V, ∀ v ∈ u.K z, v.1.1 = 0 :=
    fun _ h => fixed _ ⟨hsub h.1,h.2⟩
  have all : ∀ᶠ l : T →L[ℝ] ℝ in 𝓝 0, ∃ b : Minimum (shift u l), b.r = q.r ∧
      ∀ z ∈ X, z+(0,d') ∈ X → Flat b.value z (z+(0,d')) := by
    filter_upwards [hwg] with l hl
    have gap' : ∀ z ∈ X, ∀ y ∈ sphere (0:T) r, (shift u l).f (z,0) < (shift u l).f (z,y) := by
      intro z hz' y hy
      change u.f (z,0) - l 0 < u.f (z,y) - l y
      rw [map_zero,sub_zero]
      exact hl z hz' y hy
    obtain ⟨b,hb⟩ := Minimum.exists_of_gap (shift u l) xo xc vo vc hr sub gap'
    exact ⟨b,hb.trans hqr.symm,all_flat b lower' fixed' d'⟩
  have cy : Continuous (fun z : E => (z,(0:D))) := continuous_id.prodMk continuous_const
  have cyd := cy.add (continuous_const (y := ((0:E),d')))
  filter_upwards [cy.continuousAt.eventually (xo.eventually_mem hx'),
    cyd.continuousAt.eventually (xo.eventually_mem hxd)] with z hy hyd
  let y : E × D := (z,0)
  have he : q.m (y+(0,d')) - q.m y = 0 :=
    (transport q hx' hy hxd hyd (all_flat q lower' fixed' d') all).symm.trans own
  have hm := (q.flat_iff hy hyd).mp (all_flat q lower' fixed' d' y hy hyd)
  change (y+(0,d')-y,q.m (y+(0,d'))-q.m y) ∈ u.K (y,q.m y) at hm
  rw [add_sub_cancel_left,he] at hm
  refine ⟨(y,q.m y),⟨hsub hy,q.mem hy⟩,rfl,?_⟩
  apply ((s.K _).smul_mem_iff hc.ne').mp
  simpa [d',u,Atlas.restrict,t,Atlas.tilt] using hm

end Fiber

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Choose a thinnest equality flat, move it through every nearby selector,
and charge its entire dimension to the local common kernel. -/
theorem transport_directions (ho : IsOpen U) (hn : U.Nonempty) (s : Atlas U G k)
    (line : ∀ x ∈ U, ∀ v ∈ s.K x, v.1 = 0 ∧ v.2 ∈ L x.1) : ∃ c ∈ U,
      finrank ℝ (E × F) ≤ k + finrank ℝ (localNull L c.1) := by
  let S : Set ℕ := (fun x => finrank ℝ (s.K x)) '' U
  obtain ⟨c,hc,he⟩ := Nat.sInf_mem (s := S) (hn.image _)
  let D := (s.K c).comap (LinearMap.inr ℝ E F)
  have eq : s.K c = (⊥ : Submodule ℝ E).prod D := by
    apply le_antisymm
    · intro v hv
      have ha := (line c hc v hv).1
      refine ⟨(Submodule.mem_bot ℝ).mpr ha,?_⟩
      change ((0:E),v.2) ∈ s.K c
      rwa [← ha,Prod.mk.eta]
    · rintro ⟨a,b⟩ ⟨(ha : a = 0),hb⟩
      subst a
      exact hb
  have hd : finrank ℝ (s.K c) = finrank ℝ D := by rw [eq,prod_rank,finrank_bot,zero_add]
  obtain ⟨T,hT⟩ := D.exists_isCompl
  let e : ((E × D) × T) ≃ₗ[ℝ] (E × F) := (LinearEquiv.prodAssoc ℝ E D T).trans
    ((LinearEquiv.refl ℝ E).prodCongr (D.prodEquivOfIsCompl T hT))
  let j : (E × D) × T →ᵃ[ℝ] E × F := ⟨fun z => e z + (0,c.2),e.toLinearMap,by
    intro x y; simp [vadd_eq_add,add_assoc]⟩
  have hj (z : (E × D) × T) : (j z).1 = z.1.1 := add_zero _
  have ej (z : (E × D) × T) : j.linear z = (z.1.1,z.1.2.val+z.2.val) := rfl
  have hjc : j ((c.1,0),0) = c := by
    change (c.1,(0:F)+0) + (0,c.2) = c
    simp
  have hmem : ((c.1,(0:D)),(0:T)) ∈ j ⁻¹' U := by simpa [hjc] using hc
  obtain ⟨X,hx,Y,hy,hxy⟩ := mem_nhds_prod_iff.mp ((ho.preimage j.continuous_of_finiteDimensional).mem_nhds hmem)
  obtain ⟨r,hr,hrx⟩ := Metric.mem_nhds_iff.mp hx
  obtain ⟨ρ,hρ,hρy⟩ := Metric.mem_nhds_iff.mp hy
  let W := ball (c.1,(0:D)) r
  let V := ball (0:T) ρ
  have sub : MapsTo j (W ×ˢ V) U := (prod_mono hrx hρy).trans hxy
  let t : Atlas (W ×ˢ V) (G ∘ j) k := s.pull j sub ((convex_ball _ _).prod (convex_ball _ _))
    (fun _ _ _ _ h => h)
  have lower : ∀ z ∈ W ×ˢ V, finrank ℝ D ≤ finrank ℝ (t.K z) := by
    intro z hz
    have h₁ : finrank ℝ (s.K c) ≤ finrank ℝ (s.K (j z)) := he.trans_le (Nat.sInf_le ⟨j z,sub hz,rfl⟩)
    have h₂ := Submodule.finrank_map_le j.linear (t.K z)
    have h₃ : (t.K z).map j.linear = s.K (j z) := Submodule.map_comap_eq_self
      (by rw [LinearMap.range_eq_top.mpr (show Function.Surjective j.linear from e.surjective)]; exact le_top)
    rw [h₃] at h₂
    exact hd.ge.trans (h₁.trans h₂)
  have fixed : ∀ z ∈ W ×ˢ V, ∀ v ∈ t.K z, v.1.1 = 0 := by
    intro z hz v hv
    exact (line (j z) (sub hz) (j.linear v) hv).1
  have base : ∀ d : D, ((0,d),0) ∈ t.K ((c.1,0),0) := by
    intro d
    change j.linear ((0,d),0) ∈ s.K (j ((c.1,0),0))
    rw [ej,hjc]
    simpa using (show ((0:E),d.val) ∈ s.K c from d.property)
  have vertical : ∀ v : T, (0,v) ∈ t.K ((c.1,0),0) → v = 0 := by
    intro v hv
    change j.linear (0,v) ∈ s.K (j ((c.1,0),0)) at hv
    rw [ej,hjc] at hv
    exact Subtype.ext (Submodule.disjoint_def.mp hT.disjoint v.val
      (show ((0:E),v.val) ∈ s.K c by simpa using hv) v.property)
  have hnull : D ≤ localNull L c.1 := by
    intro d hd'
    have h := Fiber.carry t isOpen_ball isOpen_ball (convex_ball _ _)
      (mem_ball_self hr) (mem_ball_self hρ) lower fixed base vertical ⟨d,hd'⟩
    change ∀ᶠ z in 𝓝 c.1, d ∈ L z
    filter_upwards [h] with z hz
    obtain ⟨p,hp,rfl,hk⟩ := hz
    have hh := (line (j p) (sub hp) (j.linear ((0,⟨d,hd'⟩),0)) hk).2
    simpa [ej,hj] using hh
  exact ⟨c,hc,(s.size _ hc).trans (Nat.add_le_add_left
    (hd.trans_le (Submodule.finrank_mono hnull)) _)⟩

theorem transport_rank (ho : IsOpen U) (hn : U.Nonempty) (line : LineBound U G L)
    (s : Atlas U G k) : ∃ c ∈ U,
      finrank ℝ (E × F) ≤ k + finrank ℝ (localNull L c.1) :=
  transport_directions ho hn s fun _ hx _ hv => line.direction ho s hx hv

/-- Matching bounds need no regularity of the target. The first hypothesis
controls complete lines; the second says no neighborhood loses rank; the
third supplies a single linear quotient. -/
theorem exact_rank (ho : IsOpen U) (hc : Convex ℝ U) (hn : U.Nonempty)
    (line : LineBound U G L) (N : Submodule ℝ F)
    (sharp : ∀ x ∈ U, localNull L x.1 ≤ N)
    (link : ∀ x ∈ U, ∀ y ∈ U, x.1 = y.1 → y.2 - x.2 ∈ N → G x = G y) :
    cost U G = finrank ℝ E + (finrank ℝ F - finrank ℝ N) := by
  obtain ⟨s⟩ := (feasible_iff ho hc).mp (cost_works U G)
  obtain ⟨x,hx,h⟩ := transport_rank ho hn line s
  have hs := Submodule.finrank_mono (sharp x hx)
  have hn' := N.finrank_le
  let P := (⊥ : Submodule ℝ E).prod N
  have hu : cost U G ≤ finrank ℝ (E × F) - finrank ℝ P := by
    apply Feasible.bound (quotient_upper P _)
    intro a ha b hb hmem
    exact link _ ha _ hb (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hmem.1)).symm hmem.2
  rw [finrank_prod] at h hu
  unfold P at hu
  rw [prod_rank,finrank_bot] at hu
  omega

/-- Even a scalar target has full cost if the line obstruction has full
joint rank on each selector patch. -/
theorem full_of_lines (ho : IsOpen U) (hc : Convex ℝ U) (hn : U.Nonempty)
    (line : LineBound U G L) (sharp : ∀ x ∈ U, localNull L x.1 = ⊥) :
    cost U G = finrank ℝ (E × F) := by
  rw [exact_rank ho hc hn line ⊥ (fun x hx => (sharp x hx).le),finrank_prod,finrank_bot,Nat.sub_zero]
  intro x _ y _ h₁ h₂
  exact congrArg G (Prod.ext h₁ (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp h₂)).symm)

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The observations are linear for fixed selectors. The dependence on the
selector itself is arbitrary. -/
def moving (M : E → F →ₗ[ℝ] B) (x : E × F) := (M x.1 x.2,x.1)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem moving_lines (M : E → F →ₗ[ℝ] B) :
    LineBound U (moving M) (fun z => (M z).ker) := by
  intro x _ v h
  obtain ⟨t,ht,he⟩ := h.exists_gt
  have hz : x.1 = x.1 + t • v.1 := congrArg Prod.snd he
  have hv : v.1 = 0 := (smul_eq_zero.mp (add_left_cancel
    (show x.1 + t • v.1 = x.1 + 0 by rw [← hz,add_zero]))).resolve_left ht.ne'
  refine ⟨hv,?_⟩
  have hh : M x.1 x.2 = M (x.1 + t • v.1) (x.2+t • v.2) := congrArg Prod.fst he
  rw [← hz,map_add,map_smul] at hh
  exact (smul_eq_zero.mp (add_left_cancel (show M x.1 x.2 + t • M x.1 v.2 = M x.1 x.2 + 0
    by rw [← hh,add_zero]))).resolve_left ht.ne'

/-- Cost = selector dimension + joint measurement rank. The null space may
be nonzero, and the measurement rank at any one selector may be much smaller. -/
theorem moving_cost (ho : IsOpen U) (hc : Convex ℝ U) (hn : U.Nonempty)
    (M : E → F →ₗ[ℝ] B) (N : Submodule ℝ F)
    (rank : ∀ x ∈ U, localNull (fun z => (M z).ker) x.1 = N) :
    cost U (moving M) = finrank ℝ E + (finrank ℝ F - finrank ℝ N) := by
  refine exact_rank ho hc hn (moving_lines M) N (fun x hx => (rank x hx).le) ?_
  intro x hx y _ hz hv
  rw [← rank x hx] at hv
  have he : ∀ᶠ z in 𝓝 x.1, y.2-x.2 ∈ (M z).ker := hv
  have h := LinearMap.mem_ker.mp he.self_of_nhds
  rw [map_sub,sub_eq_zero] at h
  exact Prod.ext (show M x.1 x.2 = M y.1 y.2 by rw [← hz,h]) hz

end EDim
