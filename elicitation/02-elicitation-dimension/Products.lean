import Projection

/-! # Additivity for arbitrary targets on affine products

`cost` is the minimum global identifiable elicitation dimension. `germ` is the
minimum over open convex neighborhoods of a specified point. The lower bound
adds a whole-domain dimension to a germ. As a result, germs always add, and
global costs add as soon as one factor has a germ of full cost.
-/
noncomputable section
open Set Module Filter Metric
open scoped Topology Classical
namespace EDim

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A B : Type*}
  {U W : Set E} {V : Set F} {G : E → A} {H : F → B} {k l : ℕ}

/-- A budget `k` works near `x`. -/
def Local (G : E → A) (x : E) (k : ℕ) : Prop :=
  ∃ U : Set E, x ∈ U ∧ IsOpen U ∧ Convex ℝ U ∧ Feasible U G k

def cost (U : Set E) (G : E → A) := sInf {k | Feasible U G k}
def germ (G : E → A) (x : E) := sInf {k | Local G x k}

def pair (G : E → A) (H : F → B) (p : E × F) : A × B := (G p.1,H p.2)

lemma Feasible.bound (h : Feasible U G k) : cost U G ≤ k := Nat.sInf_le h
lemma Local.bound {x : E} (h : Local G x k) : germ G x ≤ k := Nat.sInf_le h

/-- Quadratic scoring of arbitrary linear observations. -/
theorem linear_upper (T : E →ₗ[ℝ] Vec k)
    (link : ∀ x ∈ U, ∀ y ∈ U, T x = T y → G x = G y) : Feasible U G k := by
  let a (r : Vec k) : E →ₗ[ℝ] ℝ := ∑ i, (2 * r i) • ((LinearMap.proj i).comp T)
  let b (r : Vec k) := -∑ i, (r i)^2
  have eq (r : Vec k) (x : E) : a r x + b r = ∑ i, (2 * r i * T x i - (r i)^2) := by
    rw [Finset.sum_sub_distrib]
    simp [a,b,LinearMap.sum_apply,sub_eq_add_neg]
  refine ⟨⟨T,a,b,fun _ => T,fun r => -r,?_,?_,link⟩⟩
  · intro x _ y _ h
    rw [eq,eq,← sub_pos,← Finset.sum_sub_distrib]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.sum_pos' (fun j _ => by nlinarith [sq_nonneg (T x j - T y j)])
      ⟨i,Finset.mem_univ _,by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hi)]⟩
  · intro x _ y _
    rw [← sub_eq_add_neg, sub_eq_zero, eq_comm]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A linear observation costs at most the codimension of its kernel. -/
theorem quotient_upper (D : Submodule ℝ E)
    (link : ∀ x ∈ U, ∀ y ∈ U, y - x ∈ D → G x = G y) :
    Feasible U G (finrank ℝ E - finrank ℝ D) := by
  have h := D.finrank_quotient_add_finrank
  rw [show finrank ℝ E - finrank ℝ D = finrank ℝ (E ⧸ D) by omega]
  let e := (finBasis ℝ (E ⧸ D)).equivFun
  refine linear_upper (e.toLinearMap.comp D.mkQ) (fun x hx y hy he => link x hx y hy ?_)
  have eq : D.mkQ x = D.mkQ y := e.injective he
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, eq, sub_self]

theorem full (U : Set E) (G : E → A) : Feasible U G (finrank ℝ E) := by
  let e := (finBasis ℝ E).equivFun
  exact linear_upper e.toLinearMap fun _ _ _ _ h => congrArg G (e.injective h)

theorem cost_works (U : Set E) (G : E → A) : Feasible U G (cost U G) :=
  Nat.sInf_mem (s := {k | Feasible U G k}) ⟨_,full U G⟩

theorem germ_works (G : E → A) (x : E) : Local G x (germ G x) :=
  Nat.sInf_mem (s := {k | Local G x k}) ⟨_,univ,mem_univ _,isOpen_univ,convex_univ,full _ G⟩

lemma germ_le_cost (ho : IsOpen U) (hc : Convex ℝ U) {x : E} (hx : x ∈ U) :
    germ G x ≤ cost U G := Local.bound ⟨U,hx,ho,hc,cost_works U G⟩

/-- A rank witness. If every equality flat were thicker than the stated
codimension, that very atlas would work below the minimum. -/
theorem Atlas.witness (s : Atlas U G k) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ x ∈ U, cost U G + finrank ℝ (s.K x) ≤ finrank ℝ E := by
  let S : Set ℕ := (fun x => finrank ℝ (s.K x)) '' U
  obtain ⟨x,hx,he⟩ := Nat.sInf_mem (s := S) (hn.image _)
  let v : Atlas U G (finrank ℝ E - finrank ℝ (s.K x)) :=
    { s with
      size := fun y hy => by
        have h : finrank ℝ (s.K x) ≤ finrank ℝ (s.K y) := he.trans_le (Nat.sInf_le ⟨y,hy,rfl⟩)
        omega }
  have h := (v.realize ho).bound
  have := (s.K x).finrank_le
  exact ⟨x,hx,by omega⟩

lemma prod_rank (P : Submodule ℝ E) (Q : Submodule ℝ F) :
    finrank ℝ (P.prod Q) = finrank ℝ P + finrank ℝ Q := by
  let e : (P.prod Q) ≃ₗ[ℝ] P × Q :=
    { toFun := fun z => (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)
      invFun := fun z => ⟨(z.1,z.2),z.1.property,z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans finrank_prod

def Atlas.prod (s : Atlas U G k) (t : Atlas V H l) : Atlas (U ×ˢ V) (pair G H) (k+l) where
  f z := s.f z.1 + t.f z.2
  cv := by
    refine ⟨s.cv.1.prod t.cv.1,?_⟩
    intro x hx y hy a b ha hb hab
    change s.f (a • x.1 + b • y.1) + t.f (a • x.2 + b • y.2) ≤
      a * (s.f x.1 + t.f x.2) + b * (s.f y.1 + t.f y.2)
    have h := s.cv.2 hx.1 hy.1 ha hb hab
    have g := t.cv.2 hx.2 hy.2 ha hb hab
    simp only [smul_eq_mul] at h g
    linarith
  K z := (s.K z.1).prod (t.K z.2)
  size x hx := by
    rw [finrank_prod,prod_rank]
    have a := s.size _ hx.1
    have b := t.size _ hx.2
    omega
  cell x hx y hy := by
    rw [Submodule.mem_prod,Prod.fst_sub,Prod.snd_sub,← s.cell _ hx.1 _ hy.1,← t.cell _ hx.2 _ hy.2]
    have h := mid_le s.cv hx.1 hy.1
    have g := mid_le t.cv hx.2 hy.2
    change 2 * (s.f (midpoint ℝ x y).1 + t.f (midpoint ℝ x y).2) = _ ↔ _
    have hmid : midpoint ℝ x y = (midpoint ℝ x.1 y.1,midpoint ℝ x.2 y.2) := by
      rw [mid_smul,mid_smul,mid_smul]; rfl
    rw [hmid]
    simp only [Flat]
    constructor
    · intro e; constructor <;> linarith
    · rintro ⟨e,f⟩; linarith
  refines x hx y hy h := by
    have hmid : midpoint ℝ x y = (midpoint ℝ x.1 y.1,midpoint ℝ x.2 y.2) := by
      rw [mid_smul,mid_smul,mid_smul]; rfl
    have f := mid_le s.cv hx.1 hy.1
    have g := mid_le t.cv hx.2 hy.2
    simp only [Flat,hmid] at h
    exact Prod.ext (s.refines _ hx.1 _ hy.1 (by unfold Flat; linarith))
      (t.refines _ hx.2 _ hy.2 (by unfold Flat; linarith))

/-- If the vertical flat has a trivial kernel at the anchor, minimization
eliminates all vertical coordinates. -/
theorem eliminate {J : E × F → B} (s : Atlas (U ×ˢ V) J k)
    (ho : IsOpen U) (vo : IsOpen V) (vc : Convex ℝ V)
    {a : E} (ha : a ∈ U) (hz : (0:F) ∈ V)
    (trivial : ∀ v, (0,v) ∈ s.K (a,0) → v = 0)
    (link : ∀ x ∈ U, ∀ y ∈ U, ∀ u ∈ V, ∀ v ∈ V, J (x,u) = J (y,v) → G x = G y) :
    germ G a + finrank ℝ F ≤ k := by
  have ha' : (a,(0:F)) ∈ U ×ˢ V := ⟨ha,hz⟩
  obtain ⟨p,hp⟩ := supporting (ho.prod vo) s.cv ha'
  let t := s.tilt p
  have gap : ∀ y ∈ V, y ≠ 0 → t.f (a,0) < t.f (a,y) := by
    intro y hy hn
    have hy' : (a,y) ∈ U ×ˢ V := ⟨ha,hy⟩
    have hlt : s.f (a,0) + p ((a,y)-(a,0)) < s.f (a,y) := by
      apply (hp _ hy').lt_of_ne
      intro h
      have he := (s.cell _ ha' _ hy').mp (tied_flat s.cv ha' hy' hp h)
      exact hn (trivial _ (by simpa using he))
    rw [map_sub] at hlt
    change s.f (a,0) - p (a,0) < s.f (a,y) - p (a,y)
    linarith
  obtain ⟨r,hr,sub,W,hw,hwo,hwc,hsub,hwg⟩ := windows t.cv ho vo ha hz gap
  let u := t.restrict (prod_mono hsub (Subset.refl V)) (hwc.prod vc)
  have gw : ∀ x ∈ W, ∀ y ∈ sphere (0:F) r, u.f (x,0) < u.f (x,y) := by
    intro x hx y hy
    simpa [u,Atlas.restrict] using hwg.self_of_nhds x hx y hy
  obtain ⟨q,_⟩ := Minimum.exists_of_gap u hwo hwc vo vc hr sub gw
  let d := k - finrank ℝ F
  let v : Atlas W G d := q.project (d := d) (by unfold d; omega) (fun x hx y hy =>
    link x (hsub hx) y (hsub hy) _ (q.mem hx) _ (q.mem hy))
  have hcost : germ G a ≤ d := Local.bound ⟨W,mem_of_mem_nhds hw,hwo,hwc,v.realize hwo⟩
  have hsize := u.size (a,q.m a) ⟨mem_of_mem_nhds hw,q.mem (mem_of_mem_nhds hw)⟩
  rw [finrank_prod,← q.dim (mem_of_mem_nhds hw)] at hsize
  have := (q.dir a).finrank_le
  unfold d at hcost
  omega

/-- A codimension lower bound for any joint scheme, including those that
couple both blocks in each equation and each score. -/
theorem mixed_lower (ho : IsOpen U) (hc : Convex ℝ U) (vo : IsOpen V) (vc : Convex ℝ V)
    {a : E} (ha : a ∈ U) (hn : V.Nonempty) (h : Feasible (U ×ˢ V) (pair G H) k) :
    germ G a + cost V H ≤ k := by
  obtain ⟨s⟩ := (feasible_iff (ho.prod vo) (hc.prod vc)).mp h
  let i : F →ᵃ[ℝ] E × F := ⟨fun y => (a,y),LinearMap.inr ℝ E F,by
    intro x y; simp [vadd_eq_add]⟩
  let t : Atlas V H k := s.pull i (fun _ hy => ⟨ha,hy⟩) vc (fun _ _ _ _ e => congrArg Prod.snd e)
  obtain ⟨b,hb,hcost⟩ := t.witness vo hn
  obtain ⟨T,hT⟩ := (t.K b).exists_isCompl
  have hd := Submodule.finrank_add_eq_of_isCompl hT
  let j : T →ᵃ[ℝ] F := ⟨fun u => b + u.val,T.subtype,by
    intro x y; simp [vadd_eq_add]; abel⟩
  let D := j ⁻¹' V
  have hz : (0:T) ∈ D := by change b + (0:F) ∈ V; simpa
  let e : E × T →ᵃ[ℝ] E × F := ⟨fun z => (z.1,j z.2),(LinearMap.id.prodMap T.subtype),by
    intro x y; change (y.1+x.1,b+(y.2.val+x.2.val)) = (y.1+x.1,y.2.val+(b+x.2.val));
    congr 1; abel⟩
  let u : Atlas (U ×ˢ D) (pair G H ∘ e) k := s.pull e (fun _ hz => ⟨hz.1,hz.2⟩)
    (hc.prod (vc.affine_preimage j)) (fun _ _ _ _ h => h)
  have htr : ∀ v : T, (0,v) ∈ u.K (a,0) → v = 0 := by
    intro v hv
    change (0,v.val) ∈ s.K (a,b+(0:F)) at hv
    rw [add_zero] at hv
    exact Subtype.ext (Submodule.disjoint_def.mp hT.disjoint v.val hv v.property)
  have hlow := eliminate (G := G) u ho (vo.preimage j.continuous_of_finiteDimensional)
    (vc.affine_preimage j) ha hz htr (fun _ _ _ _ _ _ _ _ he => congrArg Prod.fst he)
  omega

/-- Germs add without any target regularity, rank or independence hypothesis
beyond the product of affine coordinates. -/
theorem germ_pair (G : E → A) (H : F → B) (a : E) (b : F) :
    germ (pair G H) (a,b) = germ G a + germ H b := by
  apply le_antisymm
  · obtain ⟨X,hx,xo,xc,hg⟩ := germ_works G a
    obtain ⟨Y,hy,yo,yc,hh⟩ := germ_works H b
    obtain ⟨s⟩ := (feasible_iff xo xc).mp hg
    obtain ⟨t⟩ := (feasible_iff yo yc).mp hh
    exact Local.bound ⟨X ×ˢ Y,⟨hx,hy⟩,xo.prod yo,xc.prod yc,(s.prod t).realize (xo.prod yo)⟩
  · obtain ⟨R,hr,ro,rc,⟨s⟩⟩ := germ_works (pair G H) (a,b)
    obtain ⟨X,hx,Y,hy,hsub⟩ := mem_nhds_prod_iff.mp (ro.mem_nhds hr)
    obtain ⟨ε,he,hX⟩ := Metric.mem_nhds_iff.mp hx
    obtain ⟨δ,hd,hY⟩ := Metric.mem_nhds_iff.mp hy
    let t := (s.atlas rc).restrict ((prod_mono hX hY).trans hsub) ((convex_ball _ _).prod (convex_ball _ _))
    have h := mixed_lower isOpen_ball (convex_ball _ _) isOpen_ball (convex_ball _ _)
      (mem_ball_self he) ⟨_,mem_ball_self hd⟩ (t.realize (isOpen_ball.prod isOpen_ball))
    exact le_trans (Nat.add_le_add_left (germ_le_cost isOpen_ball (convex_ball _ _) (mem_ball_self hd)) _) h

/-- One factor with a full-cost germ suffices for global additivity. -/
theorem cost_pair (ho : IsOpen U) (hc : Convex ℝ U) (vo : IsOpen V) (vc : Convex ℝ V)
    (hn : V.Nonempty) {a : E} (ha : a ∈ U) (tight : germ G a = cost U G) :
    cost (U ×ˢ V) (pair G H) = cost U G + cost V H := by
  obtain ⟨s⟩ := (feasible_iff ho hc).mp (cost_works U G)
  obtain ⟨t⟩ := (feasible_iff vo vc).mp (cost_works V H)
  have h := mixed_lower ho hc vo vc ha hn (cost_works _ (pair G H))
  rw [tight] at h
  exact le_antisymm ((s.prod t).realize (ho.prod vo)).bound h

end EDim
