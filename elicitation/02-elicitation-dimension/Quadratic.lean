import Branches

/-! # Quadratic statistics with a countably ruled zero cone

The attainable savings on any open chart are exactly the dimension of the
translation kernel. This applies to vector statistics, arbitrary linear
terms and offsets, and both rulings of the covariance surface.
-/
noncomputable section
open Set Module Filter Metric
open scoped Topology Classical
namespace EDim

variable {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {U : Set X} {k : ℕ}

abbrev Form (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := X →ₗ[ℝ] X →ₗ[ℝ] Y

variable (B : Form X Y) (a : X →ₗ[ℝ] Y) (b : Y)

def quad (x : X) := B x x + a x + b

def polar : Form X Y := B + B.flip

def periods : Submodule ℝ X := (polar B).ker ⊓ a.ker

lemma polar_apply (x v : X) : polar B x v = B x v + B v x := rfl

lemma quad_add (x v : X) : quad B a b (x+v) = quad B a b x + (polar B x v + a v) + B v v := by
  simp only [quad,polar_apply,map_add,LinearMap.add_apply]
  abel

lemma quad_line {x v : X} (eq : ∀ᶠ t : ℝ in 𝓝 0, quad B a b x = quad B a b (x + t • v)) :
    B v v = 0 ∧ polar B x v + a v = 0 := by
  have lin (t : ℝ) (ne : t ≠ 0) (e : quad B a b x = quad B a b (x + t • v)) :
      polar B x v + a v + t • B v v = 0 := by
    rw [quad_add,map_smul,map_smul,map_smul,map_smul,LinearMap.smul_apply,← smul_add,
      add_assoc,← smul_add] at e
    exact (smul_eq_zero.mp (add_left_cancel (e.symm.trans (add_zero _).symm))).resolve_left ne
  obtain ⟨t,ht,he⟩ := eq.exists_gt
  obtain ⟨s,hs,hf⟩ := eq.exists_lt
  have h := lin t ht.ne' he
  have hh := lin s hs.ne hf
  have hz : (t-s) • B v v = 0 := by
    rw [sub_smul,sub_eq_zero]
    exact add_left_cancel (h.trans hh.symm)
  have hq := (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hs.trans ht).ne')
  exact ⟨hq,by simpa [hq] using h⟩

lemma quad_period {x y : X} (h : y - x ∈ periods B a) : quad B a b x = quad B a b y := by
  let v := y-x
  have hh (z : X) : B v z + B z v = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp h.1) z
  have hq : B v v = 0 := by
    have he : (2:ℝ) • B v v = 0 := by rw [two_smul]; exact hh v
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  have eq : polar B x v = 0 := by rw [polar_apply,add_comm]; exact hh x
  have hv : a v = 0 := h.2
  have add : x+v = y := by unfold v; abel
  exact (show quad B a b (x+v) = quad B a b x by rw [quad_add,eq,hv,hq]; simp) |>.symm.trans
    (congrArg (quad B a b) add)

variable [FiniteDimensional ℝ X]

/-- A fixed ruling on a chart reduces the lower bound to transport across
its complement. -/
lemma cost_of_ruling (ho : IsOpen U) (hn : U.Nonempty) (s : Atlas U (quad B a b) k)
    (D : Submodule ℝ X) (null : ∀ v ∈ D, B v v = 0) (sub : ∀ x ∈ U, s.K x ≤ D) :
    finrank ℝ X ≤ k + finrank ℝ (periods B a) := by
  have hd (x : D) (v : D) : polar B x.val v.val = 0 := by
    have hh := null (x.val + v.val) (D.add_mem x.property v.property)
    simp only [map_add,LinearMap.add_apply,null _ x.property,null _ v.property,
      zero_add,add_zero] at hh
    rw [add_comm] at hh
    exact hh
  obtain ⟨T,hT⟩ := D.exists_isCompl
  let e := T.prodEquivOfIsCompl D hT.symm
  let j := e.toLinearMap.toAffineMap
  let W := j ⁻¹' U
  have wo : IsOpen W := ho.preimage j.continuous_of_finiteDimensional
  have wn : W.Nonempty := hn.preimage (show Function.Surjective j from e.surjective)
  let t : Atlas W (quad B a b ∘ j) k := s.pull j (mapsTo_preimage _ _)
    (s.cv.1.affine_preimage j) (fun _ _ _ _ h => h)
  let L (z : T) := ((polar B z.val + a).comp D.subtype).ker
  have line : ∀ x ∈ W, ∀ v ∈ t.K x, v.1 = 0 ∧ v.2 ∈ L x.1 := by
    rintro ⟨z,d⟩ hx ⟨u,v⟩ hv
    have h : u.val + v.val ∈ s.K (z.val + d.val) := hv
    have hm : u.val + v.val ∈ D := sub _ hx h
    have hu : u = 0 := Subtype.ext (Submodule.disjoint_def.mp hT.disjoint u.val
      (by simpa using D.sub_mem hm v.property) u.property)
    subst u
    refine ⟨rfl,?_⟩
    have hk : v.val ∈ s.K (z.val+d.val) := by simpa using h
    have hh : ∀ᶠ r : ℝ in 𝓝 0, quad B a b (z.val+d.val) = quad B a b (z.val+d.val + r • v.val) := by
      filter_upwards [along ho (show z.val+d.val ∈ U from hx) v.val] with r hr
      apply s.refines (z.val+d.val) hx _ hr ((s.cell (z.val+d.val) hx _ hr).mpr _)
      simpa using (s.K _).smul_mem r hk
    have hc := (quad_line B a b hh).2
    rw [map_add,LinearMap.add_apply,hd d v,add_zero] at hc
    exact hc
  obtain ⟨c,_,size⟩ := transport_directions (L := L) wo wn t line
  let P := localNull L c.1
  have incl : P.map D.subtype ≤ periods B a := by
    rintro _ ⟨v,hv,rfl⟩
    change ∀ᶠ z in 𝓝 c.1, polar B z.val v.val + a v.val = 0 at hv
    have hc := hv.self_of_nhds
    have ht (z : T) : polar B z.val v.val = 0 := by
      have f : Tendsto (fun r : ℝ => c.1 + r • z) (𝓝 0) (𝓝 c.1) := by
        have g : Continuous (fun r : ℝ => c.1 + r • z) := continuous_const.add (continuous_id.smul continuous_const)
        simpa using g.tendsto 0
      obtain ⟨r,hr,he⟩ := (f.eventually hv).exists_gt
      rw [Submodule.coe_add,Submodule.coe_smul_of_tower,map_add,LinearMap.add_apply,map_smul,
        LinearMap.smul_apply,add_right_comm,hc,zero_add] at he
      exact (smul_eq_zero.mp he).resolve_left hr.ne'
    rw [ht _,zero_add] at hc
    refine ⟨LinearMap.mem_ker.mpr (LinearMap.ext fun x => ?_),hc⟩
    obtain ⟨⟨z,d⟩,rfl⟩ := e.surjective x
    change polar B v.val (z.val+d.val) = 0
    rw [polar_apply,add_comm,← polar_apply,map_add,LinearMap.add_apply,ht,hd,add_zero]
  have rank : finrank ℝ P ≤ finrank ℝ (periods B a) :=
    (Submodule.equivMapOfInjective D.subtype D.subtype_injective P).finrank_eq.trans_le
      (Submodule.finrank_mono incl)
  rw [← e.finrank_eq]
  exact size.trans (Nat.add_le_add_left rank k)

/-- For a homogeneous quadratic part with countably many linear rulings,
exact cost is the codimension of the common translation kernel. -/
theorem quad_cost [Countable ι] (ho : IsOpen U) (hc : Convex ℝ U) (hn : U.Nonempty)
    (D : ι → Submodule ℝ X) (cover : ∀ v, B v v = 0 ↔ ∃ i, v ∈ D i) :
    cost U (quad B a b) = finrank ℝ X - finrank ℝ (periods B a) := by
  refine le_antisymm (Feasible.bound (quotient_upper _ (fun _ _ _ _ h => quad_period B a b h))) ?_
  obtain ⟨s⟩ := (feasible_iff ho hc).mp (cost_works _ (quad B a b))
  have eq (x : X) (hx : x ∈ U) (v : X) (hv : v ∈ s.K x) : ∃ i, v ∈ D i := by
    apply (cover v).mp
    refine (quad_line B a b (x := x) (v := v) ?_).1
    filter_upwards [along ho hx v] with r hr
    apply s.refines _ hx _ hr ((s.cell _ hx _ hr).mpr _)
    simpa using (s.K x).smul_mem r hv
  obtain ⟨i,W,sub,wo,wc,wn,thin⟩ := s.branch ho hn D eq
  have h := cost_of_ruling B a b wo wn (s.restrict sub wc) (D i)
    (fun v hv => (cover v).mpr ⟨i,hv⟩) thin
  omega

end EDim
