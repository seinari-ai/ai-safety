import Lifts

/-! # A thinnest flat translates every polynomial factor

Use any complement of the flat through the point of minimum dimension.
Give the complement Euclidean coordinates. The projection to the first
factor is onto for every nearby flat, providing a family of testable lifts.
-/
noncomputable section
open Set Module Filter Metric
open scoped Topology Classical RealInnerProductSpace
namespace EDim

variable {S E X : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ S] [FiniteDimensional ℝ E] [FiniteDimensional ℝ X]
    {A : Type*} {G : X → A} {k : ℕ} {W : Set X} {f : X → ℝ}

omit [FiniteDimensional ℝ E] in
/-- A transverse flat of sufficient dimension is a graph over the whole base. -/
lemma full_graph (K : Submodule ℝ (S × E)) (rank : finrank ℝ S ≤ finrank ℝ K)
    (vert : ∀ v, (0,v) ∈ K → v = 0) (d : S) : ∃ v, (d,v) ∈ K := by
  let π := (LinearMap.fst ℝ S E).comp K.subtype
  have inj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨⟨u,v⟩,hu⟩ h
    change u = 0 at h
    subst u
    exact Subtype.ext (Prod.ext rfl (vert _ hu))
  have sur : Function.Surjective π := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (le_antisymm π.range.finrank_le
      (rank.trans_eq (LinearMap.finrank_range_of_inj inj).symm)))
  obtain ⟨⟨⟨u,v⟩,h⟩,he⟩ := sur d
  change u = d at he
  exact ⟨v,he ▸ h⟩

namespace Atlas
variable (s : Atlas W G k) {c : X}

/-- In a split chart, constancy of a polynomial along the varying graphs
forces constancy along every translate of the original horizontal space. -/
theorem split_freeze [CompleteSpace E] (wo : IsOpen W) (hc : c ∈ W)
    (e : (S × E) ≃ₗ[ℝ] X) (hr : ∀ x ∈ W, finrank ℝ S ≤ finrank ℝ (s.K x))
    (hor : ∀ u, e (u,0) ∈ s.K c)
    (tr : ∀ᶠ x in 𝓝 c, ∀ v, e (0,v) ∈ s.K x → v = 0)
    (hf : Algebraic X f) (link : ∀ x ∈ W, ∀ y ∈ W, Flat s.f x y → f x = f y) :
    ∀ d z, f (c + e (d,z)) = f (c + e (0,z)) := by
  let j := offset c e.toLinearMap
  have eq0 : j (0,0) = c := by change c+e 0 = c; simp
  have ev := (j.continuous_of_finiteDimensional.tendsto (0,0))
  rw [eq0,nhds_prod_eq] at ev
  obtain ⟨U,hu,V,hv,sub⟩ := Filter.mem_prod_iff.mp (ev.eventually ((wo.eventually_mem hc).and tr))
  obtain ⟨r,hr',bu⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨ρ,hρ,bv⟩ := Metric.mem_nhds_iff.mp hv
  let B := ball (0:S) r
  let D := ball (0:E) ρ
  have sub' : MapsTo j (B ×ˢ D) W := fun _ h => (sub (prod_mono bu bv h)).1
  let t := s.pull j sub' ((convex_ball _ _).prod (convex_ball _ _))
    (H := G ∘ j) (fun _ _ _ _ h => h)
  have h0 : (0:S) ∈ B := mem_ball_self hr'
  have hz : (0:E) ∈ D := mem_ball_self hρ
  have vert (x : E) (hx : x ∈ D) (v : E) (hv : (0,v) ∈ t.K (0,x)) : v = 0 :=
    (sub (show ((0:S),x) ∈ U ×ˢ V from ⟨bu h0,bv hx⟩)).2 v hv
  have rank (x : E) (hx : x ∈ D) : finrank ℝ S ≤ finrank ℝ (t.K (0,x)) := by
    change finrank ℝ S ≤ finrank ℝ ((s.K (j (0,x))).comap e.toLinearMap)
    rw [Submodule.comap_equiv_eq_map_symm,e.symm.finrank_map_eq]
    exact hr _ (sub' (show ((0:S),x) ∈ B ×ˢ D from ⟨h0,hx⟩))
  intro d z
  choose! a lift using fun x hx => full_graph _ (rank x hx) (vert x hx) d
  have htest := t.testable_lift isOpen_ball (convex_ball _ _) isOpen_ball (convex_ball _ _)
    h0 vert lift
  have a0 : a 0 = 0 := by
    have hd : (d,0) ∈ t.K (0,0) := by
      change e (d,0) ∈ s.K (j (0,0))
      rw [eq0]; exact hor d
    have h := (t.K (0,0)).sub_mem (lift 0 hz) hd
    rw [Prod.mk_sub_mk,sub_self,sub_zero] at h
    exact vert 0 hz _ h
  let i := e.toLinearMap.comp (LinearMap.inr ℝ S E)
  have sum (u : S) (x : E) : e (u,0) + i x = e (u,x) := by
    change e (u,0) + e (0,x) = e (u,x)
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  have diag (x : E) (hx : x ∈ D) : ∀ᶠ r : ℝ in 𝓝 0,
      f (c+i x+r • (e (d,0)+i (a x))) = f (c+i x) := by
    rw [sum]
    have h : c+i x ∈ W := sub' (show ((0:S),x) ∈ B ×ˢ D from ⟨h0,hx⟩)
    have hm : e (d,a x) ∈ s.K (c+i x) := lift x hx
    filter_upwards [along wo h (e (d,a x))] with r h'
    apply Eq.symm
    apply link _ h _ h' ((s.cell _ h _ h').mpr _)
    rw [add_sub_cancel_left]
    exact (s.K _).smul_mem r hm
  have he := htest.freeze hf c _ i diag 0 hz z 1
  rw [a0,map_zero,add_zero,one_smul,add_assoc,add_comm (i z),sum] at he
  exact he

/-- **Polynomial rigidity.** At each point of minimum flat dimension, the
whole flat direction space acts by translations fixing every algebraic
factor of the target, including outside the data domain. -/
theorem rigidity (wo : IsOpen W) (hc : c ∈ W)
    (thin : ∀ x ∈ W, finrank ℝ (s.K c) ≤ finrank ℝ (s.K x))
    (hf : Algebraic X f) (link : ∀ x ∈ W, ∀ y ∈ W, Flat s.f x y → f x = f y)
    (v : X) (hv : v ∈ s.K c) (x : X) : f (x+v) = f x := by
  let S := s.K c
  obtain ⟨T,hT⟩ := S.exists_isCompl
  let E := EuclideanSpace ℝ (Fin (finrank ℝ T))
  let b : E ≃ₗ[ℝ] T := LinearEquiv.ofFinrankEq E T finrank_euclideanSpace_fin
  let e : (S × E) ≃ₗ[ℝ] X := ((LinearEquiv.refl ℝ S).prodCongr b).trans
    (S.prodEquivOfIsCompl T hT)
  have hor (u : S) : e (u,0) = u.val := by
    change u.val + (b 0).val = u.val
    simp
  have tr : ∀ᶠ y in 𝓝 c, ∀ z, e (0,z) ∈ s.K y → z = 0 := by
    filter_upwards [s.transverse wo hc hT.disjoint] with y hy
    intro z hz
    have ht : e (0,z) ∈ T := T.add_mem T.zero_mem (b z).property
    exact congrArg Prod.snd (e.map_eq_zero_iff.mp (Submodule.disjoint_def.mp hy _ hz ht))
  have he := s.split_freeze wo hc e thin (fun u => (hor u).symm ▸ u.property) tr hf link
  obtain ⟨⟨d,z⟩,hh⟩ := e.surjective (x-c)
  have ex : c+e (d,z) = x := by rw [hh,add_sub_cancel]
  let u : S := ⟨v,hv⟩
  have ex' : c+e (d+u,z) = x+v := by
    rw [show (d+u,z) = (d,z) + (u,0) by simp,map_add,← add_assoc,ex,hor]
  exact (congrArg f ex'.symm).trans ((he _ _).trans ((he d z).symm.trans (congrArg f ex)))

end Atlas
end EDim
