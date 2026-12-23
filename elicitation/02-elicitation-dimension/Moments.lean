import Polynomial

/-! # Transfer to moment images of general convex law classes

The ambient space of laws can be infinite-dimensional and the law class can
include its boundary. No continuity of affine functionals on it is required.
Any interior point of the moment image admits a local affine section lifted
from a simplex of laws. This converts one germ bound into a global bound on
all reports, including reports that distinguish laws with the same moments.
-/
noncomputable section
open Set Module Filter
open scoped Topology Classical
namespace EDim

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {A ι : Type*}
    {C : Set E} {U : Set X} {G : X → A} {k : ℕ}

/-- Precomposition of the score and every equation, valid on arbitrary sets. -/
theorem Feasible.affine (h : Feasible U G k) (T : E →ᵃ[ℝ] X) (sub : MapsTo T C U) :
    Feasible C (G ∘ T) k := by
  obtain ⟨s⟩ := h
  have e (x : E) : T.linear x + T 0 = T x := (congrFun T.decomp x).symm
  refine ⟨⟨s.report ∘ T,fun r => (s.a r).comp T.linear,fun r => s.a r (T 0) + s.b r,
    fun r => (s.V r).comp T.linear,fun r => s.V r (T 0) + s.c r,?_,?_,
    fun x hx y hy => s.link _ (sub hx) _ (sub hy)⟩⟩
  · intro x hx y hy ne
    simp only [LinearMap.comp_apply,Function.comp_apply,← add_assoc,← map_add,e]
    exact s.truth _ (sub hx) _ (sub hy) ne
  · intro x hx y hy
    simp only [LinearMap.comp_apply,Function.comp_apply,← add_assoc,← map_add,e]
    exact s.identify _ (sub hx) _ (sub hy)

variable [FiniteDimensional ℝ X] {T : E →ᵃ[ℝ] X} {x : X}

/-- Pick preimages of simplex vertices in the law class, then interpolate. -/
theorem moment_section (hc : Convex ℝ C) (hx : x ∈ interior (T '' C)) :
    ∃ (j : X →ᵃ[ℝ] E) (W : Set X), (∀ y, T (j y) = y) ∧
      x ∈ W ∧ IsOpen W ∧ Convex ℝ W ∧ MapsTo j W C := by
  obtain ⟨b,hb,hs⟩ := exists_mem_interior_convexHull_affineBasis (mem_interior_iff_mem_nhds.mp hx)
  have pre (i) : ∃ p ∈ C, T p = b i := hs (subset_convexHull ℝ _ (mem_range_self i))
  choose p hp hT using pre
  let j := (Finset.univ.affineCombination ℝ p).comp b.coords
  have onbasis (i) : j (b i) = p i := by
    apply Finset.affineCombination_of_eq_one_of_eq_zero _ _ _ (Finset.mem_univ i)
    · simp
    · intro l _ ne
      simp [ne]
  have eq : T.comp j = AffineMap.id ℝ X := by
    apply AffineMap.ext_on b.tot
    rintro _ ⟨i,rfl⟩
    rw [AffineMap.comp_apply,onbasis,hT,AffineMap.id_apply]
  refine ⟨j,_,fun y => DFunLike.congr_fun eq y,hb,isOpen_interior,
    (convex_convexHull ℝ _).interior,?_⟩
  have incl : j '' convexHull ℝ (range b) ⊆ C := by
    rw [j.image_convexHull]
    apply convexHull_min _ hc
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    rw [onbasis]
    exact hp i
  exact fun y hy => incl ⟨y,interior_subset hy,rfl⟩

/-- A scheme on laws already pays for the germ at any interior moment. -/
theorem moment_lower (hc : Convex ℝ C) (hx : x ∈ interior (T '' C))
    (h : Feasible C (G ∘ T) k) : germ G x ≤ k := by
  obtain ⟨j,W,hj,hw,wo,wc,sub⟩ := moment_section hc hx
  have he : (G ∘ T) ∘ j = G := funext fun y => congrArg G (hj y)
  exact Local.bound ⟨W,hw,wo,wc,he ▸ h.affine j sub⟩

/-- Exact cost for a polynomial of affine moments on any convex law class
whose moment image has full affine hull. -/
theorem moments_cost (hc : Convex ℝ C) (rich : affineSpan ℝ (T '' C) = ⊤)
    {P : X → ι → ℝ} (hp : ∀ i, Algebraic X fun x => P x i) :
    cost C (P ∘ T) = finrank ℝ (rows univ P) := by
  obtain ⟨x,hx⟩ := (hc.affine_image T).interior_nonempty_iff_affineSpan_eq_top.mpr rich
  have h := (cost_works univ P).affine T (mapsTo_univ T C)
  have witness : Feasible C (P ∘ T) (cost C (P ∘ T)) :=
    Nat.sInf_mem (s := {k | Feasible C (P ∘ T) k}) ⟨_,h⟩
  exact le_antisymm (h.bound.trans_eq (polynomial_cost isOpen_univ convex_univ univ_nonempty
    (subset_univ _) hp)) ((polynomial_germ hp x).symm.trans_le (moment_lower hc hx witness))

end EDim
