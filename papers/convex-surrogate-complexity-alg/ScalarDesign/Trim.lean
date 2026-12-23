import ScalarDesign.Sign
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Fintype.Powerset

/-! At a d-dimensional decision threshold, keep the (d+1)-vertex faces of
every listed convex hull. A collision after measurement always survives. -/

open Set Module ConvexReports Caratheodory
open scoped Classical
noncomputable section
namespace ScalarDesign.Center
variable {Y K J I : Type*} [Fintype K]

def trim (v : J → I → V Y) (d : ℕ) : Set (V Y) :=
  ⋃ j, ⋃ t : {t : Finset I // t.card ≤ d+1}, convexHull ℝ (v j '' (t.val : Set I))

theorem subset (v : J → I → V Y) (d : ℕ) : trim v d ⊆ patches v := by
  intro q hq
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  obtain ⟨t,ht⟩ := mem_iUnion.mp hj
  exact mem_iUnion.mpr ⟨j,convexHull_mono (image_subset_range _ _) ht⟩

theorem trim_compact [Finite J] [Fintype I] [Fintype Y] (v : J → I → V Y) (d : ℕ) :
    IsCompact (trim v d) :=
  isCompact_iUnion fun j => isCompact_iUnion fun t =>
    ((t.val.finite_toSet).image (v j)).isCompact_convexHull ℝ

/-- Equality of the entire projected sets, for *every* d-dimensional measurement. -/
theorem projected (v : J → I → V Y) (F : V Y →ₗ[ℝ] V K) :
    F '' trim v (Fintype.card K) = F '' patches v := by
  apply Set.Subset.antisymm (image_mono (subset v _))
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  have h : F q ∈ convexHull ℝ (range (F ∘ v j)) := by
    rw [range_comp,← LinearMap.image_convexHull]
    exact ⟨q,hj,rfl⟩
  let T := minCardFinsetOfMemConvexHull h
  have hm : F q ∈ convexHull ℝ (T : Set (V K)) := mem_minCardFinsetOfMemConvexHull h
  have ha : T.card ≤ Fintype.card K + 1 := by
    have hb := (affineIndependent_minCardFinsetOfMemConvexHull h).card_le_finrank_succ
    have hm : Fintype.card T ≤ finrank ℝ (V K) + 1 := hb.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa [V,finrank_pi,Fintype.card_coe] using hm
  have hx (u : T) : ∃ i : I, F (v j i) = u.val :=
    minCardFinsetOfMemConvexHull_subseteq h u.property
  choose a he using hx
  let t := T.attach.image a
  have hc : t.card ≤ Fintype.card K + 1 :=
    (Finset.card_image_le.trans (Finset.card_attach.le.trans ha))
  have ht : (T : Set (V K)) ⊆ F '' (v j '' (t : Set I)) := by
    intro u hu
    let w : T := ⟨u,hu⟩
    exact ⟨_,⟨a w, Finset.mem_image.mpr ⟨w,Finset.mem_attach _ _,rfl⟩,rfl⟩,he w⟩
  have hi := convexHull_mono ht hm
  rw [← F.image_convexHull] at hi
  obtain ⟨p,hp,heq⟩ := hi
  exact ⟨p,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨⟨t,hc⟩,hp⟩⟩,heq⟩

theorem trim_iff (v : J → I → V Y) (p : V Y) :
    Avoids p (trim v (Fintype.card K)) K ↔ Avoids p (patches v) K := by
  constructor
  · rintro ⟨F,hF⟩
    refine ⟨F,fun q hq he => ?_⟩
    have h : F p ∈ F '' trim v (Fintype.card K) := (projected v F).symm ▸
      (show F p ∈ F '' patches v from ⟨q,hq,he⟩)
    obtain ⟨x,hx,he'⟩ := h
    exact hF x hx he'
  rintro ⟨F,hF⟩
  exact ⟨F,fun q hq => hF q (subset v _ hq)⟩

open Sign

theorem small_reduction [Fintype I] [Fintype J] [Nonempty I] {s : J → I → ℝ}
    (hs : ∀ j i, s j i = 1 ∨ s j i = -1) :
    CalibratesVia (law (center _) (trim (row s) (Fintype.card K))) (truth _) (V K) ↔ Cells s K := by
  have hm : (0 : ℝ) < ∑ y, center (I ⊕ J) y := by
    apply Finset.sum_pos (fun _ _ => by norm_num [Sign.center]) Finset.univ_nonempty
  exact (iff_avoids (fun _ => by norm_num [Sign.center])
    (fun q hq => in_patch hs q (subset (row s) _ hq)) hm rfl
    (fun q hq => eq_mass s q (subset (row s) _ hq)) (trim_compact (row s) _)).trans
      ((trim_iff _ _).trans (avoids_iff s))

end ScalarDesign.Center
