import Approx.Inball
import Mathlib.Analysis.LocallyConvex.Separation

/-! # From a ball touching the boundary to a supporting cut -/

noncomputable section
open Module Set
open scoped Classical
namespace ConvexReports.Approx.Inball
open Rewards Targets

variable {A Y : Type*} [Fintype A] [Fintype Y] {R : A → Vector Y →ₗ[ℝ] ℝ} {o : A} {ε : ℝ}

/-- A tie suffices: its coordinates may be zero. -/
theorem interior_exists (ht : 0 ∈ body R o) : (interior (body R o)).Nonempty := by
  let T := (diff R o).rangeRestrict
  have hc : Convex ℝ (body R o) := (convex_stdSimplex ℝ Y).linear_image T
  apply hc.interior_nonempty_iff_affineSpan_eq_top.mpr
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty
    ⟨_,subset_affineSpan ℝ _ ht⟩).mp
  rw [direction_affineSpan]
  apply Submodule.eq_top_iff'.mpr
  intro v
  obtain ⟨p,rfl⟩ := (show Function.Surjective T from
    LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict _)) v
  have hs (y : Y) : T (Pi.single y 1) ∈ vectorSpan ℝ (body R o) := by
    have hy : T (Pi.single y 1) ∈ body R o := ⟨_,(Reject.point y).property,rfl⟩
    simpa only [vsub_eq_sub,sub_zero] using vsub_mem_vectorSpan ℝ hy ht
  have he : (∑ y, p y • (Pi.single y 1 : Vector Y)) = p := by
    simp only [← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]
  rw [← he,map_sum]
  exact Submodule.sum_mem _ fun y _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hs y)

/-- One low-spread vector supports all atom values on the same side. -/
def cut (R : A → Vector Y →ₗ[ℝ] ℝ) (o : A) (r : ℝ) :=
  ∃ v : V R o, (∀ i j, v.val i - v.val j ≤ r) ∧ ∃ f : Dual ℝ (V R o), f ≠ 0 ∧
    ∀ x ∈ body R o, f x ≤ f v

theorem boundary [Nonempty Y] (hε : 0 ≤ ε) (h : ¬ inside R o ε) : cut R o ε := by
  have hc : Convex ℝ (body R o) := (convex_stdSimplex ℝ Y).linear_image _
  by_cases ht : 0 ∈ body R o
  · unfold inside at h
    push Not at h
    obtain ⟨v,hv,ho⟩ := h
    obtain ⟨f,hf,he⟩ := geometric_hahn_banach_of_nonempty_interior_point hc ho (interior_exists ht)
    exact ⟨v,hv,f.toLinearMap,fun hh => hf (ContinuousLinearMap.ext fun x => LinearMap.congr_fun hh x),he⟩
  have hclosed : IsClosed (body R o) := ((isCompact_stdSimplex ℝ Y).image
    (diff R o).rangeRestrict.continuous_of_finiteDimensional).isClosed
  obtain ⟨f,t,hf,hz⟩ := geometric_hahn_banach_closed_point hc hclosed ht
  have hn : f.toLinearMap ≠ 0 := by
    intro he
    have hr := (hf _ (show (diff R o).rangeRestrict (Reject.point (Classical.arbitrary Y)).val ∈
      body R o from ⟨_,(Reject.point _).property,rfl⟩)).trans hz
    have hh (v) : f v = 0 := LinearMap.congr_fun he v
    rw [hh,hh] at hr; exact lt_irrefl _ hr
  exact ⟨0,fun _ _ => by simpa using hε,f.toLinearMap,hn,fun x hx => ((hf x hx).trans hz).le⟩

end ConvexReports.Approx.Inball
