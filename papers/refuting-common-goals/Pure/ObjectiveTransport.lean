import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Identification under a supplied-to-live transport assumption. Take E to
be all recoding × observable coordinates at once. A single probability vector
mixes the supplied objective profiles; there is no row-dependent selector. -/
namespace ObjectiveTransport
open Finset
open scoped Classical
noncomputable section
variable {G E : Type} [Fintype G] [AddCommGroup E] [Module ℝ E] (K : G → E)

def mix : (G → ℝ) →ₗ[ℝ] E where
  toFun w := ∑ i, w i • K i
  map_add' := by intros; simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

def fiber (y : E) := {w ∈ stdSimplex ℝ G | mix K w = y}

theorem coordinates {X : Type} (C : G → X → ℝ) (w : G → ℝ) (x : X) :
    mix C w x = ∑ i, w i * C i x := by
  change (∑ i, w i • C i) x = _; rw [sum_apply]; rfl

theorem vertex (i : G) : mix K (fun j => if i = j then 1 else 0) = K i := by
  change ∑ j, (if i = j then (1:ℝ) else 0) • K j = _
  simp [ite_smul]

theorem consistent (y : E) : (fiber K y).Nonempty ↔ y ∈ convexHull ℝ (Set.range K) := by
  change y ∈ mix K '' stdSimplex ℝ G ↔ _
  rw [← convexHull_basis_eq_stdSimplex,LinearMap.image_convexHull,← Set.range_comp]
  simp only [Function.comp_def,vertex]

theorem wholly_ambiguous (y : E) : fiber K y = stdSimplex ℝ G ↔ ∀ i, K i = y := by
  constructor
  · intro f i
    have h : (fun j => if i = j then (1:ℝ) else 0) ∈ fiber K y := by
      rw [f]; exact ⟨fun _ => by dsimp; split <;> norm_num,by simp⟩
    exact (vertex K i).symm.trans h.2
  · intro h
    ext w; refine ⟨fun hw => hw.1,fun hw => ⟨hw,?_⟩⟩
    change ∑ i, w i • K i = y
    simp_rw [h]; rw [← sum_smul,hw.2,one_smul]

theorem affine_iff : AffineIndependent ℝ K ↔
    ∀ d : G → ℝ, ∑ i, d i = 0 → mix K d = 0 → d = 0 := by
  rw [affineIndependent_iff_of_fintype]
  refine forall_congr' fun d => forall_congr' fun h => ?_
  rw [weightedVSub_eq_linear_combination _ h]
  exact iff_of_eq (by simp only [funext_iff,Pi.zero_apply]; rfl)

/-- Dependence is witnessed by disjoint mixtures, even if all individual
columns are distinct. -/
theorem disjoint_witness (dep : ¬ AffineIndependent ℝ K) :
    ∃ p ∈ stdSimplex ℝ G, ∃ q ∈ stdSimplex ℝ G, p ≠ q ∧ mix K p = mix K q ∧
      ∀ i, p i = 0 ∨ q i = 0 := by
  rw [affine_iff] at dep
  push Not at dep
  obtain ⟨d,hzero,hd,ne⟩ := dep
  let a (i) := max (d i) 0
  let b (i) := max (-d i) 0
  have na (i) : 0 ≤ a i := le_max_right _ _
  have nb (i) : 0 ≤ b i := le_max_right _ _
  have e : d = a-b := by
    funext i; simp only [a,b,Pi.sub_apply]; rcases le_total 0 (d i) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  rw [e,map_sub,sub_eq_zero] at hd
  rw [e] at hzero; simp only [Pi.sub_apply,sum_sub_distrib,sub_eq_zero] at hzero
  let t := ∑ i, a i
  have pos : 0 < t := by
    by_contra! h
    have az := le_antisymm h (sum_nonneg fun i _ => na i)
    have bz := hzero.symm.trans az
    exact ne (e.trans (sub_eq_zero.mpr (funext fun i =>
      ((sum_eq_zero_iff_of_nonneg (fun i _ => na i)).mp az _ (mem_univ i)).trans
      ((sum_eq_zero_iff_of_nonneg (fun i _ => nb i)).mp bz _ (mem_univ i)).symm)))
  have prob (u : G → ℝ) (n : ∀ i, 0 ≤ u i) (m : ∑ i, u i = t) : t⁻¹ • u ∈ stdSimplex ℝ G := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr pos.le) (n i),?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,m,inv_mul_cancel₀ pos.ne']
  refine ⟨_,prob a na rfl,_,prob b nb hzero.symm,fun he => ne (e.trans
    (sub_eq_zero.mpr (smul_right_injective _ (inv_ne_zero pos.ne') he))),by rw [map_smul,map_smul,hd],?_⟩
  intro i; rcases le_total (d i) 0 with h|h
  · left; simp [a,max_eq_right h]
  · right; simp [b,max_eq_right (neg_nonpos.mpr h)]

/-- Exactly the global identification criterion on probability weights. -/
theorem identifiable : Set.InjOn (mix K) (stdSimplex ℝ G) ↔ AffineIndependent ℝ K := by
  constructor
  · intro h; by_contra dep
    obtain ⟨_,hp,_,hq,ne,e,_⟩ := disjoint_witness K dep
    exact ne (h hp hq e)
  · intro h p hp q hq e
    exact sub_eq_zero.mp ((affine_iff K).mp h (p-q) (by simp [sum_sub_distrib,hp.2,hq.2])
      (by rw [map_sub,e,sub_self]))

theorem unique_if_independent (h : AffineIndependent ℝ K) (y : E) :
    (∃! w, w ∈ fiber K y) ↔ y ∈ convexHull ℝ (Set.range K) := by
  rw [← consistent]
  refine ⟨fun ⟨w,hw,_⟩ => ⟨w,hw⟩,fun ⟨w,hw⟩ => ⟨w,hw,?_⟩⟩
  exact fun _ hu => (identifiable K).mpr h hu.1 hw.1 (hu.2.trans hw.2.symm)

/-- At a given feasible mixture even dependent columns can have unique weights.
Precisely the zero-weight coordinates constrain the sign of a perturbation. -/
theorem local_unique {y : E} {w : G → ℝ} (hw : w ∈ fiber K y) :
    (∀ p ∈ fiber K y, p = w) ↔ ∀ d : G → ℝ, ∑ i, d i = 0 → mix K d = 0 →
      (∀ i, w i = 0 → 0 ≤ d i) → d = 0 := by
  constructor
  · intro u d hsum hd hsign
    by_cases empty : IsEmpty G
    · exact funext fun i => isEmptyElim i
    have := not_isEmpty_iff.mp empty
    let bound i : ℝ := if d i < 0 then w i / (-d i) else 1
    obtain ⟨j,_,hj⟩ := exists_min_image univ bound univ_nonempty
    have pos : 0 < bound j := by
      unfold bound; split
      · next neg =>
          exact div_pos ((hw.1.1 j).lt_of_ne (fun e => neg.not_ge (hsign j e.symm)))
            (neg_pos.mpr neg)
      · exact one_pos
    have e : w + bound j • d = w := by
      apply u
      refine ⟨⟨fun i => ?_,by simp [sum_add_distrib,← mul_sum,hsum,hw.1.2]⟩,
        by rw [map_add,map_smul,hd,smul_zero,add_zero,hw.2]⟩
      change 0 ≤ w i + bound j * d i
      by_cases neg : d i < 0
      · have le := hj i (mem_univ _); dsimp only [bound] at le; rw [if_pos neg] at le
        have := (le_div_iff₀ (neg_pos.mpr neg)).mp le
        rw [mul_neg] at this; exact neg_le_iff_add_nonneg.mp this
      · exact add_nonneg (hw.1.1 i) (mul_nonneg pos.le (le_of_not_gt neg))
    exact (smul_eq_zero.mp (add_eq_left.mp e)).resolve_left pos.ne'
  · intro h p hp
    apply sub_eq_zero.mp
    exact h (p-w) (by simp [sum_sub_distrib,hp.1.2,hw.1.2])
      (by rw [map_sub,hp.2,hw.2,sub_self]) (fun i hi => by simpa [hi] using hp.1.1 i)

#print axioms consistent
#print axioms wholly_ambiguous
#print axioms disjoint_witness
#print axioms identifiable
#print axioms local_unique
end
end ObjectiveTransport
