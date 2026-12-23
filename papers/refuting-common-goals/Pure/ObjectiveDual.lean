import Pure.ObjectiveRejection
import Mathlib.Analysis.Convex.Cone.Dual

/-! Sparse dual certificates. A verifier checks nonnegative multipliers
and one strictly negative weighted slack per goal. It need not optimize
over the simplex. -/
namespace ObjectiveTransport
open Finset
noncomputable section
variable {G X : Type} [Fintype G]

def certificate (C : X → G → ℝ) (b : X → ℝ) (I : Finset X) :=
  ∃ t : ↥I → ℝ, (∀ j, 0 ≤ t j) ∧ ∀ i, (∑ j, t j * (b j - C j i)) < 0

/-- Farkas' alternative applied to the compact set of attainable slack vectors. -/
theorem verify (C : X → G → ℝ) (b : X → ℝ) (I : Finset X) :
    certificate C b I ↔ ¬ ∃ p ∈ stdSimplex ℝ G, ∀ x ∈ I, mix (C x) p ≤ b x := by
  classical
  let S (i : G) (j : ↥I) := b j - C j i
  have slack (p : G → ℝ) (hp : p ∈ stdSimplex ℝ G) :
      (∀ x ∈ I, mix (C x) p ≤ b x) ↔ 0 ≤ mix S p := by
    have eq (j : ↥I) : mix S p j = b j - mix (C j) p := by
      rw [coordinates]; simp only [S,mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul]; rfl
    exact ⟨fun h j => (eq j).symm ▸ sub_nonneg.mpr (h j j.2),fun h x hx =>
      sub_nonneg.mp ((h ⟨x,hx⟩).trans_eq (eq ⟨x,hx⟩))⟩
  constructor
  · rintro ⟨t,ht,strict⟩ ⟨p,hp,h⟩
    have hn : 0 ≤ ∑ j, t j * mix S p j := sum_nonneg fun j _ => mul_nonneg (ht j) ((slack p hp).mp h j)
    simp_rw [coordinates,mul_sum,mul_left_comm (t _) (p _)] at hn
    rw [sum_comm] at hn; simp_rw [← mul_sum] at hn
    obtain ⟨i,hi,pi⟩ := (sum_pos_iff_of_nonneg (s := univ) (fun i _ => hp.1 i)).mp
      (show 0 < ∑ i, p i from zero_lt_one.trans_eq hp.2.symm)
    have neg := sum_lt_sum (s := univ) (g := fun _ => (0:ℝ))
      (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hp.1 j) (strict j).le)
      ⟨i,hi,mul_neg_of_pos_of_neg pi (strict i)⟩
    rw [sum_const_zero] at neg; exact neg.not_ge hn
  intro no
  let cone := ProperCone.positive ℝ (↥I → ℝ)
  have dis : Disjoint (mix S '' stdSimplex ℝ G) (cone : Set (↥I → ℝ)) := by
    rw [Set.disjoint_left]; rintro _ ⟨p,hp,rfl⟩ h
    exact no ⟨p,hp,(slack p hp).mpr (ProperCone.mem_positive.mp h)⟩
  obtain ⟨f,nonneg,strict⟩ := cone.hyperplane_separation
    ((convex_stdSimplex ℝ G).linear_image (mix S))
    ((isCompact_stdSimplex ℝ G).image (mix S).continuous_of_finiteDimensional) dis
  refine ⟨fun j => f (Pi.single j 1),fun j => nonneg _
    (ProperCone.mem_positive.mpr (Pi.single_nonneg.mpr zero_le_one)),fun i => ?_⟩
  have n := strict (S i) ⟨(fun k => if i = k then 1 else 0),⟨fun j => by dsimp; split <;> norm_num,by simp⟩,vertex S i⟩
  have e : ∑ j, S i j • (Pi.single j (1:ℝ) : ↥I → ℝ) = S i := by
    funext j; simp [Finset.sum_apply,Pi.single_apply]
  rw [← e,map_sum] at n
  simp only [map_smul,smul_eq_mul] at n
  simpa only [S,mul_comm] using n

theorem dual_rejection (C : X → G → ℝ) (b : X → ℝ) :
    (¬ ∃ p ∈ stdSimplex ℝ G, ∀ x, mix (C x) p ≤ b x) ↔
    ∃ I : Finset X, I.card ≤ Fintype.card G ∧ certificate C b I := by
  rw [reject]; simp_rw [verify]; push Not; rfl

#print axioms verify
#print axioms dual_rejection
end
end ObjectiveTransport
