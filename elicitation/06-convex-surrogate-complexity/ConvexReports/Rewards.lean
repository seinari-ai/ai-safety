import ConvexReports.Differences

/-!
# Exact dimension for a decision, in both senses

The experiment may omit any subset of the laws where the actions all tie,
and any subset of the boundary. We include a transport lemma to pass to
subexperiments, including zero-probability faces of a larger alphabet.
-/

noncomputable section
open Set Module
open scoped Classical
namespace ConvexReports

variable {A Y Z I K E : Type*} [Fintype Y] [Fintype Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : I → Vector Y} {Γ : I → Set A}

/-- One convex construction for both tasks and a lower bound on either one. -/
structure Exact (P : I → Vector Y) (Γ : I → Set A) (d : ℕ) : Prop where
  upper : BothVia P Γ (Coord d)
  lower : ∀ k, Via P Γ (Coord k) → d ≤ k

/-- Report coordinates do not matter for lower bounds. -/
theorem Exact.le [FiniteDimensional ℝ E] {d : ℕ} (he : Exact P Γ d) (h : Via P Γ E) :
    d ≤ finrank ℝ E := by
  exact he.lower _ (h.rebase (finBasis ℝ E).equivFun)

namespace Rewards

variable {R : A → Vector Y →ₗ[ℝ] ℝ} {p : Vector Y} {m : ℝ}

/-- Observed laws have fixed mass; every positive law with a nonconstant
reward vector occurs. -/
structure Rich (P : I → Vector Y) (R : A → Vector Y →ₗ[ℝ] ℝ) : Prop where
  total : ∀ i, ∑ y, P i y = 1
  contains : ∀ q : Vector Y, (∀ y, 0 < q y) → (∑ y, q y) = 1 → ¬tied R q →
    ∃ i, P i = q

abbrev Simplex (Y : Type*) [Fintype Y] := {p : Vector Y // (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1}

theorem full (R : A → Vector Y →ₗ[ℝ] ℝ) : Rich (fun i : Simplex Y => i.val) R :=
  ⟨fun i => i.property.2,fun q h hq _ => ⟨⟨q,fun y => (h y).le,hq⟩,rfl⟩⟩

abbrev Punctured (R : A → Vector Y →ₗ[ℝ] ℝ) :=
  {p : Vector Y // (∀ y, 0 < p y) ∧ (∑ y, p y) = 1 ∧ ¬tied R p}

theorem punctured (R : A → Vector Y →ₗ[ℝ] ℝ) : Rich (fun i : Punctured R => i.val) R :=
  ⟨fun i => i.property.2.1,fun q h hq he => ⟨⟨q,h,hq,he⟩,rfl⟩⟩

/-- A tie at any positive vector forces the full rank of differences. -/
theorem sharp [Fintype A] [Nonempty Y] (a : A) (hp : ∀ y, 0 < p y) (ht : tied R p)
    (hr : Rich P R) : Exact P (fun i => optimal R (P i)) (rank R a) := by
  refine ⟨upper one_pos hr.total a (fun _ => Subset.rfl),fun k h => ?_⟩
  let m := ∑ y, p y
  have hm : 0 < m := Finset.sum_pos (fun y _ => hp y) Finset.univ_nonempty
  let q := m⁻¹ • p
  have hs : ∑ y, q y = 1 := by
    simp only [q,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ hm.ne'
  have hq (y) : 0 < q y := mul_pos (inv_pos.mpr hm) (hp y)
  have ht' : tied R q := fun i j => by simp only [q,map_smul,ht i j]
  have hc := sees_of_full (P := P) hq ht' (by rw [hs]; exact hr.contains)
  simpa only [dim_coord] using lower a hq (hs ▸ one_pos : 0 < ∑ y, q y) ht' hc
    (fun _ => Subset.rfl) h

end Rewards

/-- Push an outcome mixture through a fixed channel `K`. Convex losses and
both notions of correctness pull back. -/
theorem Via.channel {Q : I → Vector Z} (h : Via P Γ E)
    (K : Z → Vector Y) (hk : ∀ z y, 0 ≤ K z y)
    (he : ∀ i y, ∑ z, Q i z * K z y = P i y) : Via Q Γ E := by
  let pull (L : Loss Y E) : Loss Z E := fun z => risk L (K z)
  have eq (L : Loss Y E) (i : I) : risk (pull L) (Q i) = risk L (P i) := by
    ext u
    simp only [pull,risk,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,he]
  obtain ⟨S,L,ψ,hL,hh⟩ := h
  have convex (z : Z) : ConvexOn ℝ S (pull L z) := by
    refine ⟨hL.convex,fun x hx y hy a b ha hb hab => ?_⟩
    simp only [pull,risk,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left
      ((hL.section_convex j).2 hx hy ha hb hab) (hk z j)).trans_eq (by
        simp only [smul_eq_mul]; ring)
  have heq (i : I) : risk (Domain.within S (pull L)) (Q i) = risk (Domain.within S L) (P i) :=
    funext fun u => congrFun (eq L i) u.val
  refine ⟨S,pull L,ψ,⟨hL.inhabited,hL.convex,convex⟩,?_⟩
  simpa only [Indirect,Best,Calibrated,FiniteRisk,heq] using hh

end ConvexReports
