import ConvexReports.Square
import ConvexReports.Scalar

/-!
# Matching upper and lower bounds for finite actions

The same least squares construction works with ties, arbitrary reward vectors,
and a continuous reconstruction of the action gaps. Only gaps relative to a
reference action need to be predicted.
-/

noncomputable section
open Set Module Topology Filter
open scoped Classical
namespace ConvexReports

variable {Y I A K : Type*} [Fintype Y] [Fintype A] [Nonempty A] [Fintype K]
    {P : I → Vector Y} {Γ : I → Set A} {m : ℝ}

/-- Maximizing actions with all ties allowed. -/
def winners (z : A → ℝ) : Set A := {a | ∀ b, z b ≤ z a}

omit [Fintype A] [Nonempty A] in
theorem strict_winners {z : A → ℝ} {a : A} (h : ∀ b, b ≠ a → z b < z a) :
    winners z = {a} := by
  ext b
  exact ⟨fun hb => by_contra fun hn => (h b hn).not_ge (hb a),fun hb j => by
    rw [mem_singleton_iff] at hb
    rw [hb]
    exact (eq_or_ne j a).elim (fun h' => by rw [h']) (fun h' => (h j h').le)⟩

/-- The optimizer of any continuous finite list of scores is locally correct
for the set of maximizing actions at the anchor. -/
theorem choose_winner {E : Type*} [TopologicalSpace E] (z : E → A → ℝ)
    (hc : ∀ a, Continuous (fun u => z u a)) :
    ∃ ψ : E → A, ∀ x : E, ∀ᶠ u in 𝓝 x, ψ u ∈ winners (z x) := by
  choose ψ _ hψ using fun x => Finset.univ.exists_max_image (z x) Finset.univ_nonempty
  refine ⟨ψ,fun x => ?_⟩
  have h : ∀ᶠ u in 𝓝 x, ∀ a b, z x a < z x b → z u a < z u b := by
    exact eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun hab =>
      (isOpen_lt (hc a) (hc b)).mem_nhds hab
  exact h.mono fun u hu b => le_of_not_gt fun hlt => (hu _ _ hlt).not_ge
    (hψ u b (Finset.mem_univ _))

theorem reward_upper (hm : 0 < m) (hP : ∀ i, ∑ y, P i y = m)
    (f : K → Vector Y →ₗ[ℝ] ℝ) (z : Vector K → A → ℝ)
    (hc : ∀ a, Continuous (fun u => z u a))
    (hΓ : ∀ i, winners (z (fun k => f k (P i))) ⊆ Γ i) : BothVia P Γ (Vector K) := by
  obtain ⟨ψ,hψ⟩ := choose_winner z hc
  exact linear_upper hm hP f ψ fun i => (hψ _).mono fun _ hu => hΓ i hu

abbrev Others (a : A) := {b : A // b ≠ a}

omit [Nonempty A] in
theorem others_dim (a : A) : finrank ℝ (Vector (Others a)) = Fintype.card A - 1 := by
  rw [finrank_pi]
  exact (Fintype.card_subtype_compl (fun b => b = a)).trans (by rw [Fintype.card_subtype_eq])

/-- A universal upper bound for expected rewards on constant-mass laws. -/
theorem relative_upper (hm : 0 < m) (hP : ∀ i, ∑ y, P i y = m) (a : A)
    (R : A → Vector Y →ₗ[ℝ] ℝ) (hΓ : ∀ i, winners (fun j => R j (P i)) ⊆ Γ i) :
    BothVia P Γ (Vector (Others a)) := by
  let f (j : Others a) := R j.val - R a
  let z (u : Vector (Others a)) (j : A) := if h : j ≠ a then u ⟨j,h⟩ else 0
  have hc (j : A) : Continuous (fun u => z u j) := by
    by_cases h : j ≠ a
    · simpa [z,h] using (continuous_apply (⟨j,h⟩ : Others a) :
        Continuous (fun u : Vector (Others a) => u ⟨j,h⟩))
    · simp only [z,dif_neg h]; exact continuous_const
  have he (p : Vector Y) (j : A) : z (fun k => f k p) j = R j p - R a p := by
    by_cases h : j = a <;> simp [z,f,h]
  refine reward_upper hm hP f z hc (fun i j hj => hΓ i (fun k => ?_))
  have h := hj k
  rw [he,he] at h
  exact sub_le_sub_iff_right _ |>.mp h

/-- Classification upper bound, valid on the complete simplex. -/
theorem mode_upper [Nonempty Y] {Γ : I → Set Y} (hm : 0 < m) (hP : ∀ i, ∑ y, P i y = m)
    (a : Y) (hΓ : ∀ i, winners (P i) ⊆ Γ i) : BothVia P Γ (Vector (Others a)) :=
  relative_upper hm hP a LinearMap.proj hΓ

namespace Bands

variable [Nonempty Y] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

omit [Nonempty Y] in
theorem mode (i : Law Y) : winners i.p = {i.w} := strict_winners i.valid.2.2.1

theorem upper (a : Y) : BothVia (Law.p (Y := Y)) (fun i => {i.w}) (Vector (Others a)) :=
  mode_upper mass_pos Law.fixed a (fun i => (mode i).subset)

theorem lower (h : Via (Law.p (Y := Y)) (fun i => {i.w}) E) :
    Fintype.card Y - 1 ≤ finrank ℝ E := by
  rw [← dim (Y := Y)]
  exact (radial Y).rank h

theorem finite [Finite I] [Nonempty I] (f : I → Law Y) :
    BothVia (fun i => (f i).p) (fun i => {(f i).w}) ℝ := by
  refine finite_scalar mass_pos (fun i => (f i).fixed) (fun i => ⟨(f i).w,fun j h => ?_⟩)
  rw [← mode,← h,mode]
  exact mem_singleton _

/-- Zero report coordinates are impossible even for arbitrary, nonconvex
scores, since a link out of a singleton would have to be constant. -/
theorem nonconstant {I : Type*} {w : I → Y} {P : I → Vector Y} (hY : 1 < Fintype.card Y)
    (hr : Radial P (fun i => {w i}) (center Y) (total Y).ker.subtype) :
    ¬ ∃ a, ∀ i, a = w i := by
  have h : 0 < finrank ℝ (total Y).ker := by rw [dim]; omega
  have _ : Nontrivial (total Y).ker := finrank_pos_iff.mp h
  obtain ⟨x,hx⟩ := exists_ne (0 : (total Y).ker)
  obtain ⟨i,j,_,_,_,_,_,_,hd⟩ := hr.both x hx
  rintro ⟨_,ha⟩
  exact disjoint_singleton.mp hd ((ha i).symm.trans (ha j))

end Bands
end ConvexReports
