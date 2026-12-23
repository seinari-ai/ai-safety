import Pure.ObjectiveTransport
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A failed common mixture over K goals admits a rejection certificate
using at most K constraints, even over infinitely many tests. Project away
one probability coordinate before applying compact Helly. -/
namespace ObjectiveTransport
open Finset Module
noncomputable section
variable {G X : Type} [Fintype G]

/-- Closed convex constraints can be single observations or whole blocks. -/
theorem compact_fit (F : X → Set (G → ℝ)) (cv : ∀ x, Convex ℝ (F x))
    (cl : ∀ x, IsClosed (F x)) :
    (∃ p ∈ stdSimplex ℝ G, ∀ x, p ∈ F x) ↔
    ∀ I : Finset X, I.card ≤ Fintype.card G → ∃ p ∈ stdSimplex ℝ G, ∀ x ∈ I, p ∈ F x := by
  classical
  constructor
  · rintro ⟨p,hp,fit⟩ I _; exact ⟨p,hp,fun x _ => fit x⟩
  intro small
  obtain ⟨p₀,hp₀,_⟩ := small ∅ (by simp)
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨p₀,hp₀,fun x => isEmptyElim x⟩
  | inr h =>
    obtain ⟨x₀⟩ := h
    have ng : Nonempty G := by
      by_contra! no; simpa using hp₀.2
    obtain ⟨g⟩ := ng
    let J := univ.erase g
    let D := LinearMap.funLeft ℝ ℝ (Subtype.val : ↥J → G)
    have inj : Set.InjOn D (stdSimplex ℝ G) := by
      intro p hp q hq eq
      have off (i : G) (hi : i ≠ g) : p i = q i := congrFun eq ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩
      funext i; by_cases same : i = g
      · subst i
        have es : ∑ j ∈ J, p j = ∑ j ∈ J, q j := sum_congr rfl fun j hj => off j (mem_erase.mp hj).1
        apply add_left_cancel (a := ∑ j ∈ J, p j)
        calc
          _ = 1 := (sum_erase_add univ p (mem_univ g)).trans hp.2
          _ = _ := by rw [es]; exact ((sum_erase_add univ q (mem_univ g)).trans hq.2).symm
      exact off i same
    have bound : finrank ℝ (↥J → ℝ) + 1 = Fintype.card G := by
      rw [finrank_pi,Fintype.card_coe,show J = univ.erase g from rfl,card_erase_add_one (mem_univ g),card_univ]
    let H x := stdSimplex ℝ G ∩ F x
    have all : (⋂ x, D '' H x).Nonempty := by
      apply Convex.helly_theorem_compact' (𝕜 := ℝ)
      · exact fun x => ((convex_stdSimplex ℝ G).inter (cv x)).linear_image D
      · exact fun x => ((isCompact_stdSimplex ℝ G).inter_right (cl x)).image D.continuous_of_finiteDimensional
      intro I hI
      obtain ⟨p,hp,fit⟩ := small I (hI.trans_eq bound)
      exact ⟨D p,Set.mem_iInter₂.mpr fun x hx => ⟨p,⟨hp,fit x hx⟩,rfl⟩⟩
    obtain ⟨v,hv⟩ := all
    obtain ⟨p,hp,ep⟩ := Set.mem_iInter.mp hv x₀
    refine ⟨p,hp.1,fun x => ?_⟩
    obtain ⟨q,hq,eq⟩ := Set.mem_iInter.mp hv x
    rw [inj hp.1 hq.1 (ep.trans eq.symm)]; exact hq.2

/-- Orient a row as ≤; a lower bound is a row with negated coefficients. -/
theorem reject (C : X → G → ℝ) (b : X → ℝ) :
    (¬ ∃ p ∈ stdSimplex ℝ G, ∀ x, mix (C x) p ≤ b x) ↔
    ∃ I : Finset X, I.card ≤ Fintype.card G ∧
      ∀ p ∈ stdSimplex ℝ G, ∃ x ∈ I, b x < mix (C x) p := by
  have h := compact_fit (fun x => {p | mix (C x) p ≤ b x})
    (fun x => convex_halfSpace_le (mix (C x)).isLinear _) (fun x =>
      isClosed_le (mix (C x)).continuous_of_finiteDimensional continuous_const)
  simp only [Set.mem_ofPred_eq] at h
  rw [h]; push Not; rfl

#print axioms compact_fit
#print axioms reject
end
end ObjectiveTransport
