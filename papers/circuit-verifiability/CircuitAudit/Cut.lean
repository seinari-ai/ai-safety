import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push

/-! Two-channel sampling. We prove the rank form of Edmonds' intersection
 theorem by deletion and contraction, then solve the cardinality-constrained
 sum-of-ranks problem. No representability assumption in this file. -/
namespace CircuitAudit
open Finset

structure Rank (X : Type) [DecidableEq X] where
  r : Finset X → ℕ
  zero : r ∅ = 0
  mono : ∀ {S T}, S ⊆ T → r S ≤ r T
  step : ∀ e S, r (insert e S) ≤ r S + 1
  submod : ∀ S T, r (S ∩ T) + r (S ∪ T) ≤ r S + r T

namespace Rank
variable {X : Type} [DecidableEq X] (a b : Rank X)

theorem card_bound (S : Finset X) : a.r S ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [a.zero]
  | @insert e S he ih => rw [card_insert_of_notMem he]; exact (a.step e S).trans (by omega)

def afterSet (H : Finset X) : Rank X where
  r S := a.r (H ∪ S) - a.r H
  zero := by simp
  mono h := Nat.sub_le_sub_right (a.mono (union_subset_union (Subset.refl H) h)) _
  step x S := by
    rw [show H ∪ insert x S = insert x (H ∪ S) by ext; simp]
    have := a.step x (H ∪ S)
    omega
  submod S T := by
    have h := a.submod (H ∪ S) (H ∪ T)
    rw [show (H ∪ S) ∩ (H ∪ T) = H ∪ (S ∩ T) by ext; simp; tauto,
        show (H ∪ S) ∪ (H ∪ T) = H ∪ (S ∪ T) by ext; simp; tauto] at h
    have m : ∀ U : Finset X, a.r H ≤ a.r (H ∪ U) := fun U => a.mono subset_union_left
    have := m (S ∩ T)
    have := m (S ∪ T)
    omega

def contract (e : X) := a.afterSet {e}

@[simp] theorem contract_r (e : X) (S : Finset X) :
    (a.contract e).r S = a.r (insert e S) - a.r {e} := by simp [contract, afterSet]

theorem growth (e : X) (S : Finset X) : a.r (insert e S) ≤ a.r S + a.r {e} := by
  have h := a.submod S {e}
  rw [show S ∪ {e} = insert e S by ext; simp] at h
  omega

/-- If deletion cannot pay for the cut, contraction can. The crossed
 partitions `D ∩ U` and `{e} ∪ D ∪ U` are cuts of the original ground set. -/
theorem intersection (S : Finset X) (k : ℕ)
    (h : ∀ U ⊆ S, k ≤ a.r U + b.r (S \ U)) :
    ∃ I ⊆ S, I.card = k ∧ a.r I = k ∧ b.r I = k := by
  induction S using Finset.induction_on generalizing a b k with
  | empty =>
    have hh := h ∅ (by simp)
    simp [a.zero, b.zero] at hh
    exact ⟨∅, by simp [hh, a.zero, b.zero]⟩
  | @insert e S he ih =>
    by_cases hd : ∀ D ⊆ S, k ≤ a.r D + b.r (S \ D)
    · obtain ⟨I, hi, hi'⟩ := ih a b k hd
      exact ⟨I, hi.trans (subset_insert _ _), hi'⟩
    push Not at hd
    obtain ⟨D, hd, hsmall⟩ := hd
    have heD : e ∉ D := fun h => he (hd h)
    have h₁ := h (insert e D) (insert_subset_insert e hd)
    have h₂ := h D (hd.trans (subset_insert _ _))
    rw [show insert e S \ insert e D = S \ D by ext; simp; grind] at h₁
    rw [show insert e S \ D = insert e (S \ D) by ext; simp; grind] at h₂
    have nea : a.r {e} = 1 := by have := a.growth e D; have := a.card_bound {e}; simp at this; omega
    have neb : b.r {e} = 1 := by have := b.growth e (S \ D); have := b.card_bound {e}; simp at this; omega
    have hc : ∀ U ⊆ S, k - 1 ≤ (a.contract e).r U + (b.contract e).r (S \ U) := by
      intro U hu
      have ha := a.submod D (insert e U)
      have hb := b.submod (S \ D) (insert e (S \ U))
      have p := h (D ∩ insert e U) (by grind)
      have q := h (D ∪ insert e U) (by grind)
      rw [show insert e S \ (D ∩ insert e U) = (S \ D) ∪ insert e (S \ U) by ext; simp; grind] at p
      rw [show insert e S \ (D ∪ insert e U) = (S \ D) ∩ insert e (S \ U) by ext; simp; grind] at q
      simp only [contract_r, nea, neb]
      omega
    obtain ⟨I, hi, hi', ha, hb⟩ := ih _ _ _ hc
    have hei : e ∉ I := fun h => he (hi h)
    refine ⟨insert e I, insert_subset_insert e hi, ?_⟩
    rw [card_insert_of_notMem hei]
    simp only [contract_r, nea, neb] at ha hb
    have := a.mono (show {e} ⊆ insert e I by simp)
    have := b.mono (show {e} ⊆ insert e I by simp)
    omega

theorem split_bound {T F : Finset X} (ht : T ⊆ F) (U : Finset X) :
    a.r T + b.r T ≤ T.card + a.r U + b.r (F \ U) := by
  have ha := a.submod (T ∩ U) (T \ U)
  have hb := b.submod (T ∩ U) (T \ U)
  have e : T ∩ U ∪ T \ U = T := by ext; simp; tauto
  rw [e] at ha hb
  have := a.mono (show T ∩ U ⊆ U by simp)
  have := b.mono (show T \ U ⊆ F \ U by grind)
  have := a.card_bound (T \ U)
  have := b.card_bound (T ∩ U)
  have := card_sdiff_add_card_inter T U
  omega

private theorem adds {T F : Finset X} (ht : T ⊆ F) (gain : a.r T < a.r F) :
    ∃ e ∈ F, a.r T < a.r (insert e T) := by
  by_contra! bad
  have all : ∀ S ⊆ F, a.r (S ∪ T) ≤ a.r T := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert e S _ ih =>
      intro he
      have := bad e (he (mem_insert_self _ _))
      have := ih ((subset_insert e S).trans he)
      have := a.mono (show T ⊆ (insert e T) ∩ (S ∪ T) by grind)
      have hs := a.submod (insert e T) (S ∪ T)
      rw [show insert e T ∪ (S ∪ T) = insert e S ∪ T by ext; simp; tauto] at hs
      omega
  have hh := all F (by simp)
  rw [union_eq_left.mpr ht] at hh
  omega

private theorem extend (F T : Finset X) (ht : T ⊆ F) (p g : ℕ)
    (fit : T.card ≤ p) (enough : g ≤ a.r F + b.r F)
    (potential : g + T.card ≤ p + a.r T + b.r T) :
    ∃ S ⊆ F, S.card ≤ p ∧ g ≤ a.r S + b.r S := by
  let good := F.powerset.filter fun S => S.card ≤ p ∧ g + S.card ≤ p + a.r S + b.r S
  obtain ⟨S, hs, hmax⟩ := good.exists_max_image Finset.card
    ⟨T, mem_filter.mpr ⟨mem_powerset.mpr ht, fit, potential⟩⟩
  obtain ⟨hsf, hsp, hsg⟩ := mem_filter.mp hs
  have hs' := mem_powerset.mp hsf
  refine ⟨S, hs', hsp, ?_⟩
  by_contra! small
  have add : ∃ e ∈ F, a.r S + b.r S < a.r (insert e S) + b.r (insert e S) := by
    rcases (show a.r S < a.r F ∨ b.r S < b.r F by omega) with h|h
    · obtain ⟨e, he, hg⟩ := a.adds hs' h
      exact ⟨e, he, by have := b.mono (subset_insert e S); omega⟩
    · obtain ⟨e, he, hg⟩ := b.adds hs' h
      exact ⟨e, he, by have := a.mono (subset_insert e S); omega⟩
  obtain ⟨e, he, hg⟩ := add
  have hne : e ∉ S := by intro h; rw [insert_eq_of_mem h] at hg; omega
  have hh := card_insert_of_notMem hne
  have := hmax (insert e S) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hs'), by omega⟩)
  omega

/-- The gain from up to `p` paired observations is exactly the minimum
 of the two capacity bounds and the partition bounds. -/
theorem paired_sampling (F : Finset X) (p g : ℕ) :
    (∃ T ⊆ F, T.card ≤ p ∧ g ≤ a.r T + b.r T) ↔
    g ≤ 2*p ∧ g ≤ a.r F + b.r F ∧ ∀ U ⊆ F, g ≤ p + a.r U + b.r (F \ U) := by
  constructor
  · rintro ⟨T, ht, hc, hg⟩
    refine ⟨by have := a.card_bound T; have := b.card_bound T; omega,
      hg.trans (Nat.add_le_add (a.mono ht) (b.mono ht)), ?_⟩
    intro U _
    have := a.split_bound b ht U
    omega
  · rintro ⟨h₂, hr, hc⟩
    obtain ⟨I, hi, hi', ha, hb⟩ := a.intersection b F (g-p) fun U hu => by have := hc U hu; omega
    exact a.extend b F I hi p g (by omega) hr (by omega)

end Rank
end CircuitAudit
