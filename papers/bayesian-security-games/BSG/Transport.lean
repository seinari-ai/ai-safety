module

public import BSG.ProfileSpec
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! The cut argument used for both searches. If a set of sites has strictly
greater load everywhere in the first assignment, some buyer sends mass into
it in the first assignment and outside it in the second. -/

@[expose] public section

namespace BSG
open Arxiv.«2610.08796»

structure Assignment (g : GameInput) (q : MatrixQ) : Prop where
  nonneg : ∀ (i : Fin g.numTypes) (j : Fin g.numTargets), 0 ≤ entry q i j
  row : ∀ i : Fin g.numTypes, (∑ j : Fin g.numTargets, entry q i j) = g.prior i

variable {g : GameInput} {q r : MatrixQ}

abbrev mass (g : GameInput) (q : MatrixQ) (j : Fin g.numTargets) := load g.numTypes q j

theorem Assignment.mass_nonneg (a : Assignment g q) (j : Fin g.numTargets) :
    0 ≤ mass g q j := Finset.sum_nonneg fun i _ => a.nonneg i j

theorem Assignment.mass_sum (a : Assignment g q) (v : g.Valid) :
    ∑ j, mass g q j = 1 := by
  unfold mass load
  rw [Finset.sum_comm]
  simp only [a.row]
  exact v.2.2.1

theorem Assignment.mass_le (a : Assignment g q) (v : g.Valid) (j : Fin g.numTargets) :
    mass g q j ≤ 1 := by
  rw [← a.mass_sum v]
  exact Finset.single_le_sum (fun k _ => a.mass_nonneg k) (Finset.mem_univ j)

theorem Assignment.cross (a : Assignment g q) (b : Assignment g r)
    (S : Finset (Fin g.numTargets)) (hne : S.Nonempty)
    (hs : ∀ j ∈ S, mass g r j < mass g q j) :
    ∃ (i : Fin g.numTypes) (j k : Fin g.numTargets),
      j ∈ S ∧ k ∉ S ∧ 0 < entry q i j ∧ 0 < entry r i k := by
  have lt : (∑ j ∈ S, mass g r j) < ∑ j ∈ S, mass g q j :=
    Finset.sum_lt_sum_of_nonempty hne hs
  unfold mass load at lt
  rw [Finset.sum_comm, Finset.sum_comm (s := S)] at lt
  by_contra h
  refine lt.not_ge (Finset.sum_le_sum fun i _ => ?_)
  by_cases ht : ∃ j ∈ S, 0 < entry q i j
  · obtain ⟨j, hj, hx⟩ := ht
    have eq : (∑ k ∈ S, entry r i k) = ∑ k : Fin g.numTargets, entry r i k := by
      refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_
      exact le_antisymm (le_of_not_gt fun hy => h ⟨i, j, k, hj, hk, hx, hy⟩) (b.nonneg i k)
    rw [eq, b.row, ← a.row i]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun k _ _ => a.nonneg i k)
  · exact le_trans (Finset.sum_nonpos fun j hj => le_of_not_gt fun hx => ht ⟨j, hj, hx⟩)
      (Finset.sum_nonneg fun j _ => b.nonneg i j)

/-- Successive scales strictly shrink the overloaded cut until it is empty. -/
theorem Assignment.cut (a : Assignment g q) (b : Assignment g r)
    (S : ℕ → Finset (Fin g.numTargets))
    (nested : ∀ h, S (h + 1) ⊆ S h)
    (over : ∀ h, ∀ j ∈ S h, mass g r j < mass g q j)
    (transfer : ∀ h, h < g.numTargets → ∀ (i : Fin g.numTypes) (j k : Fin g.numTargets),
      j ∈ S (h + 1) → 0 < entry q i j → 0 < entry r i k → k ∈ S h) :
    S g.numTargets = ∅ := by
  have card (h : ℕ) (hh : h ≤ g.numTargets) : (S h).card ≤ g.numTargets - h := by
    induction h with
    | zero => simpa using Finset.card_le_univ (S 0)
    | succ h ih =>
      by_cases he : (S (h+1)).Nonempty
      · obtain ⟨i,j,k,hj,hk,hu,hv⟩ := a.cross b _ he (over _)
        have hmem := transfer h hh i j k hj hu hv
        have hlt : (S (h+1)).card < (S h).card :=
          Finset.card_lt_card ⟨nested h, fun sub => hk (sub hmem)⟩
        have := ih (by omega)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty]
        omega
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using card g.numTargets le_rfl))

end BSG
