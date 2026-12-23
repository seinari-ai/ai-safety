module

public import BSG.AuctionProgress
public import BSG.AuctionPoly

/-! Clearing a finite menu in polynomial time. The algorithm augments over paths
or cycles of indexed bids; aggregation by buyer and site is the final operation. -/

@[expose] public section
namespace BSG
namespace Auction

variable {a : Input} {f : Flow}

theorem cell_eq (a : Input) (f : Flow) (i : Fin a.1.length) {j : ℕ} (hj : j < a.2.1.length) :
    entry (output a f) i j = ∑ k ∈ ix a, if buyer a k = i ∧ site a k = j then val f k else 0 := by
  change ((output a f).getD i []).getD j 0 = _
  rw [output, get_tab i.isLt, get_tab hj, cells, tab_sum]

theorem Good.load_eq (h : Good a f) {j : ℕ} (hj : j < a.2.1.length) :
    load a.1.length (output a f) j = used a f j := by
  simp only [load, cell_eq a f _ hj, used, margin_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases he : site a k = j
  · simpa only [he, and_true, ite_true] using sum_select (h.buyer_lt hk) (val f k)
  · simp [he]

theorem Good.row_eq (h : Good a f) (i : Fin a.1.length) :
    (∑ j : Fin a.2.1.length, entry (output a f) i j) = spent a f i := by
  have hc (j : Fin a.2.1.length) := cell_eq a f i j.isLt
  simp only [hc, spent, margin_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases he : buyer a k = i.val
  · simpa only [he, true_and, ite_true] using sum_select (h.site_lt hk) (val f k)
  · simp [he]

theorem Good.clears (h : Good a f) (hd : lacking a f = []) : Clears a (output a f) := by
  have hn (i j : ℕ) : ∀ k ∈ ix a, 0 ≤ if buyer a k = i ∧ site a k = j then val f k else 0 := by
    intro k hk; split
    · exact h.nn k hk
    · exact le_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [cell_eq _ _ _ j.isLt]
    exact Finset.sum_nonneg (hn i j)
  · intro i
    rw [h.row_eq, ← demand_eq]
    apply le_antisymm (h.budget i i.isLt)
    exact le_of_not_gt fun hl => List.ne_nil_of_mem (mem_lacking.mpr ⟨i.isLt, hl⟩) hd
  · intro i j hp
    rw [cell_eq _ _ _ j.isLt] at hp
    obtain ⟨k, hk, hv⟩ := (Finset.sum_pos_iff_of_nonneg (hn i j)).mp hp
    split at hv
    next he =>
      obtain ⟨hq, hm⟩ := h.support k hk hv
      refine ⟨bid a k, bid_mem hk, he.1, he.2, ?_, ?_⟩
      · rw [h.load_eq j.isLt, ← he.2]; exact hq
      · intro c hc hi ht
        obtain ⟨l, hl, rfl⟩ := bid_index hc
        rw [h.load_eq (h.site_lt hl)] at ht
        exact hm l hl (hi.trans he.1.symm) ht
    next => exact False.elim (lt_irrefl _ hv)

theorem solve_spec : AuctionSolver solve := by
  refine ⟨poly_solve, fun a ha => ?_⟩
  obtain ⟨h, hd⟩ := finish ha
  exact h.clears hd

end Auction

/-- There is a deterministic polynomial-time clearing algorithm on rational menus. -/
theorem exists_auction : ∃ auction, AuctionSolver auction := ⟨Auction.solve, Auction.solve_spec⟩

end BSG
