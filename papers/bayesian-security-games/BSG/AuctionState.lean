module

public import BSG.AuctionData
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! The invariant tracks prices, quota feasibility and the common denominator.
A buyer always has an outgoing arc because total flow is at most one. -/

@[expose] public section
namespace BSG.Auction
open Groundwork

structure Good (a : Input) (f : Flow) : Prop where
  valid : AuctionValid a
  nn : ∀ k ∈ ix a, 0 ≤ val f k
  budget : ∀ i, i < a.1.length → spent a f i ≤ demand a i
  support : ∀ k ∈ ix a, 0 < val f k → used a f (site a k) ≤ quota a k ∧ Best a f k
  den : ∀ k ∈ ix a, (val f k).den ∣ denoms a

variable {a : Input} {f : Flow} {i k : ℕ}

theorem init (ha : AuctionValid a) : Good a [] := by
  have hz : ∀ k, val [] k = 0 := by simp [val, List.getD]
  refine ⟨ha, by simp [hz], fun i hi => ?_, by simp [hz], by simp [hz]⟩
  have hn := ha.1 ⟨i, hi⟩
  rw [← demand_eq] at hn
  simpa [spent, margin_sum, hz] using hn

theorem Good.buyer_lt (h : Good a f) (hk : k ∈ ix a) : buyer a k < a.1.length :=
  (h.valid.2.2.1 _ (bid_mem hk)).1

theorem Good.site_lt (h : Good a f) (hk : k ∈ ix a) : site a k < a.2.1.length :=
  (h.valid.2.2.1 _ (bid_mem hk)).2.1

theorem sum_select {n x : ℕ} (hx : x < n) (q : ℚ) :
    (∑ i : Fin n, if x = i.val then q else 0) = q := by
  have e (i : Fin n) : x = i.val ↔ (⟨x,hx⟩ : Fin n) = i := by rw [Fin.ext_iff]
  simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem Good.total (h : Good a f) : (∑ k ∈ ix a, val f k) ≤ 1 := by
  have hb : (∑ i : Fin a.1.length, spent a f i) ≤ ∑ i : Fin a.1.length, a.1.get i := by
    exact Finset.sum_le_sum fun i _ => (h.budget i i.isLt).trans_eq (demand_eq a i)
  rw [h.valid.2.1] at hb
  refine le_trans (le_of_eq ?_) hb
  simp only [spent, margin_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  exact Finset.sum_congr rfl fun k hk => (sum_select (h.buyer_lt hk) _).symm

theorem Good.val_le (h : Good a f) (hk : k ∈ ix a) : val f k ≤ 1 :=
  (Finset.single_le_sum h.nn hk).trans h.total

theorem Good.used_le (h : Good a f) (j : ℕ) : used a f j ≤ 1 := by
  rw [used, margin_sum]
  refine le_trans (Finset.sum_le_sum ?_) h.total
  intro k hk; split
  · exact le_rfl
  · exact h.nn k hk

theorem Good.outgoing (h : Good a f) (hi : i < a.1.length) :
    ∃ k ∈ allowed a f, srcV a f k = (false, i) := by
  obtain ⟨b, hb, hbi, hbq⟩ := h.valid.2.2.2 ⟨i, hi⟩
  obtain ⟨k, hk, rfl⟩ := bid_index hb
  let S := (ix a).filter fun c => buyer a c = i ∧ Free a f c
  have hn : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, hbi, (h.used_le _).trans_lt hbq⟩⟩
  obtain ⟨c, hc, hm⟩ := S.exists_min_image (cost a) hn
  obtain ⟨hc, hci, hcf⟩ := Finset.mem_filter.mp hc
  exact ⟨c, mem_allowed.mpr ⟨hc, Or.inl ⟨hcf, fun d hd he hf =>
    hm d (Finset.mem_filter.mpr ⟨hd, he.trans hci, hf⟩)⟩⟩, by simp [srcV, hcf, hci]⟩

theorem den_pos (a : Input) : 0 < denoms a := by
  apply List.prod_pos
  intro d hd
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hd
  exact q.den_pos

theorem den_dem (hi : i < a.1.length) : (demand a i).den ∣ denoms a := by
  have he : demand a i = a.1.get ⟨i,hi⟩ := demand_eq a ⟨i,hi⟩
  rw [he]
  exact List.dvd_prod (List.mem_map_of_mem (List.mem_append_left _ (List.get_mem ..)))

theorem den_quota (hk : k ∈ ix a) : (quota a k).den ∣ denoms a :=
  List.dvd_prod (List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem (bid_mem hk))))

theorem den_add {q r : ℚ} {d : ℕ} (h : q.den ∣ d) (hr : r.den ∣ d) : (q+r).den ∣ d :=
  dvd_trans (Rat.add_den_dvd_lcm ..) (Nat.lcm_dvd h hr)

theorem den_sub {q r : ℚ} {d : ℕ} (h : q.den ∣ d) (hr : r.den ∣ d) : (q-r).den ∣ d :=
  dvd_trans (Rat.sub_den_dvd_lcm ..) (Nat.lcm_dvd h hr)

theorem Good.margin_den (h : Good a f) (key : ℕ → ℕ) (i : ℕ) :
    (margin a f key i).den ∣ denoms a := by
  rw [margin_sum]
  suffices ∀ s ⊆ ix a, (∑ k ∈ s, if key k = i then val f k else 0).den ∣ denoms a from
    this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    intro hs
    rw [Finset.sum_insert hk]
    refine den_add ?_ (ih (Finset.Subset.trans (Finset.subset_insert ..) hs))
    split
    · exact h.den _ (hs (Finset.mem_insert_self ..))
    · simp

theorem Good.size (h : Good a f) (hl : f.length = a.2.2.length) : len f ≤ bound a := by
  rw [len_list, bound, ← hl]
  apply Nat.add_le_add_right
  have hb := List.sum_le_length_nsmul (f.map fun q => len q + 2) (2 * len (denoms a) + 7)
  rw [List.length_map, smul_eq_mul] at hb
  apply hb
  intro n hn
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
  have he : val f k = f[k] := by simp [val, List.getD, List.getElem?_eq_getElem hk]
  have hi : k ∈ ix a := Finset.mem_range.mpr (hl ▸ hk)
  rw [← he]
  exact Nat.add_le_add_right (len_le_of_unit_den_dvd (h.nn _ hi) (h.val_le hi) (h.den _ hi) (den_pos a)) 2

end BSG.Auction
