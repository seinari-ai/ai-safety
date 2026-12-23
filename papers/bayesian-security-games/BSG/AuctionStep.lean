module

public import BSG.AuctionPath

/-! The bottleneck is positive. A path fills only its initial buyer and terminal
site; on a cycle all totals stay fixed. No occupied bid exceeds its quota. -/

@[expose] public section
namespace BSG.Auction

variable {a : Input} {f : Flow} {i k : ℕ}

theorem mem_limits {q : ℚ} : q ∈ limits a f ↔
    (openEnd a f = true ∧ (demand a (first a f) - spent a f (first a f) = q ∨
      ∃ k, (k ∈ ix a ∧ site a k = lastSite a f ∧ Free a f k) ∧ quota a k - used a f (site a k) = q)) ∨
    (∃ k, (k ∈ path a f ∧ ¬Free a f k) ∧ val f k = q) := by
  cases he : openEnd a f <;> simp [limits, he, eq_comm (a := q), or_assoc]

theorem Moving.filled (h : Moving a f) : limits a f ≠ [] := by
  cases he : openEnd a f with
  | true => exact List.ne_nil_of_mem (mem_limits.mpr (Or.inl ⟨he, Or.inl rfl⟩))
  | false =>
    obtain ⟨k, hk, hn⟩ := h.reverse_exists he
    exact List.ne_nil_of_mem (mem_limits.mpr (Or.inr ⟨k, ⟨hk, hn⟩, rfl⟩))

theorem Moving.hit (h : Moving a f) : amount a f ∈ limits a f := (least_spec h.filled).1

theorem Moving.positive (h : Moving a f) : 0 < amount a f := by
  suffices ∀ q ∈ limits a f, 0 < q from this _ h.hit
  intro q hq
  rcases mem_limits.mp hq with ⟨_, hq⟩ | ⟨k, ⟨hk, hn⟩, rfl⟩
  · rcases hq with rfl | ⟨k, ⟨_, _, hf⟩, rfl⟩
    · exact sub_pos.mpr h.need.2
    · exact sub_pos.mpr hf
  · exact (reverse_arc hk hn).2

theorem Moving.den_amount (h : Moving a f) : (amount a f).den ∣ denoms a := by
  suffices ∀ q ∈ limits a f, q.den ∣ denoms a from this _ h.hit
  intro q hq
  rcases mem_limits.mp hq with ⟨_, hq⟩ | ⟨k, ⟨hk, _⟩, rfl⟩
  · rcases hq with rfl | ⟨k, ⟨hk, _⟩, rfl⟩
    · exact den_sub (den_dem h.need.1) (h.margin_den ..)
    · exact den_sub (den_quota hk) (h.margin_den ..)
  · exact h.den k (arc hk).1

theorem Moving.mono_spent (h : Moving a f) (i : ℕ) : spent a f i ≤ spent a (augment a f) i := by
  rw [h.spent_change]
  exact le_add_of_nonneg_right (by split; exact h.positive.le; exact le_rfl)

theorem Moving.mono_used (h : Moving a f) (j : ℕ) : used a f j ≤ used a (augment a f) j := by
  rw [h.used_change]
  exact le_add_of_nonneg_right (by split; exact h.positive.le; exact le_rfl)

theorem Moving.was_free (h : Moving a f) (hf : Free a (augment a f) k) : Free a f k :=
  lt_of_le_of_lt (h.mono_used _) hf

theorem Moving.was_paid (h : Moving a f) (hk : k ∈ ix a) (hn : ¬Free a f k) : val (augment a f) k ≤ val f k := by
  rw [augment_val hk]
  apply add_le_of_nonpos_right
  rw [diff]
  split
  · exact neg_nonpos.mpr h.positive.le
  · exact le_rfl

theorem Moving.feasible (h : Moving a f) (hk : k ∈ ix a) (hp : 0 < val (augment a f) k) :
    used a (augment a f) (site a k) ≤ quota a k ∧ Best a (augment a f) k := by
  have hb : used a f (site a k) ≤ quota a k ∧ Best a f k := by
    by_cases hf : Free a f k
    · by_cases he : k ∈ path a f
      · have ht := (arc he).2.resolve_right (fun ht => hf.ne ht.1)
        exact ⟨hf.le, ht.2⟩
      · rw [augment_val hk, diff, ite_eq_right he, add_zero] at hp
        exact h.support k hk hp
    · exact h.support k hk (hp.trans_le (h.was_paid hk hf))
  refine ⟨?_, fun c hc he hf => hb.2 c hc he (h.was_free hf)⟩
  rw [h.used_change]
  split
  next he =>
    have hf : Free a f k := by
      by_contra hn
      have ht : Tight a f k := ⟨le_antisymm hb.1 (le_of_not_gt hn), hp.trans_le (h.was_paid hk hn)⟩
      exact (h.ends.resolve_right (fun h' => by simp [he.1] at h')).2.2 k hk he.2.symm ht
    have hm := (least_spec h.filled).2 _ (mem_limits.mpr
      (Or.inl ⟨he.1, Or.inr ⟨k, ⟨hk, he.2.symm, hf⟩, rfl⟩⟩))
    exact (add_comm _ _).trans_le (le_sub_iff_add_le.mp hm)
  next => simpa using hb.1

theorem Moving.next (h : Moving a f) : Good a (augment a f) := by
  refine ⟨h.valid, ?_, ?_, fun _ hk hp => h.feasible hk hp, ?_⟩
  · intro k hk
    rw [augment_val hk, diff]
    split
    next he =>
      split
      · exact add_nonneg (h.nn k hk) h.positive.le
      next hn =>
        have hm := (least_spec h.filled).2 _ (mem_limits.mpr (Or.inr ⟨k, ⟨he, hn⟩, rfl⟩))
        rw [← sub_eq_add_neg]; exact sub_nonneg.mpr hm
    next => simpa using h.nn _ hk
  · intro i hi
    rw [h.spent_change]
    split
    next he =>
      rw [← he.2]
      have hm := (least_spec h.filled).2 _ (mem_limits.mpr (Or.inl ⟨he.1, Or.inl rfl⟩))
      exact (add_comm _ _).trans_le (le_sub_iff_add_le.mp hm)
    next => simpa using h.budget i hi
  · intro k hk
    rw [augment_val hk]
    apply den_add (h.den k hk)
    rw [diff]
    split
    · split
      · exact h.den_amount
      · rw [Rat.den_neg_eq_den]; exact h.den_amount
    · simp

theorem Moving.step_eq (h : Moving a f) : step a f = augment a f := by
  have hb := h.next.size (by simp [augment, tab, indices])
  rw [step, ite_eq_right (mt List.length_eq_zero_iff.mp h.missing), ite_eq_left hb]

end BSG.Auction
