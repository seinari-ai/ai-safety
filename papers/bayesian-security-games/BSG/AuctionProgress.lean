module

public import BSG.AuctionStep

/-! Three decreasing sets give a strongly polynomial bound on the number of
augmentations. An occupied bid that has lost strict availability can only lose
flow, so once it empties it never returns. -/

@[expose] public section
namespace BSG.Auction

variable (a : Input) (f : Flow)

def short := (Finset.range a.1.length).filter fun i => spent a f i < demand a i
def available := (ix a).filter (Free a f)
def live := (ix a).filter fun k => Free a f k ∨ 0 < val f k

def rank := (short a f).card + (available a f).card + (live a f).card

variable {a f}

theorem rank_le (a : Input) (f : Flow) : rank a f ≤ fuel a := by
  have h₁ : (short a f).card ≤ a.1.length := (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
  have h₂ : (available a f).card ≤ a.2.2.length := (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
  have h₃ : (live a f).card ≤ a.2.2.length := (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
  unfold rank fuel; omega

theorem Moving.unfilled (h : Moving a f) : first a f ∈ short a f :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.need.1, h.need.2⟩

theorem Moving.short_sub (h : Moving a f) : short a (augment a f) ⊆ short a f := by
  intro i hi
  obtain ⟨hi, hl⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi, (h.mono_spent i).trans_lt hl⟩

theorem Moving.available_sub (h : Moving a f) : available a (augment a f) ⊆ available a f := by
  intro k hk
  obtain ⟨hk, hf⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hk, h.was_free hf⟩

theorem Moving.live_sub (h : Moving a f) : live a (augment a f) ⊆ live a f := by
  intro k hk
  obtain ⟨hk, hp⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨hk, ?_⟩
  by_cases hf : Free a f k
  · exact Or.inl hf
  · exact Or.inr ((hp.resolve_left (mt h.was_free hf)).trans_le (h.was_paid hk hf))

theorem Moving.shrink (h : Moving a f) :
    short a (augment a f) ⊂ short a f ∨ available a (augment a f) ⊂ available a f ∨
      live a (augment a f) ⊂ live a f := by
  rcases mem_limits.mp h.hit with ⟨ho, hd | ⟨k, ⟨hk, he, hf⟩, hd⟩⟩ | ⟨k, ⟨hp, hn⟩, hd⟩
  · refine Or.inl ⟨h.short_sub, fun hs => ?_⟩
    have hlt := (Finset.mem_filter.mp (hs h.unfilled)).2
    rw [h.spent_change, ite_eq_left ⟨ho, rfl⟩, ← hd, add_sub_cancel] at hlt
    exact lt_irrefl _ hlt
  · refine Or.inr (Or.inl ⟨h.available_sub, fun hs => ?_⟩)
    have ht : k ∈ available a f := Finset.mem_filter.mpr ⟨hk, hf⟩
    have hlt := (Finset.mem_filter.mp (hs ht)).2
    unfold Free at hlt
    rw [h.used_change, ite_eq_left ⟨ho, he.symm⟩, ← hd, add_sub_cancel] at hlt
    exact lt_irrefl _ hlt
  · refine Or.inr (Or.inr ⟨h.live_sub, fun hs => ?_⟩)
    have hk := (arc hp).1
    have ht : k ∈ live a f := Finset.mem_filter.mpr ⟨hk, Or.inr (reverse_arc hp hn).2⟩
    have hlt := (Finset.mem_filter.mp (hs ht)).2.resolve_left (mt h.was_free hn)
    have hv : val (augment a f) k = val f k + -amount a f := by
      rw [augment_val hk, diff, ite_eq_left hp, ite_eq_right hn]
    rw [hv, ← hd, add_neg_cancel] at hlt
    exact lt_irrefl _ hlt

theorem Moving.progress (h : Moving a f) : rank a (augment a f) < rank a f := by
  have h₁ := Finset.card_le_card h.short_sub
  have h₂ := Finset.card_le_card h.available_sub
  have h₃ := Finset.card_le_card h.live_sub
  unfold rank
  rcases h.shrink with he | he | he <;> have := Finset.card_lt_card he <;> omega

theorem run_spec (ha : AuctionValid a) (n : ℕ) : Good a (run a n) ∧
    (lacking a (run a n) = [] ∨ rank a (run a n) + n ≤ fuel a) := by
  induction n with
  | zero => exact ⟨init ha, Or.inr (rank_le ..)⟩
  | succ n ih =>
    rw [run]
    by_cases he : lacking a (run a n) = []
    · rw [step, ite_eq_left (by rw [he]; rfl)]
      exact ⟨ih.1, Or.inl he⟩
    have hm : Moving a (run a n) := ⟨ih.1, he⟩
    rw [hm.step_eq]
    exact ⟨hm.next, Or.inr (by have := hm.progress; have := ih.2.resolve_left he; omega)⟩

theorem finish (ha : AuctionValid a) : Good a (run a (fuel a)) ∧ lacking a (run a (fuel a)) = [] := by
  obtain ⟨h, hdone⟩ := run_spec ha (fuel a)
  refine ⟨h, ?_⟩
  by_contra he
  have hm : Moving a (run a (fuel a)) := ⟨h, he⟩
  have := hm.progress
  have := hdone.resolve_left he
  omega

end BSG.Auction
