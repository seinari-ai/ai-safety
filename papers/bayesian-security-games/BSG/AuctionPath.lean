module

public import BSG.AuctionState

/-! A path starts at a buyer with a deficit and ends at a site with no occupied
binding bid. A cycle has a reverse edge. Conservation gives the exact changes
in every buyer total and every site load. -/

@[expose] public section
namespace BSG.Auction

structure Moving (a : Input) (f : Flow) : Prop extends Good a f where
  missing : lacking a f ≠ []

variable {a : Input} {f : Flow} {i k : ℕ}

abbrev amount (a : Input) (f : Flow) := least (limits a f)

theorem Moving.need (h : Moving a f) : first a f < a.1.length ∧
    spent a f (first a f) < demand a (first a f) := mem_lacking.mp (mem_headD h.missing 0)

theorem edges : path a f ⊆ allowed a f ∧ (path a f).Nodup := by
  have h := route_spec (allowed a f) (srcV a f) (dstV a f) (false, first a f)
  exact ⟨h.1, h.2.1⟩

theorem arc (hk : k ∈ path a f) :
    k ∈ ix a ∧ ((Free a f k ∧ Best a f k) ∨ Tight a f k) :=
  mem_allowed.mp (edges.1 hk)

theorem reverse_arc (hk : k ∈ path a f) (hn : ¬Free a f k) : Tight a f k :=
  (arc hk).2.resolve_left fun he => hn he.1

theorem Moving.ends (h : Moving a f) :
    (openEnd a f = true ∧
     Trail (srcV a f) (dstV a f) (false, first a f) (path a f) (true, lastSite a f) ∧
     ∀ k ∈ ix a, site a k = lastSite a f → ¬Tight a f k) ∨
    (openEnd a f = false ∧ path a f ≠ [] ∧ ∃ v, Trail (srcV a f) (dstV a f) v (path a f) v) := by
  have hr := route_spec (allowed a f) (srcV a f) (dstV a f) (false, first a f)
  rcases hr.2.2 with ⟨⟨b,j⟩, hz, ht, hs⟩ | hc
  · cases b with
    | false =>
      have hb : ∀ {u p v}, Trail (srcV a f) (dstV a f) u p v → p ⊆ allowed a f →
          (u.1 = false → u.2 < a.1.length) → v.1 = false → v.2 < a.1.length := by
        intro u p v hw
        induction hw with
        | nil => exact fun _ he => he
        | @cons k p v _ ih =>
          intro hp _
          apply ih (fun _ hx => hp (List.mem_cons_of_mem _ hx))
          have hk := (mem_allowed.mp (hp List.mem_cons_self)).1
          unfold dstV
          split
          · simp
          · exact fun _ => h.buyer_lt hk
      obtain ⟨k, hk, he⟩ := h.outgoing (hb ht hr.1 (fun _ => h.need.1) rfl)
      exact False.elim (hs _ hk he)
    | true =>
      have hj : lastSite a f = j := congrArg Prod.snd hz
      refine Or.inl ⟨congrArg Prod.fst hz, by rw [hj]; exact ht, ?_⟩
      intro k hk he hb
      apply hs k (mem_allowed.mpr ⟨hk, Or.inr hb⟩)
      have hn : ¬Free a f k := not_lt_of_ge hb.1.ge
      rw [srcV, ite_eq_right hn, he, hj]
  · exact Or.inr hc

theorem Moving.reverse_exists (h : Moving a f) (he : openEnd a f = false) :
    ∃ k ∈ path a f, ¬Free a f k := by
  obtain ⟨_, hn, v, ht⟩ := h.ends.resolve_left (fun t => by simp [he] at t)
  by_contra! hno
  have hh : ∀ {u p v}, Trail (srcV a f) (dstV a f) u p v → p ≠ [] →
      (∀ k ∈ p, Free a f k) → u.1 = false ∧ v.1 = true := by
    intro u p v hw
    induction hw with
    | nil => simp
    | @cons k p v hp ih =>
      intro _ ha
      have hk := ha k List.mem_cons_self
      refine ⟨by simp [srcV, hk], ?_⟩
      by_cases hnil : p = []
      · have hend : ∀ {u v}, Trail (srcV a f) (dstV a f) u [] v → u = v := by
          intro u v hh; cases hh; rfl
        subst p; rw [← hend hp]; simp [dstV, hk]
      · have hu := (ih hnil (fun _ hx => ha _ (List.mem_cons_of_mem _ hx))).1
        simp [dstV, hk] at hu
  have hv := hh ht hn hno
  exact Bool.false_ne_true (hv.1.symm.trans hv.2)

theorem augment_val (hk : k ∈ ix a) : val (augment a f) k = val f k + diff a f k :=
  get_val (Finset.mem_range.mp hk) _

theorem Moving.change (h : Moving a f) (key : ℕ → ℕ) (i : ℕ) (φ : Vertex → ℚ)
    (hp : ∀ k ∈ path a f, (if key k = i then diff a f k else 0) =
      φ (srcV a f k) - φ (dstV a f k)) :
    margin a (augment a f) key i = margin a f key i +
      if openEnd a f then φ (false, first a f) - φ (true, lastSite a f) else 0 := by
  let g := fun k => if key k = i then diff a f k else 0
  have hs : ∑ k ∈ ix a, g k = ((path a f).map fun k => φ (srcV a f k) - φ (dstV a f k)).sum := by
    have hsub : (path a f).toFinset ⊆ ix a := fun _ hk => (arc (List.mem_toFinset.mp hk)).1
    rw [← Finset.sum_subset hsub (f := g) (by
      intro k _ hn
      have hm := mt List.mem_toFinset.mpr hn
      simp [g, diff, hm]), List.sum_toFinset g edges.2, List.map_congr_left hp]
  have he : margin a (augment a f) key i = margin a f key i + ∑ k ∈ ix a, g k := by
    rw [margin_sum, margin_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => by simp [augment_val hk, g, ite_add_ite]
  rw [he, hs]
  rcases h.ends with ⟨ho, ht, -⟩ | ⟨ho, -, v, ht⟩ <;> simp [ho, ht.tele φ]

theorem Moving.spent_change (h : Moving a f) (i : ℕ) :
    spent a (augment a f) i = spent a f i +
      if openEnd a f ∧ first a f = i then amount a f else 0 := by
  let φ : Vertex → ℚ := fun v => if v = (false, i) then amount a f else 0
  have hc := h.change (buyer a) i φ (by
    intro k hk
    by_cases hf : Free a f k <;> simp [φ, diff, hk, srcV, dstV, hf, amount]; split <;> simp)
  simpa [φ, spent, ite_and] using hc

theorem Moving.used_change (h : Moving a f) (j : ℕ) :
    used a (augment a f) j = used a f j +
      if openEnd a f ∧ lastSite a f = j then amount a f else 0 := by
  let φ : Vertex → ℚ := fun v => if v = (true, j) then -amount a f else 0
  have hc := h.change (site a) j φ (by
    intro k hk
    by_cases hf : Free a f k <;> simp [φ, diff, hk, srcV, dstV, hf, amount]; split <;> simp)
  by_cases he : lastSite a f = j <;> simpa [φ, used, ite_and, he] using hc

end BSG.Auction
