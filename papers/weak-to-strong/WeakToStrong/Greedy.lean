import WeakToStrong.Model

/-!
Fill the lowest-probability atoms first. Two applications, first outside the
anchor and then globally, give one worst world for every upper cut of `p`.
-/
noncomputable section
open Finset
namespace WeakToStrong
variable {X : Type} [Fintype X] [DecidableEq X]

private theorem interpolate {l u b : ℝ} (hl : l ≤ b) (hu : b ≤ u) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * l + t * u = b := by
  rcases (hl.trans hu).eq_or_lt with he | he
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · have h := sub_pos.mpr he
    refine ⟨(b - l) / (u - l), div_nonneg (sub_nonneg.mpr hl) h.le,
      (div_le_iff₀ h).2 (by linarith), ?_⟩
    field_simp
    ring

omit [DecidableEq X] in
private theorem quantile (p w : X → ℝ) {b : ℝ} (hb : 0 < b) (hw : b ≤ mass w univ) :
    ∃ x, mass w (univ.filter fun i => p i < p x) ≤ b ∧
      b ≤ mass w (univ.filter fun i => p i ≤ p x) := by
  have pos (s : Finset X) (h : b ≤ mass w s) : s.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at h
    simp [mass] at h
    exact hb.not_ge h
  let C := univ.filter fun x => b ≤ mass w (univ.filter fun i => p i ≤ p x)
  have hc : C.Nonempty := by
    obtain ⟨x, hx, hmax⟩ := univ.exists_max_image p (pos univ hw)
    refine ⟨x, mem_filter.mpr ⟨hx, ?_⟩⟩
    rwa [filter_true_of_mem hmax]
  obtain ⟨x, hx, hmin⟩ := C.exists_min_image p hc
  refine ⟨x, ?_, (mem_filter.mp hx).2⟩
  by_contra! h
  let s := univ.filter fun i => p i < p x
  obtain ⟨y, hy, hmax⟩ := s.exists_max_image p (pos s h.le)
  have hyx := (mem_filter.mp hy).2
  have he : (univ.filter fun i => p i ≤ p y) = s := by
    ext i
    exact ⟨fun hi => mem_filter.mpr ⟨mem_univ i, lt_of_le_of_lt (mem_filter.mp hi).2 hyx⟩,
      fun hi => mem_filter.mpr ⟨mem_univ i, hmax i hi⟩⟩
  exact hyx.not_ge (hmin y (mem_filter.mpr ⟨mem_univ _, by rw [he]; exact h.le⟩))

/-- Threshold fill, including ties of arbitrary mass. -/
structure Fill (p w v : X → ℝ) (r : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ v i
  cap : ∀ i, v i ≤ w i
  low : ∀ i, p i < r → v i = w i
  high : ∀ i, r < p i → v i = 0

omit [DecidableEq X] in
theorem threshold_fill (p w : X → ℝ) (hw : ∀ i, 0 ≤ w i) {b : ℝ} (hb : 0 ≤ b)
    (hcap : b ≤ mass w univ) :
    ∃ v r, Fill p w v r ∧ mass v univ = b ∧ (Policy p → 0 ≤ r ∧ r ≤ 1) := by
  rcases hb.eq_or_lt with he | hp
  · subst b
    by_cases h : (univ : Finset X).Nonempty
    · obtain ⟨x, _, hx⟩ := univ.exists_min_image p h
      exact ⟨fun _ => 0, p x, ⟨fun _ => le_rfl, hw,
        fun i hi => (hi.not_ge (hx i (mem_univ _))).elim, fun _ _ => rfl⟩,
        by simp [mass], fun h' => h' x⟩
    · exact ⟨fun _ => 0, 0, ⟨fun _ => le_rfl, hw,
        fun i _ => (h ⟨i, mem_univ _⟩).elim, fun _ _ => rfl⟩,
        by simp [mass], fun _ => ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨x, hx, hx'⟩ := quantile p w hp hcap
  obtain ⟨t, ht, ht', htq⟩ := interpolate hx hx'
  let v := fun i => (1 - t) * (if p i < p x then w i else 0) +
    t * (if p i ≤ p x then w i else 0)
  have low (i) (h : p i < p x) : v i = w i := by simp [v, h, h.le]; ring
  have high (i) (h : p x < p i) : v i = 0 := by simp [v, h.not_gt, h.not_ge]
  have box (i) : 0 ≤ v i ∧ v i ≤ w i := by
    rcases lt_trichotomy (p i) (p x) with hi | hi | hi
    · rw [low i hi]; exact ⟨hw i, le_rfl⟩
    · simp only [v, hi, lt_self_iff_false, ↓reduceIte, mul_zero, le_refl, zero_add]
      exact ⟨mul_nonneg ht (hw i), mul_le_of_le_one_left (hw i) ht'⟩
    · rw [high i hi]; exact ⟨le_rfl, hw i⟩
  have total : mass v univ = b := by
    simpa only [mass, sum_filter, mul_sum, v, sum_add_distrib] using htq
  exact ⟨v, p x, ⟨fun i => (box i).1, fun i => (box i).2, low, high⟩, total, fun h => h x⟩

/-- A fractional fill of mass `b` saturates all lower cuts as far as possible. -/
theorem bottom_fill (p w : X → ℝ) (hw : ∀ i, 0 ≤ w i) {b : ℝ} (hb : 0 ≤ b)
    (hcap : b ≤ mass w univ) :
    ∃ v : X → ℝ, (∀ i, 0 ≤ v i) ∧ (∀ i, v i ≤ w i) ∧ mass v univ = b ∧
      ∀ s, Upper p s → mass v sᶜ = min b (mass w sᶜ) := by
  obtain ⟨v, r, hf, total, _⟩ := threshold_fill p w hw hb hcap
  refine ⟨v, hf.nonneg, hf.cap, total, fun s hs => ?_⟩
  by_cases h : ∃ i ∈ s, p i ≤ r
  · obtain ⟨x, hx, hr⟩ := h
    have he : mass v sᶜ = mass w sᶜ := sum_congr rfl fun i hi =>
      hf.low i ((hs x hx i (mem_compl.mp hi)).trans_le hr)
    rw [he, min_eq_right]
    linarith [partition v s, mass_nonneg hf.nonneg s]
  · have he : mass v s = 0 := sum_eq_zero fun i hi =>
      hf.high i (lt_of_not_ge fun h' => h ⟨i, hi, h'⟩)
    have he' : mass v sᶜ = b := by linarith [partition v s]
    rw [he', min_eq_left]
    exact he'.ge.trans (mass_le hf.cap _)

namespace Design
variable (D : Design X)

/-- Off-anchor quota from the approximation bound at the least total error.
The available mass and total error give two further caps. -/
def outside (h : Finset X) : ℝ := (D.base h + D.δ - mass D.w h) / 2

omit [DecidableEq X] in
theorem base_bounds {h : Finset X} (hf : D.feasible h) :
    D.lo ≤ D.base h ∧ D.base h ≤ D.hi ∧ 0 ≤ D.outside h ∧
      D.base h ≤ mass D.w h + D.outside h := by
  have he : D.base h ≤ mass D.w h + D.δ :=
    max_le hf.1 (by linarith [D.δ_nonneg])
  have he' : mass D.w h - D.δ ≤ D.base h := le_max_right _ _
  unfold outside
  exact ⟨le_max_left _ _, max_le D.ordered (by linarith [hf.2]), by linarith, by linarith⟩

/-- Saturate low scores outside h up to the off-anchor quota. Leave h untouched. -/
private theorem capacities (p : X → ℝ) {h : Finset X} (hf : D.feasible h) :
    ∃ a : X → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ D.w i) ∧
      mass a hᶜ ≤ D.outside h ∧ D.base h ≤ mass a univ ∧
      ∀ s, Upper p s → mass a sᶜ = min (mass D.w sᶜ) (mass D.w (h \ s) + D.outside h) := by
  obtain ⟨_, he, hb, hsum⟩ := D.base_bounds hf
  let o := fun i => if i ∈ hᶜ then D.w i else 0
  have ho (i) : 0 ≤ o i := by unfold o; split; exact D.nonneg _; exact le_rfl
  have om (s : Finset X) : mass o s = mass D.w (s \ h) := by
    unfold mass o
    have hs : s ∩ hᶜ = s \ h := by ext; simp
    rw [sum_ite_mem, hs]
  obtain ⟨v, hv, hvw, htotal, hcut⟩ := bottom_fill p o ho
    (le_min hb (mass_nonneg ho univ)) (min_le_right (D.outside h) (mass o univ))
  let a := fun i => (if i ∈ h then D.w i else 0) + v i
  have am (s : Finset X) : mass a s = mass D.w (s ∩ h) + mass v s := by
    simp only [a, mass, sum_add_distrib, sum_ite_mem]
  have fill (s : Finset X) (hs : Upper p s) :
      mass a sᶜ = min (mass D.w sᶜ) (mass D.w (h \ s) + D.outside h) := by
    have hsub := mass_subset ho (subset_univ sᶜ)
    have hi : sᶜ ∩ h = h \ s := by ext; simp [and_comm]
    rw [am, hcut s hs, min_assoc, min_eq_right hsub, om, add_min, min_comm]
    rw [split_mass, hi]
  refine ⟨a, ?_, ?_, ?_, ?_, fill⟩
  · intro i
    apply add_nonneg _ (hv i)
    split; exact D.nonneg _; exact le_rfl
  · intro i
    have hvi := hvw i
    by_cases hi : i ∈ h <;> simp [a, o, hi] at hvi ⊢ <;> exact hvi
  · rw [am]
    have heq : hᶜ ∩ h = ∅ := by ext; simp
    have hz : mass D.w (hᶜ ∩ h) = 0 := by simp [mass, heq]
    rw [hz, zero_add]
    exact (mass_subset hv (subset_univ _)).trans (htotal.le.trans (min_le_left _ _))
  · have hh := fill ∅ (by simp [Upper])
    simp only [compl_empty, sdiff_empty, D.total] at hh
    rw [hh]
    exact le_min (he.trans D.hi_le) hsum

/-- Simultaneous attainment, stronger than separate sharpness for each row. -/
theorem chain_attainment (p : X → ℝ) {h : Finset X} (hf : D.feasible h) :
    ∃ z, D.World h z ∧ mass z univ = D.base h ∧
      ∀ s, Upper p s → D.gain (hard s) z = D.score s h := by
  obtain ⟨hl, hu, _, _⟩ := D.base_bounds hf
  obtain ⟨a, ha, haw, haout, hatot, hacut⟩ := D.capacities p hf
  obtain ⟨z, hz, hza, htotal, hcut⟩ := bottom_fill p a ha (D.lo_nonneg.trans hl) hatot
  have hn : D.risk (hard h) z ≤ D.δ := by
    rw [risk_hard]
    unfold outside at haout
    linarith [mass_le hza hᶜ, partition z h]
  have hw : D.World h z := ⟨hz, fun i => (hza i).trans (haw i), hl.trans htotal.ge,
    htotal.le.trans hu, hn⟩
  refine ⟨z, hw, htotal, fun s hs => le_antisymm ?_ (hw.score_le s)⟩
  have he := hcut s hs
  rw [hacut s hs] at he
  have hzs := partition z s
  rw [gain_hard, score, dist_eq]
  rcases min_choice (D.base h) (min (mass D.w sᶜ) (mass D.w (h \ s) + D.outside h)) with h₁ | h₁
  · exact le_max_of_le_left (by linarith)
  · apply le_max_of_le_right
    rcases min_choice (mass D.w sᶜ) (mass D.w (h \ s) + D.outside h) with h₂ | h₂
    · exact le_max_of_le_left (by linarith [partition D.w s, D.total])
    · unfold outside at he h₁ h₂
      exact le_max_of_le_right (by linarith)

/-- Exact observable projection of the hidden-world constraints. -/
theorem feasible_iff (h : Finset X) : D.feasible h ↔ ∃ z, D.World h z := by
  constructor
  · intro hf
    obtain ⟨z, hz, _⟩ := D.chain_attainment (fun _ => 0) hf
    exact ⟨z, hz⟩
  · rintro ⟨_, hz⟩
    exact hz.bounds.1

theorem hard_attainment (s : Finset X) {h : Finset X} (hf : D.feasible h) :
    ∃ z, D.World h z ∧ D.gain (hard s) z = D.score s h := by
  obtain ⟨z, hz, _, hc⟩ := D.chain_attainment (hard s) hf
  exact ⟨z, hz, hc s (upper_hard s)⟩

end Design
end WeakToStrong
