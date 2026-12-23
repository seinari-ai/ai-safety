import WeakToStrong.Threshold

/-!
One compatible anchor already caps every learner. With a single feasible
anchor this cap is attained.
-/
noncomputable section
open Finset
namespace WeakToStrong.Design
variable {X : Type} [Fintype X] [DecidableEq X] (D : Design X)

/-- The three actions are copying the teacher, reversing every label, and
following a strong rule. The cap depends on the effective error at the anchor. -/
def cap (h : Finset X) := max 0 (max (2 * D.base h - 1) (D.base h - D.δ))

theorem score_cap (s h : Finset X) : D.score s h ≤ D.cap h := by
  unfold score cap
  exact max_le_max (by linarith [mass_nonneg D.nonneg s])
    (max_le_max (by linarith [D.mass_le_one s]) (by linarith [D.dist_nonneg s h]))

/-- Applies even when the learner uses a different representation. -/
theorem one_anchor_converse {H : Finset (Finset X)} {h : Finset X}
    (hh : h ∈ D.centers H) (p : X → ℝ) (hp : Policy p) :
    ∃ z, D.Compatible H z ∧ D.gain p z ≤ D.cap h := by
  obtain ⟨z, hz, _, hc⟩ := D.chain_attainment p (D.mem_centers.mp hh).2
  obtain ⟨s, hs, _, hl⟩ := cut_round p (fun i => 2 * z i - D.w i) hp
  rw [← D.gain_dot, ← D.gain_dot, hc s hs] at hl
  exact ⟨z, ⟨h, (D.mem_centers.mp hh).1, hz⟩, hl.trans (D.score_cap s h)⟩

/-- One feasible anchor, any number of infeasible decoys, arbitrary error band. -/
theorem singleton_value {H : Finset (Finset X)} {h : Finset X}
    (hc : D.centers H = {h}) : D.Value H (D.cap h) := by
  have he : h ∈ D.centers H := by simp [hc]
  refine ⟨?_, D.one_anchor_converse he⟩
  have ok (z) (hz : D.Compatible H z) : D.World h z := by
    obtain ⟨k, hk, hw⟩ := hz
    have hk' := D.mem_centers.mpr ⟨hk, hw.bounds.1⟩
    rw [hc, mem_singleton] at hk'
    exact hk' ▸ hw
  unfold cap
  rcases max_choice (0 : ℝ) (max (2 * D.base h - 1) (D.base h - D.δ)) with e | e
  · rw [e]
    exact ⟨_, policy_hard ∅, fun z _ => by simp [gain_hard, mass]⟩
  rw [e]
  rcases max_choice (2 * D.base h - 1) (D.base h - D.δ) with e' | e'
  · rw [e']
    refine ⟨_, policy_hard univ, fun z hz => ?_⟩
    rw [gain_hard, D.total]
    linarith [(ok z hz).bounds.2]
  · rw [e']
    refine ⟨_, policy_hard h, fun z hz => ?_⟩
    unfold gain
    linarith [(ok z hz).bounds.2, (ok z hz).near]

/-- Closed form for a teacher at least as good as random guessing. -/
theorem singleton_exact {H : Finset (Finset X)} {h : Finset X}
    (hc : D.centers H = {h}) (he : D.lo = D.hi) (half : D.hi ≤ 1 / 2) :
    D.Value H (max 0 (D.lo - D.δ)) := by
  have hf := ((D.mem_centers (H := H) (h := h)).mp (by simp [hc])).2
  have hb : D.base h = D.lo := max_eq_left (by linarith [hf.2])
  have ht : D.cap h = max 0 (D.lo - D.δ) := by
    rw [cap, hb, ← max_assoc, max_eq_left (by linarith : 2 * D.lo - 1 ≤ 0)]
  rw [← ht]
  exact D.singleton_value hc

end WeakToStrong.Design
