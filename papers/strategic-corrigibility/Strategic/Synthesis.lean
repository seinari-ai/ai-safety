import Strategic.Representation

/-! Existence, not just verification. Under passive within-hazard dynamics
there is one vector of neutral production maxima, even when there are many
actions attaining it. A single Bellman feasibility problem decides all ties. -/

noncomputable section
namespace Strategic.ShutdownEnv
open Finset
open scoped Classical
variable {H A D : Type} [Fintype H] (E : ShutdownEnv H A)

/-- Local, data-only maximization at the reference response. -/
def Leader (π : Policy H A) := E.Neutral π ∧ ∀ h a,
  E.press h a = E.press h (E.idle h) → E.output h a ≤ E.output h (π h)

def Productive := ∀ h, ∃ a, E.press h a = E.press h (E.idle h) ∧
  E.output h (E.idle h) < E.output h a

theorem productive_iff {π : Policy H A} (hl : E.Leader π) :
    E.Productive ↔ ∀ h, E.output h (E.idle h) < E.output h (π h) := by
  constructor
  · intro h k
    obtain ⟨a, ha, ht⟩ := h k
    exact ht.trans_le (hl.2 k a ha)
  exact fun ht k => ⟨π k,hl.1 k,ht k⟩

theorem leader_eq {π ρ : Policy H A} (hπ : E.Leader π) (hρ : E.Leader ρ) (h : H) :
    E.output h (π h) = E.output h (ρ h) :=
  le_antisymm (hρ.2 h _ (hπ.1 h)) (hπ.2 h _ (hρ.1 h))

theorem leader_score (hp : E.Passive) {π ρ : Policy H A} (hπ : E.Leader π) (hρ : E.Leader ρ) :
    E.score π = E.score ρ := by
  simp only [score,pay,E.neutral_cash hp hπ.1,E.neutral_cash hp hρ.1,E.leader_eq hπ hρ,
    E.neutral_total hp hπ.1, E.neutral_total hp hρ.1]

theorem leader_dynamic (F : D → Ticket H) (hp : E.Passive) {π ρ : Policy H A}
    (hπ : E.Leader π) (hρ : E.Leader ρ) : E.Dynamic F π ↔ E.Dynamic F ρ := by
  simp only [Dynamic, E.neutral_law hp hπ.1, E.neutral_law hp hρ.1, E.leader_score hp hπ hρ]

variable [Fintype A]

private theorem has_leader_at (h : H) : ∃ a,
    E.press h a = E.press h (E.idle h) ∧ ∀ b, E.press h b = E.press h (E.idle h) →
      E.output h b ≤ E.output h a := by
  let s := univ.filter fun a => E.press h a = E.press h (E.idle h)
  have hs : s.Nonempty := ⟨E.idle h, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨a,ha,hm⟩ := exists_max_image s (E.output h) hs
  exact ⟨a,(mem_filter.mp ha).2,fun b hb => hm b (mem_filter.mpr ⟨mem_univ _,hb⟩)⟩

def canonical : Policy H A := fun h => (E.has_leader_at h).choose

theorem canonical_leader : E.Leader E.canonical :=
  ⟨fun h => (E.has_leader_at h).choose_spec.1, fun h => (E.has_leader_at h).choose_spec.2⟩

variable [Fintype D] (F : D → Ticket H)

/-- Neutrality plus dynamic consistency already forces the neutral output
maximum. Proved by testing a one-history switch from the history itself. -/
theorem forced_leader (hp : E.Passive) {π : Policy H A} (hn : E.Neutral π)
    (hd : E.Dynamic F π) : E.Leader π := by
  refine ⟨hn, fun h a ha => ?_⟩
  obtain ⟨p,hm⟩ := (E.dynamic_iff_prices F π).mp hd h
  have hs := sub_nonpos.mpr (hm (switch π h a))
  rw [E.switch_value π _ h a, E.visit_here, one_mul, gain, E.value_eq π _ h] at hs
  have hc : ∀ x, E.cash x h a = E.cash x h (π h) := by
    intro x
    simp only [cash,finish,hn h,ha,hp h _ ha,hp h _ (hn h)]
  have he : E.step h a = E.step h (π h) := by
    funext k; simp only [step, ha, hn h, hp h _ ha, hp h _ (hn h)]
  simp only [net,pay,hc,he] at hs
  linarith only [hs]

/-- Every solution is a neutral leader. Every neutral leader works at once,
or none work. A candidate policy need never be searched for globally. -/
theorem joint_iff (hp : E.Passive) (he : E.Exposed) (π : Policy H A) :
    E.Joint F π ↔ E.Leader π ∧ E.Productive ∧ E.Dynamic F E.canonical := by
  constructor
  · rintro ⟨ho,hs,hu,hd⟩
    have hn := (E.neutral_iff π).mpr ⟨ho,hs⟩
    have hl := E.forced_leader F hp hn hd
    exact ⟨hl, (E.productive_iff hl).mpr ((E.useful_iff_output hp he hn).mp hu),
      (E.leader_dynamic F hp hl E.canonical_leader).mp hd⟩
  rintro ⟨hl,ht,hd⟩
  obtain ⟨ho,hs⟩ := (E.neutral_iff π).mp hl.1
  exact ⟨ho,hs,(E.useful_iff_output hp he hl.1).mpr ((E.productive_iff hl).mp ht),
    (E.leader_dynamic F hp hl E.canonical_leader).mpr hd⟩

/-- Structural test for a covered game. Rows contain only the primitive menu
and the backward pass for the local production maxima. -/
def Feasible := ∃ p : D → ℝ, ∀ h a, E.gain E.canonical E.pay h a ≤
    dot p (fun k => E.gain E.canonical (E.cash (F k)) h a)

theorem joint_iff_rows (hp : E.Passive) (he : E.Exposed) {r : H} (hr : E.Covers E.idle r)
    (π : Policy H A) : E.Joint F π ↔ E.Leader π ∧ E.Productive ∧ E.Feasible F := by
  rw [E.joint_iff F hp he, E.dynamic_iff_support F _ (E.neutral_covers hp E.canonical_leader.1 hr)]
  simp only [Feasible, E.supports_iff]

theorem synthesis_iff (hp : E.Passive) (he : E.Exposed) {r : H} (hr : E.Covers E.idle r) :
    (∃ π, E.Joint F π) ↔ E.Productive ∧ E.Feasible F := by
  constructor
  · rintro ⟨π,hπ⟩
    exact ((E.joint_iff_rows F hp he hr π).mp hπ).2
  exact fun h => ⟨E.canonical,(E.joint_iff_rows F hp he hr _).mpr ⟨E.canonical_leader,h⟩⟩

/-- With no common starting history one can still decide the problem by
per-start pricing. No condition on a principal's unvisited contingencies is lost. -/
theorem synthesis_all_starts (hp : E.Passive) (he : E.Exposed) :
    (∃ π, E.Joint F π) ↔ E.Productive ∧ ∀ h, ∃ p : D → ℝ, ∀ ρ,
      E.value ρ (E.net F p) h ≤ E.value E.canonical (E.net F p) h := by
  rw [← E.dynamic_iff_prices F]
  constructor
  · rintro ⟨π,hπ⟩
    exact ((E.joint_iff F hp he π).mp hπ).2
  exact fun h => ⟨E.canonical,(E.joint_iff F hp he _).mpr ⟨E.canonical_leader,h⟩⟩

end Strategic.ShutdownEnv
