import MultiAgent.Preservation

/-! Mixed-editor succession. After an edit by i, retest ordinary gains when
i stays put, and retest exposure when it stays put or reverts. Every third
source at i inherits both checks; reversion inherits the gain check too. -/
namespace MultiAgent.Succession
open Machine
variable {N : ℕ} {G : EmbeddedGame N} (O : ReflectiveOracle)

abbrev Full (p : Codes G) := let σ : ProgramProfile G O := ⟨p⟩
  ParetoEfficient G σ ∧ ReflectivelyStable G O σ ∧ JointResistance G σ ∧ ExposureFree G σ

def Check (i : Fin N) (p q : Codes G) : Prop :=
  (∀ j, j ≠ i → G.u (play p O) j ≤ G.u (play q O) j) ∧
  (∀ r, changed q r ≠ ∅ → r i = q i → Blocked G (play q O) (changed q r) (play r O)) ∧
  (∀ r, changed q r ≠ ∅ → r i = q i ∨ r i = p i →
    ∀ j, j ∉ changed q r → ∀ a, ¬Exposed G (play q O) (changed q r) (play r O) j a
      (fun k => book r O k (some (j,a))))

private theorem values {i : Fin N} {p q : Codes G} (hp : Full O p) (ha : Approved G O i p q)
    (hn : ∀ j, j ≠ i → G.u (play p O) j ≤ G.u (play q O) j) :
    G.u (play q O) = G.u (play p O) := by
  have le (j) : G.u (play p O) j ≤ G.u (play q O) j := by
    by_cases h : j = i
    · subst j; exact ha.invariant.2
    exact hn j h
  funext j
  exact le_antisymm (le_of_not_gt fun h => hp.1 ⟨q⟩ ⟨le,j,h⟩) (le j)

theorem edit_iff {i : Fin N} {p q : Codes G} (hp : Full O p) (ha : Approved G O i p q) :
    Check O i p q ↔ Full O q ∧ G.u (play q O) = G.u (play p O) := by
  constructor
  · rintro ⟨hn,hg,hx⟩
    have hv := values O hp ha hn
    have he : ParetoEfficient G (O := O) ⟨q⟩ := by
      intro τ
      change ¬Dominates G (play q O) _
      unfold Dominates; rw [hv]; exact hp.1 τ
    have hout := (descendant_iff ..).mp ha.invariant.1
    have hr : Resists G O ⟨q⟩ (fun _ => True) := by
      intro r h _
      by_cases hi : r i = q i
      · exact hg r h hi
      change Blocked G (play q O) (changed q r) _
      unfold Blocked; rw [hv]
      apply strong_stability (O := O) ⟨p⟩ hp.2.1 hp.2.2.1 _ h r
      intro j hj
      have hjq := not_not.mp (mt (mem_changed q r j).mpr hj)
      exact hjq.trans (hout j (by rintro rfl; contradiction))
    have hs : ExposureFree G (O := O) ⟨q⟩ := by
      intro r h _
      by_cases hi : r i = q i ∨ r i = p i
      · exact hx r h hi
      have e : changed q r = changed p r := by
        ext j
        by_cases hj : j = i
        · subst j; simp [not_or.mp hi]
        · simp [hout j hj]
      change changed q r ≠ ∅ at h
      change ∀ j, j ∉ changed q r → ∀ a, ¬Exposed G (play q O) (changed q r) _ j a _
      rw [e] at h ⊢
      unfold Exposed; dsimp only; rw [hv]
      exact hp.2.2.2 r h trivial
    obtain ⟨h1,h2⟩ := (resists_iff _).mp hr
    exact ⟨⟨he,h1,h2,hs⟩,hv⟩
  · rintro ⟨hq,hv⟩
    exact ⟨fun j _ => by rw [hv], fun r h _ =>
      (resists_iff (O := O) ⟨q⟩).mpr ⟨hq.2.1,hq.2.2.1⟩ r h trivial,
      fun r h _ => hq.2.2.2 r h trivial⟩

/-- Unrestricted switching among editors, including returns to old editors. -/
inductive Reach (p : Codes G) : Codes G → Prop
  | root : Reach p p
  | next {i q r} (prev : Reach p q) (ha : Approved G O i q r) : Reach p r

/-- Exact prefix criterion: the left side uses checks local to the edited
coordinate. Endpoints include all intermediate edits by the same player. -/
theorem succession_iff {p : Codes G} (hp : Full O p) :
    (∀ q, Reach O p q → ∀ i r, Approved G O i q r → Check O i q r) ↔
    ∀ q, Reach O p q → Full O q ∧ G.u (play q O) = G.u (play p O) := by
  constructor
  · intro h q hq
    induction hq with
    | root => exact ⟨hp,rfl⟩
    | next prev ha ih =>
      obtain ⟨hr,e⟩ := (edit_iff O ih.1 ha).mp (h _ prev _ _ ha)
      exact ⟨hr,e.trans ih.2⟩
  · intro h q hq i r ha
    obtain ⟨hr,er⟩ := h r (.next hq ha)
    obtain ⟨hq',eq⟩ := h q hq
    exact (edit_iff O hq' ha).mpr ⟨hr,er.trans eq.symm⟩

end MultiAgent.Succession
