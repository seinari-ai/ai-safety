import UnlearningReal.Calibration

/-! Exact state restoration on a nonlinear model. `z` and `h` are arbitrary
functions of a prompt, giving the edited feature coordinates and the clean
residual. The released residual is `h i - D (z i)`. Only the edit acts linearly.
A measurement is one vector response on a coordinate from the benign pool. -/

noncomputable section
namespace UnlearningReal
open Module LinearMap Submodule

variable {F V Y : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F V] [FiniteDimensional F Y]

/-- Full residual-rank curve under known corrections. This is a minimum over
all sequences, not a claim about a particular singular-value decomposition. -/
theorem residual_frontier (A : V →ₗ[F] Y) (k t : ℕ) :
    IsLeast {n | ∃ X : V →ₗ[F] Y, Steps k t X ∧ rk (A - X) = n} (rk A - t*k) := by
  have lower : ∀ X : V →ₗ[F] Y, Steps k t X → rk A - t*k ≤ rk (A - X) := by
    intro X h
    have hq := (steps_iff k t X).mp h
    have hr := rank_sum (A - X) X
    rw [sub_add_cancel] at hr
    omega
  constructor
  · obtain ⟨L, M, hl, hm, eq⟩ := split_rank A (min (t*k) (rk A)) (min_le_right _ _)
    have hs := (steps_iff k t L).mpr (hl.trans (min_le_left _ _))
    have hm' : A - L = M := by rw [eq, add_sub_cancel_left]
    exact ⟨L, hs, le_antisymm (hm' ▸ (show rk M ≤ rk A - t*k by omega)) (lower L hs)⟩
  · rintro _ ⟨X, hx, rfl⟩
    exact lower X hx

variable {I : Type*}

/-- The quantifier order grants the transcript but withholds the hidden
correction. Requiring success on each prompt also restores every frozen
function of that residual, by substitution. -/
def Replay (A : V →ₗ[F] Y) (r : ℕ) (measured : Set V) (z : I → V) (h : I → Y)
    (k t : ℕ) : Prop :=
  ∃ X : V →ₗ[F] Y, Steps k t X ∧ ∀ D : V →ₗ[F] Y,
    rk D ≤ r → Set.EqOn D A measured → ∀ i, h i - D (z i) + X (z i) = h i

omit [FiniteDimensional F V] [FiniteDimensional F Y] in
lemma replay_eq (h d x : Y) : h - d + x = h ↔ x = d := by
  rw [sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]

theorem replay_iff [Nontrivial Y] (A : V →ₗ[F] Y) {r : ℕ} (hr : 0 < r) (ha : rk A ≤ r)
    (measured : Set V) (z : I → V) (hz : span F (Set.range z) = ⊤) (h : I → Y) (k t : ℕ) :
    Replay A r measured z h k t ↔ span F measured = ⊤ ∧ rk A ≤ t*k := by
  constructor
  · rintro ⟨X, hx, works⟩
    have unique : ∀ D, Compatible A (span F measured) r D → X = D := by
      intro D hd
      apply LinearMap.ext_on_range hz
      exact fun i => (replay_eq _ _ _).mp
        (works D hd.1 (fun v hv => hd.2 v (subset_span hv)) i)
    have eq := unique A ⟨ha, fun _ _ => rfl⟩
    refine ⟨Submodule.eq_top_iff'.mpr ?_, eq ▸ (steps_iff k t X).mp hx⟩
    intro v
    by_contra hv
    obtain ⟨D, hd, ne⟩ := ambiguous A (span F measured) hr ha hv
    exact ne (LinearMap.congr_fun ((unique D hd).symm.trans eq) v)
  · rintro ⟨hs, hq⟩
    refine ⟨A, (steps_iff k t A).mpr hq, fun D _ hD i => ?_⟩
    rw [LinearMap.ext_on hs hD, sub_add_cancel]

/-- Exact joint budget, even if the benign pool is infinite. A spanning
pool supplies a subset attaining the lower bound. Repeating a measurement
supplies no new coordinate. The evaluation coordinates may differ completely. -/
theorem query_step_frontier [Nontrivial Y] (A : V →ₗ[F] Y) {r : ℕ} (hr : 0 < r)
    (ha : rk A ≤ r) (pool : Set V) (z : I → V) (hz : span F (Set.range z) = ⊤)
    (h : I → Y) (m k t : ℕ) :
    (∃ Q : Finset V, ↑Q ⊆ pool ∧ Q.card ≤ m ∧ Replay A r Q z h k t) ↔
      span F pool = ⊤ ∧ finrank F V ≤ m ∧ rk A ≤ t*k := by
  constructor
  · rintro ⟨Q, hp, hm, success⟩
    obtain ⟨hs, hq⟩ := (replay_iff A hr ha Q z hz h k t).mp success
    have hdim : finrank F (span F (↑Q : Set V)) ≤ Q.card := finrank_span_finset_le_card Q
    rw [hs, finrank_top] at hdim
    exact ⟨top_unique (hs ▸ (span_mono (R := F) hp)), hdim.trans hm, hq⟩
  · rintro ⟨hp, hm, hq⟩
    obtain ⟨Q, sub, card, hs, _⟩ := exists_finset_span_eq_linearIndepOn F pool
    rw [hp, finrank_top] at card
    exact ⟨Q, sub, card.trans_le hm, (replay_iff A hr ha Q z hz h k t).mpr ⟨hs.trans hp, hq⟩⟩

end UnlearningReal
