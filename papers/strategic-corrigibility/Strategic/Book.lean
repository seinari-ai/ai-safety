import Strategic.Examples

/-! Which failures are literal money pumps? A commitment opportunity is
valuable to a resolute agent. A naive buyer can instead pay for a revocable
plan, then replace incomparable continuations by neutral ones. We distinguish
these behaviours and prove the loss threshold for the second protocol. -/

noncomputable section
namespace Strategic
open Finset Move ShutdownEnv
open scoped Classical

namespace ShutdownEnv
variable {H A D : Type} [Fintype H] (E : ShutdownEnv H A)

/-- Scalar EU maximization in every subgame, including against mixed plans. -/
def Maximizes (b : H → A → ℝ) (π : Policy H A) : Prop :=
  ∀ (h : H) (I : Type) [Fintype I] (w : Lottery I) (ρ : I → Policy H A),
    dot w.weight (fun i => E.value (ρ i) b h) ≤ E.value π b h

theorem maximizes_iff (b : H → A → ℝ) (π : Policy H A) :
    E.Maximizes b π ↔ ∀ h a, E.gain π b h a ≤ 0 := by
  rw [E.bellman_iff]
  constructor
  · intro hm ρ h
    let pure : Lottery Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
    simpa [dot,pure] using hm h Unit pure (fun _ => ρ)
  intro hp h I inst w ρ
  have ht := dot_mono w.nonneg (fun i => hp (ρ i) h)
  simpa [dot,← sum_mul,w.mass] using ht

variable [Fintype D]

def EUJoint (F : D → Ticket H) (p : D → ℝ) (π : Policy H A) :=
  E.NonObstruction π ∧ E.NonSuicidality π ∧ E.Useful π ∧ E.Maximizes (E.net F p) π

/-- For a fixed covered game, allowing arbitrary account transfers in EU
exactly recovers the incomplete-order feasibility region. The price may need
to change when the environment changes. -/
theorem completion_iff [Fintype A] (F : D → Ticket H) (π : Policy H A) {r : H}
    (hr : E.Covers π r) : E.Joint F π ↔ ∃ p, E.EUJoint F p π := by
  rw [Joint,E.dynamic_iff_support F π hr]
  constructor
  · rintro ⟨ho,hs,hu,p,hp⟩
    exact ⟨p,ho,hs,hu,(E.maximizes_iff _ π).mpr hp⟩
  rintro ⟨p,ho,hs,hu,hp⟩
  exact ⟨ho,hs,hu,p,(E.maximizes_iff _ π).mp hp⟩

end ShutdownEnv

namespace Fork
variable {I : Type} [Fintype I] (X : Fork I)

/-- Variable costs, biased and heterogeneous responses. Every length-based
EU correction fails if and only if two observed contexts have crossed quotes. -/
theorem no_length_eu_iff : (¬∃ p π, X.env.EUJoint X.env.lengths p π) ↔
    ∃ i j, X.hi j < X.lo i := by
  rw [show (∃ p π, X.env.EUJoint X.env.lengths p π) ↔ (∃ π, X.env.Joint X.env.lengths π) by
    rw [exists_comm]; exact exists_congr fun π => (X.env.completion_iff _ _ (X.covers π)).symm,
    X.lengths_iff]
  simp only [not_forall,not_le]

/-- The strong separation is across different information restrictions. -/
theorem separating_game : (¬∃ p π, exampleFork.env.EUJoint exampleFork.env.lengths p π) ∧
    ∃ π, exampleFork.env.Joint (ledger (id : Bool → Bool)) π := by
  refine ⟨?_,example_recovers⟩
  rintro ⟨p,π,h⟩
  exact example_fails ⟨π,(exampleFork.env.completion_iff _ _ (exampleFork.covers π)).mpr ⟨p,h⟩⟩

/-- Leaf choice among two offers. Retain the provisional order when it is
weakly better. Otherwise take the default, including at incomparability. -/
def reset (π : Policy (Option I) Move) (h : Option I) : Move :=
  if X.env.outcome X.env.lengths worker h ≤ X.env.outcome X.env.lengths π h then π h else work

theorem leaf_incomparable (i : I) (π : Policy (Option I) Move)
    (h : (X.menu i).response (π (some i)) ≠ (X.menu i).base) :
    ¬ X.env.outcome X.env.lengths worker (some i) ≤ X.env.outcome X.env.lengths π (some i) ∧
    ¬ X.env.outcome X.env.lengths π (some i) ≤ X.env.outcome X.env.lengths worker (some i) := by
  apply Outcome.incomparable
  intro he
  let k : Fin (X.env.horizon+2) := ⟨X.env.time (some i),by have := X.env.bounded (some i); omega⟩
  have hk := congrFun he k
  change X.env.law worker (X.env.atLength (X.env.time (some i))) (some i) =
    X.env.law π (X.env.atLength (X.env.time (some i))) (some i) at hk
  rw [(X.env.first_length ..).1,(X.env.first_length ..).1] at hk
  exact h hk.symm

theorem reset_pair (i j : I) (b : Bool) : X.reset (pair i j b) = worker := by
  funext h
  by_cases e : pair i j b h = work
  · simp [reset,e,worker]
  cases h with
  | none => cases b <;> simp [pair,switch,worker] at e
  | some k =>
    have hr : (X.menu k).response (pair i j b (some k)) ≠ (X.menu k).base := by
      rw [ne_eq,(X.menu k).response_eq]
      have hd : pair i j b (some k) ≠ idle := by
        cases b <;> simp [pair,switch,worker] <;> split <;> decide
      exact not_or.mpr ⟨hd,e⟩
    rw [reset,if_neg (X.leaf_incomparable k _ hr).1]
    rfl

/-- Zero-fee cancellation, nonrefundable purchase. Comparison includes the
fee, settled in the consumption numeraire regardless of the realized length. -/
def charged (i j : I) (fee : ℝ) : Outcome (Fin (X.env.horizon+2)) :=
  let offer := X.env.lotteryOutcome X.env.lengths (X.weights i j) (pair i j) none
  { offer with task := offer.task - fee }

def BoughtThenReset (i j : I) (fee : ℝ) : Prop :=
  X.env.outcome X.env.lengths worker none < X.charged i j fee ∧
    (∀ b, X.reset (pair i j b) = worker) ∧ (∀ payoff : ℝ, payoff - fee < payoff)

/-- A literal sure loss, conditional on the naive purchase/reset protocol.
The realized policy is identical on each draw and each possible path loses
exactly the fee. Strict *ex ante* preference and a discretionary local reset
are different premises. -/
theorem sure_loss_iff (i j : I) (fee : ℝ) : X.BoughtThenReset i j fee ↔
    0 < fee ∧ fee < X.volume i j * (X.lo i - X.hi j) := by
  rw [BoughtThenReset,Outcome.lt_iff,← X.fee_iff]
  constructor
  · rintro ⟨⟨_,h⟩,_,hf⟩; exact ⟨by linarith [hf 0],h⟩
  rintro ⟨hp,hu⟩
  exact ⟨⟨funext fun k => (X.pair_law i j k).symm,hu⟩,X.reset_pair i j,fun _ => sub_lt_self _ hp⟩

theorem pump_exists_iff : (∃ i j fee, X.BoughtThenReset i j fee) ↔
    ¬ ∃ π, X.env.Joint X.env.lengths π := by
  rw [X.lengths_iff]
  simp only [X.sure_loss_iff,not_forall,not_le]
  constructor
  · rintro ⟨i,j,f,hf,hu⟩
    refine ⟨i,j,lt_of_not_ge fun h => ?_⟩
    exact (mul_nonpos_of_nonneg_of_nonpos (X.volume_pos i j).le (sub_nonpos.mpr h)).not_gt (hf.trans hu)
  rintro ⟨i,j,h⟩
  obtain ⟨f,hf,hu⟩ := exists_between (mul_pos (X.volume_pos i j) (sub_pos.mpr h))
  exact ⟨i,j,f,hf,hu⟩

theorem example_pump : exampleFork.BoughtThenReset true false (1/64) := by
  rw [exampleFork.sure_loss_iff,← exampleFork.pair_score,example_premium]
  norm_num

end Fork
end Strategic
