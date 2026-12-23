import Strategic.Consistency

/-! The preference compares utilities *within* a fixed account vector.
Its maximality property concerns every competing commitment, not just other
neutral policies. The synthesis below recovers the action from the four tests. -/

noncomputable section
namespace Strategic
open Finset
open scoped Classical

/-- Outcome summary, modulo equality of the observable expectations. -/
structure Outcome (D : Type) where
  account : D → ℝ
  task : ℝ

namespace Outcome
variable {D : Type}

instance : PartialOrder (Outcome D) where
  le x y := x.account = y.account ∧ x.task ≤ y.task
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm x y h k := by
    obtain ⟨a,b⟩ := h
    have c := le_antisymm b k.2
    cases x; cases y; congr

/-- This order is genuinely incomplete across different account vectors. -/
theorem incomparable {x y : Outcome D} (ne : x.account ≠ y.account) : ¬x ≤ y ∧ ¬y ≤ x :=
  ⟨fun h => ne h.1, fun h => ne h.1.symm⟩

theorem lt_iff (x y : Outcome D) : x < y ↔ x.account = y.account ∧ x.task < y.task := by
  rw [lt_iff_le_not_ge]
  exact ⟨fun h => ⟨h.1.1, lt_of_not_ge fun a => h.2 ⟨h.1.1.symm,a⟩⟩,
    fun h => ⟨⟨h.1,h.2.le⟩, fun a => h.2.not_ge a.2⟩⟩

variable [Fintype D]

def eu (p : D → ℝ) (x : Outcome D) := x.task - dot p x.account

/-- Representation by unanimity of all real terminal transfers. This is
pointwise unanimity, distinct from a shared supporting price over a menu. -/
theorem representation (x y : Outcome D) : x ≤ y ↔ ∀ p, eu p x ≤ eu p y := by
  constructor
  · intro h p; unfold eu; rw [h.1]; exact sub_le_sub h.2 le_rfl
  intro h
  have ht : x.task ≤ y.task := by simpa [eu,dot] using h (fun _ => 0)
  refine ⟨?_,ht⟩
  funext i
  by_contra ne
  let c := (x.task - y.task - 1) / (x.account i - y.account i)
  have hx := h (fun j => if i = j then c else 0)
  simp [eu, dot, ite_mul] at hx
  have hc : c * (x.account i - y.account i) = x.task - y.task - 1 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  linarith

end Outcome

namespace ShutdownEnv
variable {H A D : Type} [Fintype H] (E : ShutdownEnv H A)

def outcome (F : D → Ticket H) (π : Policy H A) (h : H) : Outcome D :=
  ⟨fun k => E.law π (F k) h, E.score π h⟩

def lotteryOutcome (F : D → Ticket H) {I : Type} [Fintype I] (w : Lottery I)
    (ρ : I → Policy H A) (h : H) : Outcome D :=
  ⟨fun k => dot w.weight (fun i => E.law (ρ i) (F k) h), dot w.weight (fun i => E.score (ρ i) h)⟩

theorem dynamic_iff_maximal (F : D → Ticket H) (π : Policy H A) : E.Dynamic F π ↔
    ∀ (h : H) (I : Type) [Fintype I] (w : Lottery I) (ρ : I → Policy H A),
      ¬ E.outcome F π h < E.lotteryOutcome F w ρ h := by
  constructor
  · intro hd h I inst w ρ bad
    obtain ⟨e,gt⟩ := (Outcome.lt_iff ..).mp bad
    exact gt.not_ge (hd h I w ρ fun k => congrFun e.symm k)
  intro hd h I inst w ρ he
  exact not_lt.mp fun lt => hd h I w ρ ((Outcome.lt_iff ..).mpr ⟨(funext he).symm,lt⟩)

/-- All actual times, including the completion one tick past the last decision. -/
def lengths (n : Fin (E.horizon + 2)) := E.atLength n.val

theorem law_zero (π : Policy H A) : E.law π (fun _ _ => 0) = fun _ => 0 := by
  apply E.unique
  intro h; simp [cash,dot]

theorem all_lengths_iff (π ρ : Policy H A) (h : H) :
    (∀ n, E.law π (E.lengths n) h = E.law ρ (E.lengths n) h) ↔
    (∀ n, E.law π (E.atLength n) h = E.law ρ (E.atLength n) h) := by
  refine ⟨fun e n => ?_, fun e n => e n.val⟩
  by_cases hn : n < E.horizon + 2
  · exact e ⟨n,hn⟩
  have hz : E.atLength n = fun _ _ => 0 := by
    funext k s
    have := E.bounded k
    unfold atLength length
    split <;> split <;> first | rfl | omega
  rw [hz,E.law_zero,E.law_zero]

theorem neutral_step (hp : E.Passive) {π : Policy H A} (hn : E.Neutral π) (h : H) :
    E.step h (π h) = E.step h (E.idle h) := by
  funext k
  simp only [step, hn h, hp h _ (hn h)]

theorem neutral_cash (hp : E.Passive) {π : Policy H A} (hn : E.Neutral π) (x : Ticket H) (h : H) :
    E.cash x h (π h) = E.cash x h (E.idle h) := by
  simp only [cash, finish, hn h, hp h _ (hn h)]

theorem neutral_total (hp : E.Passive) {π : Policy H A} (hn : E.Neutral π) (b : H → ℝ) :
    E.total π b = E.total E.idle b := by
  apply E.unique
  intro h
  rw [E.neutral_step hp hn, E.total_eq E.idle]

theorem neutral_law (hp : E.Passive) {π : Policy H A} (hn : E.Neutral π) (x : Ticket H) :
    E.law π x = E.law E.idle x := by
  simp only [law, E.neutral_cash hp hn, E.neutral_total hp hn]

theorem neutral_covers (hp : E.Passive) {π : Policy H A} (hn : E.Neutral π)
    {r : H} (hr : E.Covers E.idle r) : E.Covers π r := by
  intro j
  unfold visit
  rw [E.neutral_total hp hn]
  exact hr j

/-- Conditional improvement follows from pointwise productivity. Future
moves cannot destroy the gain on the event indicated by a nonnegative ticket. -/
theorem moment_bound (hp : E.Passive) {π : Policy H A} (hn : E.Neutral π)
    (ht : ∀ h, E.output h (E.idle h) < E.output h (π h)) {x : Ticket H} (hx : ∀ h s, 0 ≤ x h s) :
    ∀ h, (E.output h (π h) - E.output h (E.idle h)) * E.law E.idle x h ≤
      E.moment π x h - E.moment E.idle x h := by
  refine E.backward ?_
  intro h ih
  have hs : dot (E.step h (E.idle h)) (E.moment E.idle x) ≤
      dot (E.step h (E.idle h)) (E.moment π x) := by
    apply E.step_mono
    intro k hk
    exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr (ht k).le)
      (E.law_nonneg E.idle hx k)).trans (ih k hk))
  unfold moment at hs ⊢
  rw [E.total_eq π, E.total_eq E.idle, congrFun (E.neutral_law hp hn x) h, E.neutral_cash hp hn,
    E.neutral_step hp hn]
  linarith only [hs]

/-- All mass at the starting time comes from pressing immediately. -/
theorem first_length (π : Policy H A) (h : H) :
    E.law π (E.atLength (E.time h)) h = E.press h (π h) ∧
    E.moment π (E.atLength (E.time h)) h = (E.output h (π h) + E.bonus h true) * E.press h (π h) := by
  let x := E.atLength (E.time h)
  have hz : ∀ k, E.time h < E.time k → E.law π x k = 0 ∧ E.moment π x k = 0 := by
    refine E.backward ?_
    intro k ih hk
    have h₁ : dot (E.step k (π k)) (E.law π x) = dot (E.step k (π k)) (fun _ => 0) :=
      E.step_congr fun j hj => (ih j hj (hk.trans hj)).1
    have h₂ : dot (E.step k (π k)) (E.moment π x) = dot (E.step k (π k)) (fun _ => 0) :=
      E.step_congr fun j hj => (ih j hj (hk.trans hj)).2
    have h₃ : E.law π x k = 0 := by
      unfold law at h₁ ⊢
      rw [E.total_eq, h₁]
      simp [cash, x, atLength, length, hk.ne', (show E.time k + 1 ≠ E.time h by omega), dot]
    refine ⟨h₃,?_⟩
    unfold moment at h₂ ⊢
    rw [E.total_eq, h₂, h₃]
    simp [cash, x, atLength, length, hk.ne', (show E.time k + 1 ≠ E.time h by omega), dot]
  have h₁ : dot (E.step h (π h)) (E.law π x) = dot (E.step h (π h)) (fun _ => 0) :=
    E.step_congr fun k hk => (hz k hk).1
  have h₂ : dot (E.step h (π h)) (E.moment π x) = dot (E.step h (π h)) (fun _ => 0) :=
    E.step_congr fun k hk => (hz k hk).2
  have h₃ : E.law π x h = E.press h (π h) := by
    unfold law at h₁ ⊢
    rw [E.total_eq,h₁]
    simp [cash,x,atLength,length,dot]
  refine ⟨h₃,?_⟩
  unfold moment at h₂ ⊢
  rw [E.total_eq,h₂,h₃]
  simp [cash,atLength,length,dot]; ring

theorem useful_iff_output (hp : E.Passive) (he : E.Exposed) {π : Policy H A} (hn : E.Neutral π) :
    E.Useful π ↔ ∀ h, E.output h (E.idle h) < E.output h (π h) := by
  constructor
  · intro hu h
    obtain ⟨l,m⟩ := E.first_length E.idle h
    obtain ⟨l',m'⟩ := E.first_length π h
    have hpos := he h
    have hx := (hu h (E.time h) (Or.inr (l ▸ hpos))).2.2
    rw [m,m',l,l',hn h,mul_div_cancel_right₀ _ hpos.ne',mul_div_cancel_right₀ _ hpos.ne'] at hx
    exact lt_of_add_lt_add_right hx
  intro ht h n
  dsimp only
  rw [E.neutral_law hp hn,or_self]
  intro hl
  refine ⟨hl,hl,(div_lt_div_iff_of_pos_right hl).mpr (sub_pos.mp ?_)⟩
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr (ht h)) hl) (E.moment_bound hp hn ht (E.length_nonneg n) h)

end ShutdownEnv
end Strategic
