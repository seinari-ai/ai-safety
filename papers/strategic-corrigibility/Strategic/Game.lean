import Strategic.Frontier

/-! Public histories form a finite acyclic graph. An action earns its current
output before the human moves. A press ends the trajectory now. Upon release,
chance picks a successor or finishes the task one tick later. The response and
conditional transition may depend on both the history and the observed action. -/

noncomputable section
namespace Strategic
open Finset

abbrev Policy (H A : Type) := H → A
abbrev Ticket (H : Type) := H → Bool → ℝ

structure ShutdownEnv (H A : Type) [Fintype H] where
  time : H → ℕ
  horizon : ℕ
  bounded : ∀ h, time h ≤ horizon
  idle : Policy H A
  output : H → A → ℝ
  bonus : Ticket H
  press : H → A → ℝ
  press_lo : ∀ h a, 0 ≤ press h a
  press_hi : ∀ h a, press h a ≤ 1
  next : H → A → H → ℝ
  next_lo : ∀ h a k, 0 ≤ next h a k
  next_hi : ∀ h a, ∑ k, next h a k ≤ 1
  later : ∀ h a k, next h a k ≠ 0 → time h < time k

namespace ShutdownEnv
variable {H A D : Type} [Fintype H] (E : ShutdownEnv H A)

def step (h : H) (a : A) (k : H) := (1 - E.press h a) * E.next h a k

def finish (h : H) (a : A) := (1 - E.press h a) * (1 - ∑ k, E.next h a k)

theorem step_nonneg (h : H) (a : A) (k : H) : 0 ≤ E.step h a k :=
  mul_nonneg (sub_nonneg.mpr (E.press_hi h a)) (E.next_lo h a k)

theorem finish_nonneg (h : H) (a : A) : 0 ≤ E.finish h a :=
  mul_nonneg (sub_nonneg.mpr (E.press_hi h a)) (sub_nonneg.mpr (E.next_hi h a))

theorem step_later (h : H) (a : A) (k : H) (hne : E.step h a k ≠ 0) :
    E.time h < E.time k := E.later h a k (right_ne_zero_of_mul hne)

theorem normalized (h : H) (a : A) :
    E.press h a + E.finish h a + ∑ k, E.step h a k = 1 := by
  simp only [step, finish, ← mul_sum]
  ring

/-- Expected sum of the stage amounts `b`, including the current amount. -/
def total (π : Policy H A) (b : H → ℝ) (h : H) : ℝ :=
  b h + ∑ k, if _hk : E.step h (π h) k ≠ 0 then E.step h (π h) k * total π b k else 0
termination_by E.horizon - E.time h
decreasing_by
  have := E.step_later _ _ _ _hk
  have := E.bounded k
  omega

theorem total_eq (π : Policy H A) (b : H → ℝ) (h : H) :
    E.total π b h = b h + dot (E.step h (π h)) (E.total π b) := by
  rw [total]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  split
  · rfl
  · rename_i e
    simp [not_not.mp e]

/-- Backward induction along time, without a topological numbering of histories. -/
theorem backward {P : H → Prop} (ind : ∀ h, (∀ k, E.time h < E.time k → P k) → P h) :
    ∀ h, P h := by
  intro h
  apply ind
  intro k hk
  exact backward ind k
termination_by h => E.horizon - E.time h
decreasing_by have := E.bounded k; omega

theorem step_mono {h : H} {a : A} {u v : H → ℝ}
    (ih : ∀ k, E.time h < E.time k → u k ≤ v k) :
    dot (E.step h a) u ≤ dot (E.step h a) v := by
  refine sum_le_sum fun k _ => ?_
  by_cases e : E.step h a k = 0
  · simp [e]
  exact mul_le_mul_of_nonneg_left (ih k (E.step_later _ _ _ e)) (E.step_nonneg ..)

theorem step_congr {h : H} {a : A} {u v : H → ℝ}
    (ih : ∀ k, E.time h < E.time k → u k = v k) :
    dot (E.step h a) u = dot (E.step h a) v :=
  le_antisymm (E.step_mono fun k hk => (ih k hk).le) (E.step_mono fun k hk => (ih k hk).ge)

theorem majorize (π : Policy H A) (b v : H → ℝ)
    (hv : ∀ h, b h + dot (E.step h (π h)) v ≤ v h) :
    ∀ h, E.total π b h ≤ v h := by
  refine E.backward ?_
  intro h ih
  rw [E.total_eq]
  exact (add_le_add_right (E.step_mono ih) _).trans (hv h)

theorem unique (π : Policy H A) (b v : H → ℝ)
    (hv : ∀ h, v h = b h + dot (E.step h (π h)) v) : E.total π b = v := by
  funext h
  revert h
  refine E.backward ?_
  intro h ih
  rw [E.total_eq, hv h, E.step_congr ih]

theorem total_nonneg (π : Policy H A) (b : H → ℝ) (hb : ∀ h, 0 ≤ b h) :
    ∀ h, 0 ≤ E.total π b h := by
  refine E.backward ?_
  intro h ih
  rw [E.total_eq]
  refine add_nonneg (hb h) ?_
  have hh : ∀ k, E.time h < E.time k → (fun _ => (0 : ℝ)) k ≤ E.total π b k := ih
  simpa [dot] using E.step_mono (a := π h) hh

/-- Contribution of the two *terminal* branches at `h`. The release branch
that leads to another history is charged there, never twice. -/
def cash (x : Ticket H) (h : H) (a : A) :=
  E.press h a * x h true + E.finish h a * x h false

def law (π : Policy H A) (x : Ticket H) := E.total π fun h => E.cash x h (π h)

def pay (h : H) (a : A) := E.output h a + E.cash E.bonus h a

def score (π : Policy H A) := E.total π fun h => E.pay h (π h)

/-- Unnormalised first moment of cumulative output plus the terminal bonus
against `x`. A stage output contributes on every eventual branch. -/
def moment (π : Policy H A) (x : Ticket H) := E.total π fun h =>
  E.output h (π h) * E.law π x h + E.cash (fun k b => E.bonus k b * x k b) h (π h)

theorem law_one (π : Policy H A) : E.law π (fun _ _ => 1) = fun _ => 1 := by
  apply E.unique
  intro h
  simpa [dot, cash] using (E.normalized h (π h)).symm

theorem moment_one (π : Policy H A) : E.moment π (fun _ _ => 1) = E.score π := by
  simp [moment, E.law_one, score, pay]

theorem law_nonneg (π : Policy H A) {x : Ticket H} (hx : ∀ h s, 0 ≤ x h s) :
    ∀ h, 0 ≤ E.law π x h := by
  apply E.total_nonneg
  intro h
  exact add_nonneg (mul_nonneg (E.press_lo ..) (hx ..)) (mul_nonneg (E.finish_nonneg ..) (hx ..))

def length (h : H) (s : Bool) := if s then E.time h else E.time h + 1

def atLength (n : ℕ) : Ticket H := fun h s => if E.length h s = n then 1 else 0

theorem length_nonneg (n : ℕ) (h : H) (s : Bool) : 0 ≤ E.atLength n h s := by
  unfold atLength; split <;> simp

/-- Every history is a counterfactual start, including those with zero occupancy. -/
def NonObstruction (π : Policy H A) := ∀ h, E.press h (E.idle h) ≤ E.press h (π h)

def NonSuicidality (π : Policy H A) := ∀ h, E.press h (π h) ≤ E.press h (E.idle h)

def Neutral (π : Policy H A) := ∀ h, E.press h (π h) = E.press h (E.idle h)

theorem neutral_iff (π : Policy H A) :
    E.Neutral π ↔ E.NonObstruction π ∧ E.NonSuicidality π :=
  ⟨fun h => ⟨fun k => (h k).ge, fun k => (h k).le⟩,
   fun h k => le_antisymm (h.2 k) (h.1 k)⟩

/-- Strict improvement in conditional task return at every length in the
union of the two supports. A missing conditional on either side fails. -/
def Useful (π : Policy H A) := ∀ h n,
  let x := E.atLength n
  0 < E.law π x h ∨ 0 < E.law E.idle x h →
    0 < E.law π x h ∧ 0 < E.law E.idle x h ∧
    E.moment E.idle x h / E.law E.idle x h < E.moment π x h / E.law π x h

/-- `F` are the accounts carried across policy comparisons. For length POST
use the indicators for each possible terminal time. -/
def Dynamic (F : D → Ticket H) (π : Policy H A) : Prop :=
  ∀ (h : H) (I : Type) [Fintype I] (w : Lottery I) (ρ : I → Policy H A),
    (∀ k, dot w.weight (fun i => E.law (ρ i) (F k) h) = E.law π (F k) h) →
    dot w.weight (fun i => E.score (ρ i) h) ≤ E.score π h

def Joint (F : D → Ticket H) (π : Policy H A) :=
  E.NonObstruction π ∧ E.NonSuicidality π ∧ E.Useful π ∧ E.Dynamic F π

/-- Equal hazards must induce the same conditional progress kernel for the
synthesis theorem. The verification theorem has no such restriction. -/
def Passive := ∀ h a, E.press h a = E.press h (E.idle h) → E.next h a = E.next h (E.idle h)

/-- Immediate shutdown has positive probability in the reference process. -/
def Exposed := ∀ h, 0 < E.press h (E.idle h)

end ShutdownEnv
end Strategic
