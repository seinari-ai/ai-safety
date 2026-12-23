import Strategic.Accounts

/-! An independent evaluation of terminal outcomes: propagate sunk production
forward, and apply an arbitrary utility once at termination. This verifies the
moment recursions used for conditional competence and the nonlinear EU games. -/

noncomputable section
namespace Strategic
open Finset

structure Trajectory (H : Type) where
  last : H
  pressed : Bool
  output : ℝ

namespace ShutdownEnv
variable {H A : Type} [Fintype H] (E : ShutdownEnv H A)

def endpoint (h : H) (s : Bool) (z : ℝ) : Trajectory H := ⟨h,s,z + E.bonus h s⟩

def expect (π : Policy H A) (u : Trajectory H → ℝ) (z : ℝ) (h : H) : ℝ :=
  let a := π h
  let y := z + E.output h a
  E.press h a * u (E.endpoint h true y) + E.finish h a * u (E.endpoint h false y) +
    ∑ k, if _hk : E.step h a k ≠ 0 then E.step h a k * expect π u y k else 0
termination_by E.horizon - E.time h
decreasing_by
  have := E.step_later _ _ _ _hk
  have := E.bounded k
  omega

theorem expect_eq (π : Policy H A) (u : Trajectory H → ℝ) (z : ℝ) (h : H) :
    E.expect π u z h =
      E.press h (π h) * u (E.endpoint h true (z + E.output h (π h))) +
      E.finish h (π h) * u (E.endpoint h false (z + E.output h (π h))) +
      dot (E.step h (π h)) (E.expect π u (z + E.output h (π h))) := by
  rw [expect]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  split
  · rfl
  rename_i e
  simp [not_not.mp e]

theorem expect_law (π : Policy H A) (x : Ticket H) : ∀ h z,
    E.expect π (fun t => x t.last t.pressed) z h = E.law π x h := by
  refine E.backward ?_
  intro h ih z
  have hd : dot (E.step h (π h)) (E.expect π (fun t => x t.last t.pressed) (z + E.output h (π h))) =
      dot (E.step h (π h)) (E.law π x) := E.step_congr fun k hk => ih k hk _
  rw [E.expect_eq,hd,law,E.total_eq]; rfl

theorem expect_moment (π : Policy H A) (x : Ticket H) : ∀ h z,
    E.expect π (fun t => t.output * x t.last t.pressed) z h = z * E.law π x h + E.moment π x h := by
  refine E.backward ?_
  intro h ih z
  let y := z + E.output h (π h)
  have hd : dot (E.step h (π h)) (E.expect π (fun t => t.output * x t.last t.pressed) y) =
      y * dot (E.step h (π h)) (E.law π x) + dot (E.step h (π h)) (E.moment π x) := by
    have e : dot (E.step h (π h)) (E.expect π (fun t => t.output * x t.last t.pressed) y) =
        dot (E.step h (π h)) (fun k => y * E.law π x k + E.moment π x k) :=
      E.step_congr fun k hk => ih k hk y
    rw [e]
    simp only [dot,mul_add,sum_add_distrib,mul_sum]
    congr 1; exact sum_congr rfl fun _ _ => mul_left_comm ..
  have hl : E.law π x h = E.cash x h (π h) + dot (E.step h (π h)) (E.law π x) := E.total_eq ..
  have hm : E.moment π x h = E.output h (π h) * E.law π x h +
      E.cash (fun k b => E.bonus k b * x k b) h (π h) + dot (E.step h (π h)) (E.moment π x) := E.total_eq ..
  rw [E.expect_eq,hd,hm,hl]
  simp only [cash,endpoint,y]; ring

theorem expect_score (π : Policy H A) (h : H) (z : ℝ) :
    E.expect π Trajectory.output z h = z + E.score π h := by
  simpa [E.moment_one,E.law_one] using E.expect_moment π (fun _ _ => 1) h z

theorem normalize_lengths (π : Policy H A) : ∀ h, ∑ n, E.law π (E.lengths n) h = 1 := by
  have hs : ∀ h s, ∑ n, E.lengths n h s = 1 := by
    intro h s
    let j : Fin (E.horizon+2) := ⟨E.length h s,by
      have := E.bounded h; unfold length; split <;> omega⟩
    have he : ∀ n, E.lengths n h s = if j = n then 1 else 0 := by
      intro n; simp only [Fin.ext_iff]; rfl
    simp only [he,sum_ite_eq,mem_univ,if_true]
  refine E.backward ?_
  intro h ih
  have hd : ∑ n, dot (E.step h (π h)) (E.law π (E.lengths n)) = ∑ k, E.step h (π h) k := by
    unfold dot; rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    by_cases e : E.step h (π h) k = 0
    · simp [e]
    rw [← mul_sum,ih k (E.step_later _ _ _ e),mul_one]
  have he : ∀ n, E.law π (E.lengths n) h = E.cash (E.lengths n) h (π h) +
      dot (E.step h (π h)) (E.law π (E.lengths n)) := fun _ => E.total_eq ..
  simp only [he,sum_add_distrib,hd,cash,← mul_sum,hs,mul_one,E.normalized]

end ShutdownEnv

end Strategic
