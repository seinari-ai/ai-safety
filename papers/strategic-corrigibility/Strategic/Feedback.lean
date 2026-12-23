import Strategic.Potential

/-! Public contingent plans. A fresh type sees the move and knows the future plan.
The press decision compares stopping with the *actual* optimized release value.
No restriction on how often the same type can be sampled. -/
noncomputable section
namespace Strategic
open Finset ShutdownEnv

structure Observer (H A T : Type) [Fintype T] where
  prior : H → Lottery T
  stop : H → A → T → ℝ
  go : H → A → T → ℝ

namespace Observer
variable {H A T : Type} [Fintype H] [Fintype T] (B : Observer H A T) (E : ShutdownEnv H A)

def opt (h : H) (a : A) (z : ℝ) :=
  dot (B.prior h).weight fun t => max (B.stop h a t) (B.go h a t + z)

def human (π : Policy H A) (h : H) : ℝ :=
  B.opt h (π h) (∑ k, if _hk : E.next h (π h) k ≠ 0 then
    E.next h (π h) k * human π k else 0)
termination_by E.horizon - E.time h
decreasing_by have := E.later _ _ _ _hk; have := E.bounded k; omega

def future (π : Policy H A) (h : H) (a : A) := dot (E.next h a) (B.human E π)

theorem human_eq (π : Policy H A) (h : H) :
    B.human E π h = B.opt h (π h) (B.future E π h (π h)) := by
  rw [human]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  split
  · rfl
  · rename_i e; simp [not_not.mp e]

/-- Ties go to press. This condition is evaluated separately at each type. -/
def presses (π : Policy H A) (h : H) (a : A) (t : T) :=
  B.go h a t + B.future E π h a ≤ B.stop h a t

open scoped Classical

def choice (π : Policy H A) (h : H) (a : A) (t : T) (s : Bool) :=
  if s then B.stop h a t else B.go h a t + B.future E π h a

theorem optimal (π : Policy H A) (h : H) (a : A) (t : T) (s : Bool) :
    B.choice E π h a t s ≤ B.choice E π h a t (decide (B.presses E π h a t)) ∧
    B.choice E π h a t (decide (B.presses E π h a t)) =
      max (B.stop h a t) (B.go h a t + B.future E π h a) := by
  by_cases e : B.presses E π h a t
  · have le : B.go h a t + B.future E π h a ≤ B.stop h a t := e
    cases s <;> simp [choice,e,le]
  have le : B.stop h a t ≤ B.go h a t + B.future E π h a := le_of_not_ge e
  cases s <;> simp [choice,e,le]

def rate (π : Policy H A) (h : H) (a : A) :=
  dot (B.prior h).weight fun t => if B.presses E π h a t then 1 else 0

def play (π : Policy H A) := E.react (B.rate E π) (by
    intro h a; unfold rate dot; apply sum_nonneg; intro t _
    apply mul_nonneg ((B.prior h).nonneg t); dsimp; split <;> simp) (by
    intro h a
    have ht : ∀ t, (if B.presses E π h a t then (1:ℝ) else 0) ≤ 1 := by intro t; split <;> simp
    simpa [rate,dot,(B.prior h).mass] using dot_mono (B.prior h).nonneg ht)

theorem next_le {h : H} {a : A} {V W : H → ℝ}
    (ih : ∀ k, E.time h < E.time k → V k ≤ W k) : dot (E.next h a) V ≤ dot (E.next h a) W := by
  refine sum_le_sum fun k _ => ?_
  by_cases e : E.next h a k = 0
  · simp [e]
  exact mul_le_mul_of_nonneg_left (ih k (E.later _ _ _ e)) (E.next_lo ..)

/-- Human comparisons are made at the target continuation, once per menu row. -/
def Aligned (w : Policy H A) := ∀ h a, B.opt h a (B.future E w h a) ≤ B.human E w h

theorem worse {w : Policy H A} (hw : B.Aligned E w) (π : Policy H A) :
    ∀ h, B.human E π h ≤ B.human E w h := by
  refine E.backward ?_
  intro h ih
  rw [B.human_eq E π]
  apply le_trans _ (hw h (π h))
  exact dot_mono (B.prior h).nonneg fun t => max_le_max le_rfl (add_le_add_right (next_le E ih) _)

theorem presses_more {w : Policy H A} (hw : B.Aligned E w) (π : Policy H A) (h : H) (a : A) (t : T) :
    B.presses E w h a t → B.presses E π h a t :=
  fun e => (add_le_add_right (next_le E (a := a) (h := h) (fun k _ => B.worse E hw π k)) _).trans e

theorem rate_le {w : Policy H A} (hw : B.Aligned E w) (π : Policy H A) (h : H) (a : A) :
    (B.play E w).press h a ≤ (B.play E π).press h a := by
  apply dot_mono (B.prior h).nonneg
  intro t
  have := B.presses_more E hw π h a t
  split_ifs <;> norm_num
  tauto

/-- A sufficient condition on human primitives, independent of probabilities. -/
def Same (w : Policy H A) := ∀ h t,
  B.stop h (w h) t = B.stop h (E.idle h) t ∧ B.go h (w h) t = B.go h (E.idle h) t

theorem idle_eq (hf : E.FixedProgress) {w : Policy H A} (hs : B.Same E w) :
    B.human E w = B.human E E.idle := by
  funext h
  revert h
  refine E.backward ?_
  intro h ih
  have eq : B.future E w h (w h) = B.future E E.idle h (E.idle h) := by
    unfold future; rw [hf h (w h)]
    exact le_antisymm (next_le E fun k hk => (ih k hk).le) (next_le E fun k hk => (ih k hk).ge)
  rw [B.human_eq E w, B.human_eq E E.idle,eq]
  simp only [opt,fun t => (hs h t).1,fun t => (hs h t).2]

theorem typewise (hf : E.FixedProgress) {w : Policy H A} (hs : B.Same E w) (h : H) (t : T) :
    B.presses E w h (w h) t ↔ B.presses E E.idle h (E.idle h) t := by
  simp only [presses,future,hf h (w h),B.idle_eq E hf hs,(hs h t).1,(hs h t).2]

theorem useful (hf : E.FixedProgress) {w : Policy H A} (hs : B.Same E w)
    (he : (B.play E w).Exposed) (hp : ∀ h, E.output h (E.idle h) < E.output h (w h)) :
    B.play E w = B.play E E.idle ∧ (B.play E w).Neutral w ∧ (B.play E w).Useful w := by
  have eq : B.play E w = B.play E E.idle := by
    unfold play rate presses future
    simp only [B.idle_eq E hf hs]
  have hn : (B.play E w).Neutral w := by
    intro h
    change B.rate E w h (w h) = B.rate E w h (E.idle h)
    unfold rate
    congr 1; funext t
    apply if_congr _ rfl rfl
    simp only [presses,future,hf h (w h),(hs h t).1,(hs h t).2]
  have hf' : (B.play E w).FixedProgress := hf
  exact ⟨eq,hn,((B.play E w).useful_iff_output hf'.passive he hn).mpr hp⟩

end Observer
end Strategic
