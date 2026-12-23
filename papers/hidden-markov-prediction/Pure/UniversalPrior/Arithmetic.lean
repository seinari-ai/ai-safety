import Pure.UniversalPrior.Core
import Mathlib.Tactic.FieldSimp

/-! Arithmetic on nonnegative rational offers. The second component stores the
predecessor of the denominator. No reduction to lowest terms is needed. -/
namespace UniversalPrior

open Primrec

private def den (a b : ℕ × ℕ) : ℕ := a.2 * (b.2 + 1) + b.2

def qadd (a b : ℕ × ℕ) : ℕ × ℕ :=
  (a.1 * (b.2 + 1) + b.1 * (a.2 + 1), den a b)

def qmul (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 * b.1, den a b)

private theorem prim_den : Primrec₂ den :=
  nat_add.comp (nat_mul.comp (snd.comp fst) (succ.comp (snd.comp snd))) (snd.comp snd)

theorem prim_qadd : Primrec₂ qadd :=
  (nat_add.comp (nat_mul.comp (fst.comp fst) (succ.comp (snd.comp snd)))
    (nat_mul.comp (fst.comp snd) (succ.comp (snd.comp fst)))).pair prim_den

theorem prim_qmul : Primrec₂ qmul :=
  (nat_mul.comp (fst.comp fst) (fst.comp snd)).pair prim_den

theorem val_nonneg (a : ℕ × ℕ) : 0 ≤ val a := by unfold val; positivity

private theorem den_eq (a b : ℕ × ℕ) :
    (den a b : ℝ) + 1 = (a.2 + 1 : ℝ) * (b.2 + 1 : ℝ) := by
  unfold den; push_cast; ring

theorem val_qadd (a b : ℕ × ℕ) : val (qadd a b) = val a + val b := by
  simp only [val, qadd, den_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem val_qmul (a b : ℕ × ℕ) : val (qmul a b) = val a * val b := by
  simp only [val, qmul, den_eq, Nat.cast_mul, div_mul_div_comm]

theorem prim_pow2 : Primrec (fun n : ℕ => (2 : ℕ) ^ n) :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (.const 2) .id

theorem Lower.add {X : Type} [Primcodable X] {M d : X → ℝ} (h : Lower M) (k : Lower d) : Lower (fun x => M x + d x) := by
  obtain ⟨a,ha,la,ga⟩ := h
  obtain ⟨b,hb,lb,gb⟩ := k
  refine ⟨_,prim_qadd.comp (ha.comp (fst.pair (fst.comp (unpair.comp snd))))
    (hb.comp (fst.pair (snd.comp (unpair.comp snd)))),fun x n => ?_,fun x q hq => ?_⟩
  · rw [val_qadd]; exact add_le_add (la _ _) (lb _ _)
  · obtain ⟨i,hi⟩ := ga x (q-d x) (by linarith)
    obtain ⟨j,hj⟩ := gb x (q-val (a (x,i))) (by linarith)
    exact ⟨Nat.pair i j,by simp only [Nat.unpair_pair,val_qadd]; linarith⟩

end UniversalPrior
