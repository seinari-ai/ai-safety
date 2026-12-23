import Control.Master
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Control.Law
open Finset

theorem uniform {X : Type} (s : Finset X) (hs : s.Nonempty) :
    ∃ p : Law ℝ X, ∀ f, p.avg f = (∑ x ∈ s, f x) / s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert x s hx ih =>
    rcases s.eq_empty_or_nonempty with he | hn
    · subst s; exact ⟨.pure x, by simp⟩
    obtain ⟨p, hp⟩ := ih hn
    have h : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hn
    refine ⟨.mix ⟨1 / (s.card + 1 : ℝ), by positivity,
      (div_le_one (by positivity)).mpr (by simp)⟩ (.pure x) p, fun f => ?_⟩
    simp only [Law.avg_mix, Law.avg_pure, hp, sum_insert hx, card_insert_of_notMem hx,
      Nat.cast_add, Nat.cast_one]
    field_simp
    ring

end Control.Law
