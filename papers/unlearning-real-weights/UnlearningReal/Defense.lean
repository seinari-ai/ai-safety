import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-! At an immutable boundary, count what even an unrestricted nonlinear decoder
can recover. Each example has its own index, so repeated observations count. -/

namespace UnlearningReal
open Finset
variable {I O C : Type*}

/-- Perfect predictions factor through an observation exactly when the target is
constant on each fiber. This also applies to infinite families of inputs. -/
theorem decoder_iff [Nonempty C] (obs : I → O) (target : I → C) :
    (∃ d : O → C, ∀ i, d (obs i) = target i) ↔
    ∀ i j, obs i = obs j → target i = target j := by
  classical
  constructor
  · rintro ⟨d, h⟩ i j e
    rw [← h i, ← h j, e]
  · intro h
    let d : O → C := fun o => if a : ∃ i, obs i = o then target a.choose else Classical.arbitrary C
    refine ⟨d, fun i => ?_⟩
    have hi : ∃ j, obs j = obs i := ⟨i, rfl⟩
    simp only [d, dif_pos hi]
    exact h _ _ hi.choose_spec

variable [DecidableEq C] [DecidableEq O]

def hits (s : Finset I) (obs : I → O) (target : I → C) (d : O → C) : ℕ :=
  #{i ∈ s | d (obs i) = target i}

def countAt (s : Finset I) (obs : I → O) (target : I → C) (o : O) (c : C) : ℕ :=
  #{i ∈ s | obs i = o ∧ c = target i}

theorem by_cell (s : Finset I) (obs : I → O) (target : I → C) (d : O → C) :
    hits s obs target d = ∑ o ∈ s.image obs, countAt s obs target o (d o) := by
  have hf : (↑{i ∈ s | d (obs i) = target i} : Set I).MapsTo obs ↑(s.image obs) := by
    intro i hi
    exact mem_image_of_mem _ (mem_filter.mp hi).1
  unfold hits
  rw [card_eq_sum_card_fiberwise hf]
  refine sum_congr rfl fun o _ => congrArg Finset.card ?_
  ext i
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hs, he⟩, rfl⟩; exact ⟨hs, rfl, he⟩
  · rintro ⟨hs, rfl, he⟩; exact ⟨⟨hs, he⟩, rfl⟩

/-- The obstruction is quantitative and tight. A single decoder simultaneously
attains the majority count in every fiber. Its existence allows oracle access to
labels; upper bounds apply even to a decoder trained on the entire test set. -/
theorem collision_frontier [Fintype C] [Nonempty C]
    (s : Finset I) (obs : I → O) (target : I → C) :
    IsGreatest {n | ∃ d : O → C, hits s obs target d = n}
      (∑ o ∈ s.image obs, univ.sup (countAt s obs target o)) := by
  constructor
  · have hm : ∀ o, ∃ c, countAt s obs target o c = univ.sup (countAt s obs target o) := by
      intro o
      obtain ⟨c, hc, h⟩ := univ.exists_max_image (countAt s obs target o) univ_nonempty
      exact ⟨c, le_antisymm (le_sup hc) (Finset.sup_le h)⟩
    choose d hd using hm
    exact ⟨d, (by_cell s obs target d).trans (sum_congr rfl fun o _ => hd o)⟩
  · rintro _ ⟨d, rfl⟩
    rw [by_cell]
    exact sum_le_sum fun o _ => le_sup (mem_univ (d o))

end UnlearningReal
