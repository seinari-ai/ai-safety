import Pure.UniversalPrior.HiddenLevels
import Pure.UniversalPrior.WeakHoles
import Pure.UniversalPrior.WeakEnum

/-! A universal sequence of probes, cut off at k and closed downwards.
Prepending one successful probe negates every k-level answer on its own
index. This also covers k = 0, where the sole old answer is false. -/
namespace UniversalPrior.Hidden
open Primrec Atomless
open scoped Classical

theorem nested_before {p : ℕ → Prop} (h : ∀ i, p (i+1) → p i) {i j : ℕ} (l : i ≤ j) (a : p j) : p i := by
  induction l with
  | refl => exact a
  | step _ ih => exact ih (h _ a)

theorem switch {p q : ℕ → Prop} (h : ∀ i, p (i+1) → p i) (cut : ∃ k, ¬p k)
    (z : q 0) (e : ∀ j, q (j+1) ↔ p j) :
    (∃ i : ℕ, q (2*i) ∧ ¬q (2*i+1)) ↔ ¬ (∃ i : ℕ, p (2*i) ∧ ¬p (2*i+1)) := by
  constructor
  · rintro ⟨i,hi,hn⟩ ⟨j,hj,hf⟩
    by_cases le : i ≤ j
    · exact hn ((e _).mpr (nested_before h (by omega) hj))
    · rw [show 2*i = (2*i-1)+1 by omega,e] at hi
      exact hf (nested_before h (by omega) hi)
  · intro hn
    let m := Nat.find cut
    have hm : ¬p m := Nat.find_spec cut
    have yes (i) (l : i < m) : p i := not_not.mp (Nat.find_min cut l)
    have ev : 2*(m/2) = m := by
      by_contra ne; exact hn ⟨m/2,yes _ (by omega),by rwa [show 2*(m/2)+1 = m by omega]⟩
    refine ⟨m/2,by rw [ev]; cases me : m with
      | zero => exact z
      | succ a => exact (e a).mpr (yes a (by omega)),by rwa [ev,e]⟩

theorem strict_level (k : ℕ) : ∃ A, Level (k+1) A ∧ ¬ Level k A := by
  obtain ⟨U,hu,all⟩ := Weak.enumerate (ℕ × ℕ)
  let Q := fun x i => i ≤ k ∧ ∀ j < i, U x (x,j)
  have he : REPred (fun z : ℕ × ℕ => Q z.1 z.2) := re_and (re_prim (nat_le.comp snd (const k)))
    (Weak.re_bounded (p := fun z : (ℕ × ℕ) × ℕ => U z.1.1 (z.1.1,z.2)) snd
      (re_pull hu ((fst.comp fst).pair ((fst.comp fst).pair snd))))
  refine ⟨fun x => ∃ i : ℕ, Q x (2*i) ∧ ¬Q x (2*i+1),⟨Q,he,?_,?_,fun _ => Iff.rfl⟩,?_⟩
  · rintro x i ⟨l,h⟩; exact ⟨by omega,fun j hj => h j (by omega)⟩
  · exact fun x h => (Nat.not_succ_le_self k) h.1
  rintro ⟨P,hp,hm,hk,iff⟩
  change ∀ x, ¬P x k at hk
  obtain ⟨x,_,hx⟩ := all _ hp 0
  have e (i) : Q x (i+1) ↔ P x i := by
    unfold Q; rw [hx]; constructor
    · exact fun h => h.2 i (by omega)
    · intro hi; exact ⟨by by_contra! bad; exact hk x (nested_before (hm x) (by omega) hi),
        fun j hj => nested_before (hm x) (by omega) hi⟩
  exact iff_not_self ((iff x).symm.trans (switch (hm x) ⟨k,hk x⟩
    (show Q x 0 from ⟨Nat.zero_le _,fun _ h => by omega⟩) e))

#print axioms strict_level
end UniversalPrior.Hidden
