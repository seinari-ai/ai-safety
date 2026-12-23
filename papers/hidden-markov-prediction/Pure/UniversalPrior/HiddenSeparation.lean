import Pure.UniversalPrior.HiddenLadder

namespace UniversalPrior.Hidden
open Atomless Primrec
open scoped Classical

private theorem one_level {A : ℕ → Prop} (h : REPred A) {k : ℕ} (hk : 0 < k) : Level k A := by
  refine ⟨fun x i => A x ∧ i = 0,re_and (re_pull h fst) (re_prim (Primrec.eq.comp snd (const 0))),
    fun _ _ e => by have := e.2; omega,fun _ e => hk.ne' e.2,fun x => ?_⟩
  exact ⟨fun a => ⟨0,⟨a,rfl⟩,fun e => by have := e.2; omega⟩,fun ⟨_,h,_⟩ => h.1⟩

private theorem hard_level (n : ℕ) : ∃ A, Level (2*n+1) A ∧ ¬ Level (2*n) A ∧ ¬ ComputablePred A := by
  by_cases hn : n = 0
  · subst n
    obtain ⟨U,hu,all⟩ := Weak.enumerate ℕ
    let A := fun x => U x x
    have ha : REPred A := re_pull hu (Primrec.id.pair .id)
    have no : ¬ ComputablePred A := by
      intro cp; obtain ⟨x,_,hx⟩ := all _ cp.not.to_re 0
      exact iff_not_self (iff_of_eq (congrFun hx x))
    refine ⟨A,one_level ha (by decide),?_,no⟩
    rintro ⟨P,_,h,h0,e⟩
    obtain ⟨x,_,hx⟩ := all _ (re_prim (Primrec.eq.comp (Primrec.id (α := ℕ)) .id)) 0
    obtain ⟨i,hi,_⟩ := (e x).mp (by unfold A; rw [hx])
    exact h0 x (nested_before (h x) (Nat.zero_le _) hi)
  obtain ⟨A,h,lo⟩ := strict_level (2*n)
  exact ⟨A,h,lo,fun hc => lo (one_level hc.to_re (by omega))⟩

/-- Rational values supplied by real names can have undecidable support,
even with one state. An explicit rational code would decide support. -/
theorem sharp_noncomputable (n : ℕ) : ∃ c : ℕ → Chain (Fin (n+1)), NamedRational c ∧
    ¬Level (2*n) (fun x => Branch (c x)) ∧ ¬ ComputablePred (fun x => Branch (c x)) := by
  obtain ⟨A,h,hn,hc⟩ := hard_level n
  obtain ⟨c,ha,e⟩ := realize h
  refine ⟨c,ha,?_⟩
  rw [show (fun x => Branch (c x)) = A by exact funext fun x => propext (e x)]
  exact ⟨hn,hc⟩

#print axioms sharp_noncomputable
end UniversalPrior.Hidden
