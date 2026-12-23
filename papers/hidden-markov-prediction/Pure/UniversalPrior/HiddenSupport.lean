import Pure.UniversalPrior.Hidden
import Pure.UniversalPrior.WeakGuardDefs

/-! Subset construction decides support, even when the posterior takes
infinitely many values. A greedy continuation uses the same automaton. -/
namespace UniversalPrior.Hidden
open Finset Primrec Weak
open scoped Classical
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

private abbrev States (S : Type) [Fintype S] := List.Vector Bool (Fintype.card S)

theorem support : PrimrecPred (fun x => 0 < law c x) := by
  let e := Fintype.equivFin S
  let vec (p : S → Prop) := List.Vector.ofFn (fun i => decide (p (e.symm i)))
  have read (p : S → Prop) (s : S) : (vec p).get (e s) = true ↔ p s := by simp [vec]
  let move (v : States S) (b : Bool) := vec (fun t => ∃ s, v.get (e s) = true ∧ 0 < c.step s b t)
  let run (x : Word) := x.foldl move (vec (fun t => 0 < c.initial t))
  have hr : Primrec run := list_foldl (h := fun (_ : Word) p => move p.1 p.2) .id (const _)
    ((dom_finite (Function.uncurry move)).comp snd).to₂
  have eq (x : Word) (t : S) : (run x).get (e t) = true ↔ 0 < flow c x t := by
    induction x using List.reverseRecOn generalizing t with
    | nil => rw [flow_nil]; exact read (fun t => 0 < c.initial t) t
    | append_singleton x b ih =>
      have aux (s : S) : 0 < flow c x s * c.step s b t ↔ 0 < flow c x s ∧ 0 < c.step s b t :=
        ⟨fun h => ⟨pos_of_mul_pos_left h (step_nonneg _ _ _ _),pos_of_mul_pos_right h (flow_nonneg _ _ _)⟩,
          fun h => mul_pos h.1 h.2⟩
      rw [show run (x++[b]) = move (run x) b by simp [run,List.foldl_append],flow_append]
      simp only [move,read,ih,kernel_bit,sum_pos_iff_of_nonneg (fun s _ =>
        mul_nonneg (flow_nonneg c x s) (step_nonneg c s b t)),mem_univ,true_and,aux]
  let yes (v : States S) := decide (∃ t, v.get (e t) = true)
  refine (Primrec.eq.comp ((dom_finite yes).comp hr) (const true)).of_eq ?_
  intro x
  simp only [yes,decide_eq_true_eq,eq,law,sum_pos_iff_of_nonneg (fun t _ => flow_nonneg c x t),mem_univ,true_and]

private noncomputable def extend (x : Word) : ℕ → Word
  | 0 => []
  | n+1 => let y := extend x n; y ++ [decide (0 < law c ((x++y)++[true]))]

theorem pattern (x : Word) (hx : 0 < law c x) : ∃ p : ℕ → Word, Primrec p ∧
    ∀ i, (p i).length = i ∧ 0 < law c (x++p i) := by
  refine ⟨extend c x,?_,?_⟩
  · have h : Primrec₂ (fun (_ : ℕ) (u : ℕ × Word) => u.2 ++ [decide (0 < law c ((x++u.2)++[true]))]) :=
      list_concat.comp (snd.comp snd) ((support c).decide.comp
        (list_concat.comp (list_append.comp (const _) (snd.comp snd)) (const true)))
    refine ((nat_rec (const []) h).comp (const 0) .id).of_eq ?_
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [id_eq] at ih ⊢; simp only [extend,ih]
  intro i; induction i with
  | zero => simp [extend,hx]
  | succ n ih =>
    rw [extend]
    refine ⟨by simp [ih.1],?_⟩
    rw [← List.append_assoc]
    by_cases h : 0 < law c ((x++extend c x n)++[true])
    · rw [decide_eq_true h]; exact h
    · rw [decide_eq_false h]; linarith [law_step c (x++extend c x n),ih.2]

#print axioms support
#print axioms pattern
end UniversalPrior.Hidden
