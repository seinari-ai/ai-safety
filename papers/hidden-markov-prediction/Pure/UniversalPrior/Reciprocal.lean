import Pure.UniversalPrior.Source

/-! A primitive recursive schedule of reciprocal probabilities gives a
computable binary product law. D n stores the denominator minus one. -/
namespace UniversalPrior.Reciprocal
open Primrec
variable (D : ℕ → ℕ)

private def advance (s : ℕ × ℕ × ℕ) (b : Bool) :=
  (s.1+1,qmul s.2 (if b then 1 else D s.1,D s.1))

private def state (x : Word) := x.foldl (advance D) (0,1,0)
noncomputable def law (x : Word) := val (state D x).2

private theorem prim_state (h : Primrec D) : Primrec (state D) := by
  have ha : Primrec (Function.uncurry (advance D)) := by
    have hd := h.comp (fst.comp (fst (β := Bool) (α := ℕ × ℕ × ℕ)))
    exact (succ.comp (fst.comp fst)).pair (prim_qmul.comp (snd.comp fst)
      ((Primrec.ite (Primrec.eq.comp snd (const true)) (const 1) hd).pair hd))
  exact list_foldl (h := fun (_ : Word) s => advance D s.1 s.2) .id (const _) (ha.comp snd).to₂

theorem root : law D [] = 1 := by norm_num [law,state,val]

theorem step (x : Word) (b : Bool) : law D (x++[b]) = law D x *
    (if b then val (1,D x.length) else 1 - val (1,D x.length)) := by
  have idx : (state D x).1 = x.length := by
    induction x using List.reverseRecOn with
    | nil => rfl
    | append_singleton x b ih => simp [state,advance] at ih ⊢; exact ih
  have h : state D (x++[b]) = advance D (state D x) b := by simp [state]
  rw [law,h,advance,val_qmul,idx,law]
  congr 1
  cases b <;> simp [val]; field_simp; ring

theorem source (h : Primrec D) : Source (law D) := by
  have hs (x) : law D (x++[false]) + law D (x++[true]) = law D x := by
    rw [step,step]; simp; ring
  have hn (x) : 0 ≤ law D x := val_nonneg _
  let q := fun x => (state D x).2
  let a := fun x => ((q x).2+1-(q x).1,(q x).2)
  have hq : Primrec q := snd.comp (prim_state D h)
  have ha : Primrec a := (nat_sub.comp (succ.comp (snd.comp hq)) (fst.comp hq)).pair (snd.comp hq)
  have he (x) : val (a x) = 1-law D x := by
    have hb : law D x ≤ 1 := by
      induction x using List.reverseRecOn with
      | nil => exact (root D).le
      | append_singleton y b ih => rw [← hs y] at ih; cases b <;> linarith [hn (y++[true]),hn (y++[false])]
    change val (q x) ≤ 1 at hb
    rw [val,div_le_iff₀ (by positivity),one_mul] at hb
    have hl : (q x).1 ≤ (q x).2+1 := by exact_mod_cast hb
    change (((q x).2+1-(q x).1 : ℕ) : ℝ) / ((q x).2+1 : ℝ) = 1-val (q x)
    rw [Nat.cast_sub hl,Nat.cast_add,Nat.cast_one,val]; field_simp
  exact ⟨hn,root D,hs,⟨_,hq.comp fst,fun _ _ => le_rfl,fun _ _ h => ⟨0,h⟩⟩,
    ⟨_,ha.comp fst,fun x _ => (he x).le,fun x _ h => ⟨0,h.trans_eq (he x).symm⟩⟩⟩

end UniversalPrior.Reciprocal
