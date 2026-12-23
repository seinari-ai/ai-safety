import Pure.UniversalPrior.Machine

/-! The search needs neither an oracle for real comparisons nor monotone offers.
All tests reduce to finite lists and natural arithmetic. A single fair scheduler
works for every block width, independently of the offers. -/
namespace UniversalPrior
open Primrec

/-- The command encoded by `c` recurs at time `pair c N` for every `N`. -/
theorem fair_schedule (T : Type) [Primcodable T] [Inhabited T] :
    ∃ f : ℕ → T, Primrec f ∧ ∀ c N, ∃ n ≥ N, f n = c := by
  refine ⟨fun n => (@Encodable.decode T _ n.unpair.1).getD default,
    option_getD_default.comp (Primrec.decode.comp (fst.comp unpair)), ?_⟩
  intro c N
  exact ⟨_, Nat.right_le_pair (Encodable.encode c) N, by simp⟩

private theorem prim_mem : PrimrecRel (fun x : Word => fun l : List Word => x ∈ l) :=
  (Primrec.eq.exists_mem_list.comp snd fst).of_eq (by simp)

/-- Rational comparison by positive-denominator cross multiplication. -/
theorem prim_val_le : PrimrecRel (fun a b => val a ≤ val b) := by
  refine (nat_le.comp (nat_mul.comp (fst.comp fst) (succ.comp (snd.comp snd)))
    (nat_mul.comp (fst.comp snd) (succ.comp (snd.comp fst)))).of_eq ?_
  intro p
  dsimp only [val]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast

section
variable {X : Type} [Primcodable X] {k a : X → ℕ} {s : X → State} {x : X → Word}

private theorem prim_kid (hk : Primrec k) (hx : Primrec x) (ha : Primrec a) :
    Primrec (fun z => kid (k z) (x z) (a z)) :=
  list_append.comp hx (bits_prim.comp hk ha)

private theorem prim_prior (hk : Primrec k) (hs : Primrec s) (hx : Primrec x) (ha : Primrec a) :
    PrimrecPred (fun z => prior (k z) (s z) (x z) (a z)) := by
  have h : PrimrecRel (fun b z => kid (k z) (x z) b ∈ (s z).2.1) :=
    prim_mem.comp (prim_kid (hk.comp snd) (hx.comp snd) fst) (fst.comp (snd.comp (hs.comp snd)))
  exact (h.forall_mem_list.comp (list_range.comp ha) .id).of_eq (by simp [prior])

private theorem prim_charge (hk : Primrec k) (hs : Primrec s) (hx : Primrec x) (ha : Primrec a) :
    PrimrecPred (fun z => charge (k z) (s z) (x z) (a z)) := by
  have hm := prim_pow2.comp hk
  refine (Primrec.eq.comp (succ.comp ha) hm).and <|
    (prim_val_le.comp (prim_cost.comp (snd.comp (snd.comp hs)) hx)
      ((const 4).pair (nat_sub.comp hm (const 1)))).of_eq ?_
  intro z
  rw [val_cost]
  simp [val, Nat.cast_sub (Nat.one_le_pow (k z) 2 (by decide))]

/-- Uniform in width, present state and supplied command. -/
theorem prim_step {A : Offer} (hA : Primrec A) {c : X → Cmd}
    (hk : Primrec k) (hs : Primrec s) (hc : Primrec c) :
    Primrec (fun z => step A (k z) (s z) (c z)) := by
  classical
  have hx := fst.comp hc
  have ha := fst.comp (snd.comp hc)
  have hy := prim_kid hk hx ha
  have he := fst.comp hs
  have hl := fst.comp (snd.comp hs)
  have hd := snd.comp (snd.comp hs)
  have hstop : PrimrecPred (fun z => stop A (k z) (s z) (c z).1 (c z).2.2) := by
    refine PrimrecPred.or ?_ (prim_prior hk hs hx (prim_pow2.comp hk))
    refine (prim_val_le.comp (hA.comp (hx.pair (snd.comp (snd.comp hc))))
      (prim_qadd.comp (const (2,0)) (prim_cost.comp hd hx))).not.of_eq ?_
    intro z
    rw [not_le, val_qadd, val_cost]
    simp [val]
  have hvisit : PrimrecPred (fun z => visit (k z) (s z) (c z).1 (c z).2.1) :=
    (nat_lt.comp ha (prim_pow2.comp hk)).and ((prim_prior hk hs hx ha).and
      ((prim_mem.comp hy he).not.and (prim_prefix.not.forall_mem_list.comp hl hy)))
  exact Primrec.ite (prim_mem.comp hx he)
    (Primrec.ite hstop (he.pair ((list_cons.comp hx hl).pair hd))
      (Primrec.ite hvisit (Primrec.ite (prim_charge hk hs hx ha)
        ((list_cons.comp hy he).pair ((list_cons.comp hy hl).pair (list_cons.comp hy hd)))
        ((list_cons.comp hy he).pair (snd.comp hs))) hs)) hs
end

/-- Primitive recursion on time computes the whole state for any primitive recursive schedule. -/
theorem prim_run {A : Offer} {f : ℕ → Cmd} (hA : Primrec A) (hf : Primrec f) :
    Primrec₂ (fun k n => run A k f n) := by
  have h : Primrec₂ (fun k (p : ℕ × State) => step A k p.2 (f p.1)) :=
    prim_step hA fst (snd.comp snd) (hf.comp (fst.comp snd))
  refine (nat_rec (const init) h).of_eq ?_
  intro k n
  induction n with
  | zero => rfl
  | succ n ih => simp only [run, ih]

theorem fair_run (A : Offer) (ha : Primrec A) :
    ∃ f : ℕ → Cmd, (∀ c N, ∃ n ≥ N, f n = c) ∧
      Primrec₂ (fun i n : ℕ => (run A (2*i+3) f n).2.2) := by
  obtain ⟨f, hf, fair⟩ := fair_schedule Cmd
  exact ⟨f, fair, snd.comp (snd.comp ((prim_run ha hf).comp
    (nat_add.comp (nat_mul.comp (const 2) fst) (const 3)) snd))⟩

end UniversalPrior
