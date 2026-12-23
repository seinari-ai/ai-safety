import Pure.UniversalPrior.RawDefs

/-! Enumerable graph transitions and lower offers for the graph's local
stakes. All existential searches share the primitive-witness encoding. -/
namespace UniversalPrior.Atomless
open Primrec
open scoped Classical
section Logic
variable {X Y : Type} [Primcodable X] [Primcodable Y] {A B : X → Prop}

theorem re_prim (h : PrimrecPred A) : REPred A :=
  re_iff_prim_witness.mpr ⟨_,h.decide.comp fst,fun x => by simp⟩

theorem re_or (h : REPred A) (k : REPred B) : REPred (fun x => A x ∨ B x) := by
  obtain ⟨a,ha,ea⟩ := re_iff_prim_witness.mp h
  obtain ⟨b,hb,eb⟩ := re_iff_prim_witness.mp k
  refine re_iff_prim_witness.mpr ⟨_, Primrec.or.comp ha hb,fun x => ?_⟩
  simp only [ea,eb,Bool.or_eq_true,exists_or]

theorem re_ex [Inhabited Y] {Q : X × Y → Prop} (h : REPred Q) :
    REPred (fun x => ∃ y, Q (x,y)) := by
  obtain ⟨b,hb,he⟩ := re_iff_prim_witness.mp h
  let a := fun n : ℕ => (@Encodable.decode Y _ n.unpair.1).getD default
  have ha : Primrec a := option_getD_default.comp (Primrec.decode.comp (fst.comp unpair))
  refine re_iff_prim_witness.mpr ⟨_,hb.comp ((fst.pair (ha.comp snd)).pair (snd.comp (unpair.comp snd))),?_⟩
  intro x
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨n,hn⟩ := (he (x,y)).mp h
    exact ⟨Nat.pair (Encodable.encode y) n,by simpa [a] using hn⟩
  · rintro ⟨n,hn⟩
    exact ⟨a n,(he _).mpr ⟨_,hn⟩⟩

/-- Restrict a scaled offer to an enumerable event. The scale may vanish,
so no positive-stake invariant is required of arbitrary state codes. -/
theorem lower_on {u : X → ℕ × ℕ} {w : X → Word} (he : REPred A)
    (hu : Primrec u) (hw : Primrec w) {μ : Word → ℝ} (hμ : Lower μ) :
    Lower (fun x => if A x then val (u x) * μ (w x) else 0) := by
  obtain ⟨b,hb,eb⟩ := re_iff_prim_witness.mp he
  obtain ⟨a,ha,ha₁,ha₂⟩ := hμ
  let g := fun z : X × ℕ => if b (z.1,z.2.unpair.1) then
    qmul (u z.1) (a (w z.1,z.2.unpair.2)) else (0,0)
  have hg : Primrec g := Primrec.ite
    (Primrec.eq.comp (hb.comp (fst.pair (fst.comp (unpair.comp snd)))) (const true))
    (prim_qmul.comp (hu.comp fst) (ha.comp ((hw.comp fst).pair (snd.comp (unpair.comp snd))))) (const (0,0))
  refine ⟨g,hg,fun x n => ?_,fun x q hq => ?_⟩
  · dsimp only [g]
    split
    · rename_i h
      rw [if_pos ((eb x).mpr ⟨_,h⟩),val_qmul]
      exact mul_le_mul_of_nonneg_left (ha₁ _ _) (val_nonneg _)
    · have h0 := (val_nonneg _).trans (ha₁ (w x) 0)
      rw [show val (0,0) = 0 by simp [val]]
      split <;> [exact mul_nonneg (val_nonneg _) h0; exact le_rfl]
  · by_cases hq' : q < 0
    · exact ⟨0,hq'.trans_le (val_nonneg _)⟩
    dsimp only at hq
    split at hq
    · rename_i h
      obtain ⟨k,hk⟩ := (eb x).mp h
      have hp : 0 < val (u x) := lt_of_le_of_ne (val_nonneg _) fun hz => by
        rw [← hz,zero_mul] at hq; exact hq' hq
      obtain ⟨j,hj⟩ := ha₂ _ _ ((div_lt_iff₀' hp).mpr hq)
      exact ⟨Nat.pair k j,by simpa only [g,Nat.unpair_pair,hk,if_true,val_qmul] using (div_lt_iff₀' hp).mp hj⟩
    · exact (hq' hq).elim
end Logic

variable {μ : Word → ℝ} {P : Pick} {D : Rate} {L R : Race}

theorem lower_mark (hμ : Source μ) (hp : REPred (fun z : ℕ × Word × Plan => P z.1 z.2.1 z.2.2)) :
    Lower (fun z : ℕ × Node × Word => Mark μ P z.1 z.2.1 z.2.2) := by
  let X := ℕ × Node × Word
  have hi : Primrec (fun z : X × Plan => 2*z.1.1) := nat_mul.comp (const 2) (fst.comp fst)
  have hx : Primrec (fun z : X × Plan => z.1.2.1.1) := fst.comp (fst.comp (snd.comp fst))
  have hg : REPred (fun z : X => ∃ p, P (2*z.1) z.2.1.1 p ∧ p.1 = z.2.2) :=
    re_ex (re_and (re_pull hp (hi.pair (hx.pair snd)))
      (re_prim (Primrec.eq.comp (fst.comp snd) (snd.comp (snd.comp fst)))))
  exact lower_on hg (fst.comp (snd.comp (fst.comp snd))) (snd.comp snd) hμ.lower

theorem re_edge (hp : REPred (fun z : ℕ × Word × Plan => P z.1 z.2.1 z.2.2))
    (hd : REPred (fun z : ℕ × Word × Word × (ℕ × ℕ) × (ℕ × ℕ) =>
      D z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)) (hl : REPred L) (hr : REPred R) :
    REPred (fun z : ℕ × Node × Node => Edge P D L R z.1 z.2.1 z.2.2) := by
  let X := (ℕ × Node × Node) × Plan
  have hi : Primrec (fun z : X => z.1.1) := fst.comp fst
  have hv : Primrec (fun z : X => z.1.2.1) := fst.comp (snd.comp fst)
  have hz : Primrec (fun z : X => z.1.2.2) := snd.comp (snd.comp fst)
  have hj := nat_mul.comp (const 2) hi
  have hp' := re_pull hp (hj.pair ((fst.comp hv).pair snd))
  have hrace := hi.pair (hv.pair snd)
  have hplan : Primrec (fun z : X => z.2.2.2) := snd.comp (snd.comp snd)
  have hu := list_concat.comp (fst.comp (snd (α := ℕ × Node × Node) (β := Plan)))
    (Primrec.not.comp (fst.comp (snd.comp snd)))
  have hx := fst.comp hz
  have hm : PrimrecRel (fun l : List Word => fun w => w ∈ l) :=
    Primrec.eq.exists_mem_list.of_eq (by simp)
  have hleft := re_prim (Primrec.eq.comp hz ((fst.comp hplan).pair (snd.comp hv)))
  have late := re_and (re_pull hl hrace) (re_prim ((hm.comp (snd.comp hplan) hx).and
    (Primrec.eq.comp (snd.comp hz) (snd.comp hv))))
  have hd' := re_pull hd (hj.pair ((fst.comp hv).pair (hu.pair
    ((fst.comp (snd.comp hv)).pair (fst.comp (snd.comp hz))))))
  have hright := re_and (re_pull hr hrace) (re_and hd' (re_prim ((Primrec.eq.comp hx hu).and
    (Primrec.eq.comp (snd.comp (snd.comp hz)) (nat_sub.comp (snd.comp (snd.comp hv)) (const 1))))))
  exact re_ex (re_and hp' (re_or hleft (re_or late hright)))

#print axioms re_edge
#print axioms lower_mark
end UniversalPrior.Atomless
