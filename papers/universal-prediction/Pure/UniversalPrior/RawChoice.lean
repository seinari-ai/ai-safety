import Pure.UniversalPrior.Split

/-! Two applications of the least-certificate selector: disjoint reduction
of enumerable events, and a rational multiplier with strict slack. -/
namespace UniversalPrior.Atomless
open Primrec

/-- Assign a simultaneous hit to exactly one side, without deciding either complement. -/
theorem race {X : Type} [Primcodable X] {A B : X → Prop} (ha : REPred A) (hb : REPred B) :
    ∃ L R : X → Prop, REPred L ∧ REPred R ∧ ∀ x, (L x → A x) ∧ (R x → B x) ∧
      (A x ∨ B x → L x ∨ R x) ∧ ¬(L x ∧ R x) := by
  obtain ⟨a,ha,ea⟩ := re_iff_prim_witness.mp ha
  obtain ⟨b,hb,eb⟩ := re_iff_prim_witness.mp hb
  let P := fun z : X × Bool => if z.2 then A z.1 else B z.1
  have he : REPred P := by
    have hp : Primrec (fun z : (X × Bool) × ℕ => (z.1.1,z.2)) := (fst.comp fst).pair snd
    refine re_iff_prim_witness.mpr ⟨_, Primrec.ite (Primrec.eq.comp (snd.comp fst) (const true))
      (ha.comp hp) (hb.comp hp), ?_⟩
    rintro ⟨x,_|_⟩ <;> simp [P,ea,eb]
  obtain ⟨D,hd,hu,hg⟩ := select (f := fun _ i => i) he snd
  refine ⟨fun x => D x true,fun x => D x false,re_pull hd (Primrec.id.pair (const true)),
    re_pull hd (Primrec.id.pair (const false)),fun x => ?_⟩
  have e (i) (hi : D x i) : P (x,i) := by obtain ⟨_,hp,rfl⟩ := hg x i hi; exact hp
  refine ⟨e true,e false,?_,?_⟩
  · intro h
    obtain ⟨i,hi,_⟩ := hu x (h.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩))
    cases i <;> simp [hi]
  · rintro ⟨hl,hr⟩
    exact (by decide : true ≠ false) ((hu x ⟨_,e _ hl⟩).unique hl hr)

private abbrev Input := ℕ × Word × Word × (ℕ × ℕ)
private def Fits (μ : Word → ℝ) (z : Input) (q : ℕ × ℕ) : Prop :=
  (1-2*e z.1) * (val z.2.2.2 * μ z.2.1) < val q * μ z.2.2.1 ∧
  val q * μ z.2.2.1 < (1-e z.1) * (val z.2.2.2 * μ z.2.1)

variable {μ : Word → ℝ}

private theorem fits_re (h : Source μ) : REPred (fun z : Input × (ℕ × ℕ) => Fits μ z.1 z.2) := by
  let X := Input × (ℕ × ℕ)
  have hj : Primrec (fun z : X => 2^(z.1.1+5)) := prim_pow2.comp (nat_add.comp (fst.comp fst) (const 5))
  have hx : Primrec (fun z : X => z.1.2.1) := fst.comp (snd.comp fst)
  have hu : Primrec (fun z : X => z.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have hs : Primrec (fun z : X => z.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  have a := nat_mul.comp (fst.comp hs) (succ.comp (snd.comp (Primrec.snd (α := Input) (β := ℕ × ℕ))))
  have b := nat_mul.comp hj (nat_mul.comp (fst.comp snd) (succ.comp (snd.comp hs)))
  have lo := h.re_compare h.lower hx hu (nat_mul.comp (nat_sub.comp hj (const 2)) a) b
  have hi := h.re_compare h.lower hu hx b (nat_mul.comp (nat_sub.comp hj (const 1)) a)
  refine (re_and lo hi).of_eq fun z => ?_
  have hn : 2 ≤ 2^(z.1.1+5) := le_trans (by decide : 2 ≤ 2^5) (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [Fits,e,val,Nat.cast_sub hn,Nat.cast_sub (show 1 ≤ 2^(z.1.1+5) by omega),
    Nat.cast_mul,Nat.cast_zero,zero_add,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_succ]
  refine and_congr ?_ ?_ <;> field_simp

/-- The rational code is unique by the certificate race, even for unreduced fractions. -/
theorem ratios (hμ : Source μ) :
    ∃ D : ℕ → Word → Word → (ℕ × ℕ) → (ℕ × ℕ) → Prop,
      REPred (fun z : ℕ × Word × Word × (ℕ × ℕ) × (ℕ × ℕ) => D z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ∧
      (∀ j x u s, 0 < μ x → 0 < μ u → 0 < val s → ∃! q, D j x u s q) ∧
      ∀ j x u s q, D j x u s q → (1-2*e j)*(val s*μ x) < val q * μ u ∧
        val q * μ u < (1-e j)*(val s*μ x) ∧ 0 < val q := by
  obtain ⟨R,hr,hu,hg⟩ := select (f := fun _ q => q) (fits_re hμ) snd
  refine ⟨fun j x u s => R (j,x,u,s),?_,?_,?_⟩
  · let X := ℕ × Word × Word × (ℕ × ℕ) × (ℕ × ℕ)
    have ht : Primrec (fun z : X => z.2.2.2) := snd.comp (snd.comp snd)
    exact re_pull hr ((fst.pair ((fst.comp snd).pair ((fst.comp (snd.comp snd)).pair
      (fst.comp ht)))).pair (snd.comp ht))
  · intro j x u s hx hv hs
    apply hu
    have hm := mul_pos hs hx
    have he : 0 < 1-2*e j := by linarith [e_le j]
    have lt := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (show 1-2*e j < 1-e j by linarith [e_pos j]) hm) hv
    obtain ⟨r,hlo,hhi⟩ := exists_rat_btwn lt
    obtain ⟨q,hq⟩ := rat_offer r (by exact_mod_cast ((div_pos (mul_pos he hm) hv).trans hlo).le)
    rw [← hq] at hlo hhi
    exact ⟨q,(div_lt_iff₀ hv).mp hlo,(lt_div_iff₀ hv).mp hhi⟩
  · intro j x u s q hq
    obtain ⟨_,⟨hl,hh⟩,rfl⟩ := hg _ _ hq
    have hl' : 0 ≤ (1-2*e j)*(val s*μ x) := mul_nonneg (by linarith [e_le j])
      (mul_nonneg (val_nonneg _) (hμ.nonneg _))
    exact ⟨hl,hh,pos_of_mul_pos_left (hl'.trans_lt hl) (hμ.nonneg _)⟩

end UniversalPrior.Atomless
