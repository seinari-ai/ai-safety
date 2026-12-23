import Pure.UniversalPrior.Effectivity
import Mathlib.Computability.RE
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Exact correspondence with the recursively enumerable strict rational cut
used in Lattimore–Hutter §2. Signed rational codes are differences of two
nonnegative rational codes; all codes, including unreduced ones, are tested. -/
namespace UniversalPrior
open Primrec Nat.Partrec.Code
variable {X : Type} [Primcodable X] {f : X → ℝ}

def LowerCut (f : X → ℝ) : Prop :=
  REPred (fun z : X × (ℕ × ℕ) × (ℕ × ℕ) => val z.2.1 - val z.2.2 < f z.1)

/-- Unbounded search over a primitive recursive witness is semidecidable.
Conversely the witness can be just a time bound for universal simulation. -/
theorem re_iff_prim_witness {P : X → Prop} : REPred P ↔
    ∃ b : X × ℕ → Bool, Primrec b ∧ ∀ x, P x ↔ ∃ n, b (x,n) = true := by
  constructor
  · intro hp
    obtain ⟨c, hc⟩ := exists_code.mp hp
    refine ⟨fun z => (evaln z.2 c (Encodable.encode z.1)).isSome,
      option_isSome.comp (primrec_evaln.comp ((snd.pair (const c)).pair (Primrec.encode.comp fst))), ?_⟩
    intro x
    have e : (eval c (Encodable.encode x)).Dom ↔ P x := by
      rw [hc]; simp [Part.dom_iff_mem]
    rw [← e, Part.dom_iff_mem]
    simp only [evaln_complete, Option.isSome_iff_exists, Option.mem_def]
    exact exists_comm
  · rintro ⟨b, hb, h⟩
    have ht : Partrec (fun x => Nat.rfind fun n => Part.some (b (x,n))) :=
      Partrec.rfind hb.to_comp.partrec
    refine ht.dom_re.of_eq fun x => ?_
    exact (Nat.rfind_dom (p := fun n => Part.some (b (x,n)))).trans (by simp [h])

theorem Lower.cut (hf : Lower f) : LowerCut f := by
  obtain ⟨a, ha, hle, hlt⟩ := hf
  let P := fun z : (X × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
    ¬ val (qadd (a (z.1.1,z.2)) z.1.2.2) ≤ val z.1.2.1
  have hp : PrimrecPred P := (prim_val_le.comp
    (prim_qadd.comp (ha.comp ((fst.comp fst).pair snd)) (snd.comp (snd.comp fst)))
    (fst.comp (snd.comp fst))).not
  refine re_iff_prim_witness.mpr ⟨fun z => decide (P z), hp.decide, ?_⟩
  intro z
  simp only [decide_eq_true_eq, P, not_le, val_qadd, ← sub_lt_iff_lt_add]
  exact ⟨hlt z.1 _, fun ⟨n, hn⟩ => hn.trans_le (hle _ n)⟩

/-- Every nonnegative rational has an offer code. -/
theorem rat_offer (q : ℚ) (hq : 0 ≤ q) : ∃ u, val u = (q : ℝ) := by
  refine ⟨(q.num.toNat, q.den - 1), ?_⟩
  have hd : 1 ≤ q.den := q.den_pos
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  simp [val, Rat.cast_def, Nat.cast_sub hd]
  exact_mod_cast Int.toNat_of_nonneg hn

theorem signed_codes (q : ℚ) : ∃ u v, val u - val v = (q : ℝ) := by
  rcases le_total 0 q with h|h
  · obtain ⟨u, hu⟩ := rat_offer _ h
    exact ⟨u,(0,0), by rw [hu]; simp [val]⟩
  · obtain ⟨v, hv⟩ := rat_offer (-q) (by simpa using h)
    exact ⟨(0,0),v, by rw [hv]; simp [val]⟩

theorem LowerCut.lower (hf : LowerCut f) (h : ∀ x, 0 ≤ f x) : Lower f := by
  obtain ⟨b, hb, he⟩ := re_iff_prim_witness.mp hf
  have H (x : X) (u : ℕ × ℕ) : val u < f x ↔ ∃ t, b ((x,u,(0,0)),t) = true := by
    simpa [val] using he (x,u,(0,0))
  let a := fun z : X × ℕ => Denumerable.ofNat ((ℕ × ℕ) × ℕ) z.2
  have ha : Primrec a := (Primrec.ofNat _).comp snd
  refine ⟨fun z => if b ((z.1,(a z).1,(0,0)),(a z).2) then (a z).1 else (0,0), ?_, ?_, ?_⟩
  · exact Primrec.ite (Primrec.eq.comp (hb.comp
      ((fst.pair ((fst.comp ha).pair (const (0,0)))).pair (snd.comp ha))) (const true))
      (fst.comp ha) (const (0,0))
  · intro x n
    dsimp only
    split
    · exact ((H _ _).mpr ⟨(a (x,n)).2, by assumption⟩).le
    · simpa [val] using h x
  · intro x q hq
    by_cases hq0 : q < 0
    · exact ⟨0, hq0.trans_le (val_nonneg _)⟩
    obtain ⟨r, hqr, hr⟩ := exists_rat_btwn hq
    obtain ⟨u, hu⟩ := rat_offer r (by exact_mod_cast (le_of_not_gt hq0).trans hqr.le)
    obtain ⟨t, ht⟩ := (H x u).mp (hu.trans_lt hr)
    exact ⟨Encodable.encode (u,t), by simpa only [a, Denumerable.ofNat_encode, ht, if_true, hu] using hqr⟩

theorem lower_iff_cut (h : ∀ x, 0 ≤ f x) : Lower f ↔ LowerCut f :=
  ⟨Lower.cut, fun hf => hf.lower h⟩

end UniversalPrior
