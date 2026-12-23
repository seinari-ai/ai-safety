import Debate.Capacity

/-!
# The sharp speech threshold for finding a single disputed witness

Every essential coordinate gives a pair that can be distinguished by that
coordinate alone. For existential claims one honest word achieves the
resulting additive lower bound, with no promise on the pattern of witnesses.
-/
noncomputable section
namespace Debate.Dispute
open Finset Classical
variable {W Q : Type} [Fintype Q] {D : Dispute W Q} {p : Coin} {k m : ℕ}

/-- A question can be the unique point of disagreement for a true/false pair. -/
def Essential (D : Dispute W Q) (i : Q) := ∃ x y, D.root x = true ∧ D.root y = false ∧
  ∀ q, Probe.differs (D.answer x q) (D.answer y q) = true ↔ i = q

def unitPacking (h : ∀ i, D.Essential i) : Packing D Q := by
  choose x y hx hy hd using h
  exact ⟨x,y,hx,hy,fun _ => 1,fun _ => zero_le_one,fun q => by simp [hd]⟩

lemma effective_card (h : ∀ i, D.Essential i) :
    ∑ i, (unitPacking h).weight i = (Fintype.card Q : ℝ) := by
  simp [unitPacking]

/-- The communication cost adds to, rather than replaces, the number of
checks. All public randomization, early stopping and adaptive schedules in
`Access` are covered. -/
theorem essential_lower [Nonempty Q] (h : ∀ i, D.Essential i)
    (hp : 1/2 < p.val) (hq : p.val < 1)
    (hs : D.Feasible p (2*k+1) m (opt (cap p) (2*k+1))) : bits Q + (2*k+1) ≤ m := by
  have ht := (unitPacking h).tradeoff hs
  rw [effective_card,mul_right_comm] at ht
  have hg := odd_gain (cap p) (by simpa only [cap,max_eq_right hp.le] using hp)
    (by simpa only [cap,max_eq_right hp.le] using hq) k
  have he := (mul_le_mul_iff_left₀ (sub_pos.mpr hg)).mp ht
  have e : Fintype.card Q * 2^(2*k+1) ≤ 2^m := by exact_mod_cast he
  have hm : 2*k+1 ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans e)
  have hc : Fintype.card Q ≤ 2^(m-(2*k+1)) :=
    Nat.le_of_mul_le_mul_right (e.trans_eq (Nat.pow_sub_mul_pow _ hm).symm) (by positivity)
  have hl : bits Q ≤ m-(2*k+1) := Nat.clog_le_of_le_pow hc
  omega

namespace Search
variable (Q : Type) [Fintype Q] [Nonempty Q]

def existsWitness : Dispute (Q → Bool) Q where
  root w := decide (∃ i, w i = true)
  answer w q := some (w q)

lemma essential (i : Q) : (existsWitness Q).Essential i := by
  refine ⟨fun q => decide (i = q),fun _ => false,?_,?_,fun q => ?_⟩ <;>
    simp [existsWitness,Probe.differs]

def select (w : Q → Bool) := if h : ∃ q, w q = true then h.choose else Classical.arbitrary Q

lemma select_ok (w : Q → Bool) : w (select Q w) = (existsWitness Q).root w := by
  unfold select; split
  next h => simpa [existsWitness,h] using h.choose_spec
  next h =>
    have hw : ∀ q, w q = false := fun q => Bool.eq_false_iff.mpr fun e => h ⟨q,e⟩
    simp [existsWitness,hw]

/-- The dishonest proponent can send any codeword, including an unused one. -/
def contest : Trial (Q → Bool) := Trial.send true (fun w => code Q (select Q w)) fun u =>
  .inspect ((existsWitness Q).oriented (decode Q u) true)

lemma valid : (existsWitness Q).Contest (contest Q) :=
  Contest.send _ _ _ fun _ => .inspect _ _

lemma cost : (contest Q).speech ≤ bits Q := by
  simpa [contest] using Trial.send_speech (m := 0) true (fun w => code Q (select Q w))
    (fun u => Trial.inspect ((existsWitness Q).oriented (decode Q u) true)) (fun _ => le_rfl)

lemma sound (p : Coin) (w : Q → Bool) :
    p.val ≤ (contest Q).success (existsWitness Q).root p w := by
  apply Trial.send_good; intro u hu
  have h : w (decode Q u) = (existsWitness Q).root w := by
    cases he : (existsWitness Q).root w
    · have ht : ¬∃ i, w i = true := by simpa [existsWitness] using he
      exact Bool.eq_false_iff.mpr fun e => ht ⟨_,e⟩
    · rw [hu he,decode_code,select_ok Q w,he]
  rw [Trial.success,if_pos]
  simpa [oriented,existsWitness] using h

theorem optimal {n : ℕ} (hm : bits Q + n ≤ m) (p : Coin) (δ : ℝ) :
    (existsWitness Q).Feasible p n m δ ↔ opt (cap p) n ≤ δ := by
  obtain ⟨i⟩ := ‹Nonempty Q›
  obtain ⟨x,y,hx,hy,_⟩ := essential Q i
  exact (valid Q).optimal hx hy (sound Q p) ((Nat.add_le_add_right (cost Q) _).trans hm) δ

/-- Exact minimum transcript length for the optimal error with an odd
number of conditionally fallible paid observations. -/
theorem sharp (hp : 1/2 < p.val) (hq : p.val < 1) (k m : ℕ) :
    (existsWitness Q).Feasible p (2*k+1) m (opt (cap p) (2*k+1)) ↔
      bits Q + (2*k+1) ≤ m :=
  ⟨essential_lower (essential Q) hp hq,fun hm => (optimal Q hm p _).mpr le_rfl⟩

end Search
end Debate.Dispute
