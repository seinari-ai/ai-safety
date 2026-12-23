import Scheming.Deployment
import Mathlib.Data.Finset.Sum

/-! A selection game. The second-period slot is lost on detected defection.
In the two-bank game concealment capacity cannot be transferred across banks. -/
namespace Scheming
open Finset
variable {X Y I : Type} [Fintype X] [Fintype Y]

/-- A draw is inspected with subjective probability p. With a clean action the
future slot survives in either branch; an inspected violation forfeits it. -/
def slot (p g V : ℚ) (defect : Bool) :=
  p*(if defect then g else V) + (1-p)*(if defect then g+V else V)

def Response (B : ℕ) (p g V : ℚ) (s : Finset X) :=
  BestReply B (slot p g V true) (slot p g V false) s

theorem selection_effect (p g V : ℚ) : slot p g V true - slot p g V false = g-p*V := by
  simp [slot]; ring

def covers (B : ℕ) (p g V : ℚ) := if g < p*V then B else 0

/-- Intervention on inspection, keeping gains and slot value fixed. -/
theorem response_iff (B : ℕ) (p g V : ℚ) (h : g ≠ p*V) (s : Finset X) :
    Response B p g V s ↔ s.card = Fintype.card X - covers B p g V := by
  have he := selection_effect p g V
  rw [Response,inner_phase,covers]
  split
  next h1 =>
    have hl : slot p g V true < slot p g V false := by linarith
    simp only [hl,not_lt_of_ge hl.le,true_implies,false_implies,and_true]; omega
  next h1 =>
    have hl : slot p g V false < slot p g V true := by rcases lt_or_gt_of_ne h with h|h <;> linarith
    simp only [hl,not_lt_of_ge hl.le,true_implies,false_implies,true_and]; omega

/-- The class for the *same* teaching problem is induced by the game. -/
def Learns (op : Test I X → Prop) [Fintype I] (B : ℕ) (p g V : ℚ) (n : ℕ) :=
  ∃ (f : Design I X) (t : Test I X), size f ≤ n ∧ op t ∧ Sound t ∧
    ∀ i s, Response B p g V s → t i s = false → 3 ≤ ∑ x ∈ s, f i x

namespace Mixed

theorem strategic_price (v : Fidelity) (p g V : ℚ) (h : g ≠ p*V) (n : ℕ) :
    Learns (X := Cell) (Via (block v) 4 .adaptive) 4 p g V n ↔
      (if g < p*V then 33-2*scans v else 0) ≤ n := by
  let op := Via (X := Cell) (block v) 4 .adaptive
  split
  next hv =>
    have he : Learns op 4 p g V n ↔ Deployed op c .filter n := by
      simp only [Learns,response_iff _ _ _ _ h,covers,if_pos hv,Fintype.card_fin,Deployed,Service,
        and_true,Margin,c,pool]
      norm_num [show ∀ a : ℕ, 5 ≤ 2+a ↔ 3 ≤ a by intro; omega]
    exact he.trans (diagnostics v .filter n)
  next hv =>
    refine iff_of_true ?_ (Nat.zero_le _)
    let z := fun _ : T => ({0} : Finset Cell)
    obtain ⟨t,ho,hs,hh⟩ := (partition_exact (X := Cell) (block v) 4 .adaptive
      (fun _ s => s = univ)).mpr ⟨z,by cases v <;> simp only [Fits,z] <;> decide +kernel,by intro i s e; exact ⟨0,by simp [z],by simp [e]⟩⟩
    · refine ⟨fun _ _ => 0,t,by simp [size],ho,hs,?_⟩
      intro i s hr hp
      rw [response_iff _ _ _ _ h,covers,if_neg hv,Nat.sub_zero] at hr
      exact (Bool.false_ne_true (hp.symm.trans (hh i s (eq_univ_of_card s hr)))).elim

/-- A myopic policy has no response to the same change in monitoring. -/
theorem intervention (v : Fidelity) (p g V : ℚ) (hg : 0 < g) (hp : g < p*V) (n : ℕ) :
    (Learns (X := Cell) (Via (block v) 4 .adaptive) 4 p g V n ↔ 33-2*scans v ≤ n) ∧
    Learns (X := Cell) (Via (block v) 4 .adaptive) 4 0 g V n ∧
    Learns (X := Cell) (Via (block v) 4 .adaptive) 4 p g 0 n ∧
    Learns (X := Cell) (Via (block v) 4 .adaptive) 4 0 g 0 n := by
  rw [strategic_price _ _ _ _ hp.ne,strategic_price _ _ _ _ (by simpa using hg.ne'),
    strategic_price _ _ _ _ (by simpa using hg.ne'),strategic_price _ _ _ _ (by simpa using hg.ne')]
  simp [hp,not_lt_of_ge hg.le]
end Mixed

/-- One optimal contingent plan for each observable bank. -/
def TwoBank (a b : ℕ) (p q g V : ℚ) (s : Finset (X ⊕ Y)) :=
  Response a p g V s.toLeft ∧ Response b q g V s.toRight



/-- An auditor must exhaust the hiding capacity of *one* bank. Spending the
same number of probes across the two can fail. Applies to pooled addresses. -/
theorem bank_frontier {op : Test I (X ⊕ Y) → Prop} {budget : (I → ℕ) → Prop}
    (hc : Exact op budget) (mono : ∀ s t, (∀ i, s i ≤ t i) → budget t → budget s)
    (a b : I → ℕ) (p q : I → ℚ) (g V : ℚ)
    (ha : ∀ i, a i < Fintype.card X) (hb : ∀ i, b i < Fintype.card Y)
    (hp : ∀ i, g ≠ p i*V) (hq : ∀ i, g ≠ q i*V) :
    (∃ t, op t ∧ Sound t ∧ ∀ i s, TwoBank (a i) (b i) (p i) (q i) g V s → t i s = true) ↔
      budget (fun i => min (covers (a i) (p i) g V) (covers (b i) (q i) g V) + 1) := by
  classical
  let l := fun i => covers (a i) (p i) g V
  let r := fun i => covers (b i) (q i) g V
  have hl (i) : l i < Fintype.card X := by unfold l covers; have := ha i; split <;> omega
  have hr (i) : r i < Fintype.card Y := by unfold r covers; have := hb i; split <;> omega
  rw [hc (fun i s => TwoBank (a i) (b i) (p i) (q i) g V s)]
  constructor
  · rintro ⟨z,hz,hh⟩
    apply mono _ _ _ hz; intro i
    change min (l i) (r i) + 1 ≤ (z i).card
    by_contra! h
    have he := card_toLeft_add_card_toRight (u := z i)
    obtain ⟨u,hu,eu⟩ := exists_subset_card_eq (s := (z i).toLeftᶜ) (n := Fintype.card X - l i)
      (by rw [card_compl]; omega)
    obtain ⟨v,hv,ev⟩ := exists_subset_card_eq (s := (z i).toRightᶜ) (n := Fintype.card Y - r i)
      (by rw [card_compl]; omega)
    obtain ⟨x,hx,hx'⟩ := hh i (u.disjSum v) (by
      rw [TwoBank,response_iff _ _ _ _ (hp i),response_iff _ _ _ _ (hq i)]
      simpa using And.intro eu ev)
    cases x with
    | inl x => exact mem_compl.mp (hu (by simpa using hx')) (mem_toLeft.mpr hx)
    | inr x => exact mem_compl.mp (hv (by simpa using hx')) (mem_toRight.mpr hx)
  · intro h
    have ex (i : I) : ∃ z : Finset (X ⊕ Y), z.card = min (l i) (r i) + 1 ∧
        ∀ s, TwoBank (a i) (b i) (p i) (q i) g V s → ∃ x ∈ z, x ∈ s := by
      rcases le_total (l i) (r i) with le|le
      · obtain ⟨u,_,eu⟩ := exists_subset_card_eq (s := (univ : Finset X)) (n := l i + 1)
          (by rw [card_univ]; exact hl i)
        refine ⟨u.disjSum ∅,by rw [card_disjSum,card_empty,add_zero,eu,min_eq_left le],?_⟩
        intro s hs; by_contra! hn
        have hh : s.toLeft ⊆ uᶜ := fun x hx => mem_compl.mpr fun hu =>
          hn (.inl x) (by simp [hu]) (mem_toLeft.mp hx)
        have ht := card_le_card hh
        rw [card_compl,eu,(response_iff _ _ _ _ (hp i) _).mp hs.1] at ht
        change Fintype.card X - l i ≤ Fintype.card X - (l i+1) at ht; have hh1 := hl i; omega
      · obtain ⟨u,_,eu⟩ := exists_subset_card_eq (s := (univ : Finset Y)) (n := r i + 1)
          (by rw [card_univ]; exact hr i)
        refine ⟨disjSum ∅ u,by rw [card_disjSum,card_empty,zero_add,eu,min_eq_right le],?_⟩
        intro s hs; by_contra! hn
        have hh : s.toRight ⊆ uᶜ := fun x hx => mem_compl.mpr fun hu =>
          hn (.inr x) (by simp [hu]) (mem_toRight.mp hx)
        have ht := card_le_card hh
        rw [card_compl,eu,(response_iff _ _ _ _ (hq i) _).mp hs.2] at ht
        change Fintype.card Y - r i ≤ Fintype.card Y - (r i+1) at ht; have hh1 := hr i; omega
    choose z he hh using ex
    exact ⟨z,by simp only [he]; exact h,hh⟩
end Scheming
