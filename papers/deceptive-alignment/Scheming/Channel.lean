import Scheming.Threshold

/-! A verifiable partition. A trial still tests a single original address.
An inconsistent block/address pair is a constant-zero question. -/
namespace Scheming
open Finset
variable {I X B : Type} [Fintype I] [Fintype B] [DecidableEq B]

def load (π : I → B) (s : I → ℕ) (b : B) := ∑ i with π i = b, s i

omit [Fintype I] in
/-- Kraft charge of all active rows pooled at a leaf. -/
theorem pooled_charge (u : Finset I) (s : I → ℕ) :
    ∑ i ∈ u, price (s i) ≤ price (∑ i ∈ u, s i) := by
  classical
  have merge (a b : ℕ) : price a + price b ≤ price (a+b) := by
    by_cases ha : a = 0
    · simp [price,ha]
    by_cases hb : b = 0
    · simp [price,hb]
    simp only [price,if_neg ha,if_neg hb,if_neg (show a+b ≠ 0 by omega),pow_add]
    have h₁ : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a by omega)
    have h₂ : 2 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ b by omega)
    nlinarith
  induction u using Finset.induction_on with
  | empty => simp [price]
  | @insert i u hi ih => rw [sum_insert hi,sum_insert hi]; exact (Nat.add_le_add_left ih _).trans (merge ..)

/-- A partition charges once per block after adding distinct local trials.
Fixed slates pay for the union, irrespective of the partition. -/
theorem load_fixed (π : I → B) (s : I → ℕ) (q : ℕ) :
    Fits q (load π s) .fixed ↔ Fits q s .fixed := by
  simp only [Fits,load,sum_fiberwise_of_maps_to (g := π) (s := univ) (t := univ)
    (fun _ _ => mem_univ _) s]

abbrev Address (I X : Type) := Σ _ : I, X

def encode (i : I) (s : Finset X) : Finset (Address I X) :=
  s.map ⟨fun x => ⟨i,x⟩,fun _ _ h => by simpa using h⟩

variable [Fintype X] [DecidableEq I] [DecidableEq X]

/-- Only predicates of π are available. The hypotheses remain indexed by i. -/
def Via (π : I → B) (q : ℕ) (m : Mode) (t : Test I X) :=
  ∃ a : Test B (Address I X), Can q a m ∧ Sound a ∧ ∀ i s, a (π i) (encode i s) = t i s

/-- Abstract interface for the deployment theorem, including the old grammar. -/
def Exact (op : Test I X → Prop) (budget : (I → ℕ) → Prop) :=
  ∀ must : I → Finset X → Prop,
    (∃ t, op t ∧ Sound t ∧ ∀ i s, must i s → t i s = true) ↔
    ∃ z : I → Finset X, budget (fun i => (z i).card) ∧ ∀ i s, must i s → ∃ x ∈ z i, x ∈ s

omit [Fintype X] in
theorem original_exact (q : ℕ) (m : Mode) :
    Exact (I := I) (X := X) (fun t => Can q t m) (fun s => Fits q s m) :=
  fun must => detection_iff must q m

/-- Arbitrary local hypergraphs, not necessarily closed under exchanges. -/
theorem partition_exact (π : I → B) (q : ℕ) (m : Mode) :
    Exact (X := X) (Via π q m) (fun s => Fits q (load π s) m) := by
  intro must
  constructor
  · rintro ⟨t,⟨a,ha,hs,e⟩,_,h⟩
    obtain ⟨w,hw,hr⟩ := extract ha hs
    let z := fun i => univ.filter fun x : X => (⟨i,x⟩ : Address I X) ∈ w (π i)
    refine ⟨z,fits_mono ?_ hw,?_⟩
    · intro b; unfold load; rw [← card_sigma]
      apply card_le_card; rintro ⟨i,x⟩ hx
      simp only [mem_sigma,mem_filter,z,mem_univ,true_and] at hx
      exact hx.1 ▸ hx.2
    · intro i s hm; by_contra! hn
      have hp : Clear (w (π i)) (encode i s) := by
        intro p hp hx
        obtain ⟨x,hsx,rfl⟩ := mem_map.mp hx
        exact hn x (mem_filter.mpr ⟨mem_univ _,hp⟩) hsx
      exact Bool.false_ne_true ((hr _ _ hp).symm.trans ((e i s).trans (h i s hm)))
  · rintro ⟨z,hz,hh⟩
    let w := fun b => (univ.filter fun i => π i = b).sigma z
    refine ⟨fun i s => screen w (π i) (encode i s),⟨screen w,implement w ?_,screen_sound _,fun _ _ => rfl⟩,?_,?_⟩
    · simp only [w,card_sigma]; exact hz
    · intro i; simp [encode,screen]
    · intro i s hm
      obtain ⟨x,hx,hs⟩ := hh i s hm
      exact decide_eq_true ⟨⟨i,x⟩,mem_sigma.mpr ⟨by simp,hx⟩,mem_map.mpr ⟨x,hs,rfl⟩⟩

end Scheming
