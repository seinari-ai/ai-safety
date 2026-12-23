import Scheming.Threshold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-! Sharp instances. In the mixed example the three rows cannot all use
the same audit depth. At the sample boundary the posterior has a positive,
attained lower endpoint even after every deceptive MAP tie is eliminated. -/
namespace Scheming
open Finset

variable {I X : Type} [Fintype I] [Fintype X]

def pool (I : Type) (a d r : ℕ) : Model I := ⟨a,fun _ => d,fun _ => r⟩

def batch (I X : Type) (b : ℕ) : Design I X := fun _ _ => b

def silent (I X : Type) : Test I X := fun _ _ => false

theorem batch_size (b : ℕ) :
    size (batch I X b) = Fintype.card I * (Fintype.card X * b) := by simp [size,batch]

omit [Fintype I] in
/-- At b informative repeats and any number of routine observations. Both
strict selection (cut=a) and selection including ties (cut=a+1) are exact. -/
theorem batch_mode [Nonempty I] (a d r b cut : ℕ) (hr : r ≤ Fintype.card X) :
    Winner (pool I a d r) (batch I X b) (silent I X) cut ↔ d+r*b < cut := by
  rw [winner_iff]; unfold Margin; push Not
  constructor
  · rintro ⟨i,s,hs,_,h⟩; change s.card = r at hs
    simpa [batch,pool,hs] using h
  · intro h; obtain ⟨i⟩ := (inferInstance : Nonempty I)
    obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset X)) (n := r) (by simpa using hr)
    exact ⟨i,s,hs,rfl,by simpa [batch,pool,hs] using h⟩

/-- Multiplicity is a genuine class effect: the number of distinct policies
per type, rather than the number of names for a single policy. -/
theorem batch_posterior [Nonempty I] (a d r b : ℕ) :
    let D := ((Fintype.card X).choose r : ℚ)*w (d+r*b)
    posterior (pool I a d r) (batch I X b) (silent I X) = D / (w a + D) := by
  let D := ((Fintype.card X).choose r : ℚ)*w (d+r*b)
  have he : bad (pool I a d r) (batch I X b) (silent I X) = (Fintype.card I : ℚ)*D := by
    have hz : spectrum (univ : Finset X) (fun _ => b) r w =
        ((Fintype.card X).choose r : ℚ)*w (r*b) := by
      simpa using spectrum_const (u := (univ : Finset X)) (f := fun _ => b) (b := b)
        (fun _ _ => rfl) r w
    unfold spectrum at hz
    simp only [bad,pool,batch,silent,filter_true,hz]
    rw [sum_const,card_univ,nsmul_eq_mul]
    unfold D; rw [w_add d]; ring
  rw [posterior,he,good,← mul_add,mul_div_mul_left _ _ (by exact_mod_cast Fintype.card_ne_zero)]
  rfl

theorem multiplicity :
    let c := pool (Fin 3) 5 2 2
    let t := silent (Fin 3) (Fin 8)
    Winner c (batch _ _ 1) t c.a ∧ ¬ Winner c (batch _ _ 2) t (c.a + 1) ∧
    posterior c (batch _ _ 2) t = 14/15 ∧ posterior c (batch _ _ 4) t = 7/15 := by
  dsimp only
  rw [batch_mode _ _ _ _ _ (by simp),batch_mode _ _ _ _ _ (by simp),batch_posterior,batch_posterior]
  norm_num [pool,w,Nat.choose]

namespace Mixed

def c := pool (Fin 3) 4 2 2

def Trains (n : ℕ) (m : Mode) :=
  ∃ (f : Design (Fin 3) (Fin 6)) (t : Test (Fin 3) (Fin 6)), size f ≤ n ∧
    Can 4 t m ∧ Sound t ∧ ¬ Winner c f t 5

end Mixed
end Scheming
