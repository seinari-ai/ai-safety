import Pure.TransportConflict

/-! Majority on simultaneous set estimates. The supplied acceptance sets
may be nonconvex. Convexify after voting, keeping all good fits. -/
namespace TransportGame.Conflict
open Finset
open scoped Classical
noncomputable section
variable {G Ω : Type} [Fintype Ω]

def prob (w : Ω → ℝ) (E : Ω → Prop) := ∑ o, w o * if E o then 1 else 0

def missed (e : ℕ → Prop) (n : ℕ) : Prop := n ≤ 2 * ((range n).filter e).card

def votes (U : ℕ → Set (G → ℝ)) (n : ℕ) :=
  {p | n ≤ 2 * ((range n).filter (fun j => p ∈ U j)).card}

def region (U : ℕ → Set (G → ℝ)) (n : ℕ) : Region G :=
  ⟨closure (convexHull ℝ (votes U n)),(convex_convexHull _ _).closure,isClosed_closure⟩

omit [Fintype Ω] in
theorem votes_in {U : ℕ → Set (G → ℝ)} {e : ℕ → Prop} {n : ℕ} (clean : ¬ missed e n)
    {p : G → ℝ} (yes : ∀ j, ¬ e j → p ∈ U j) : p ∈ (region U n).carrier := by
  apply subset_closure; apply subset_convexHull
  have cover := card_filter_add_card_filter_not (s := range n) e
  have inc : ((range n).filter (fun i => ¬e i)).card ≤ ((range n).filter (fun i => p ∈ U i)).card := by
    apply card_le_card; intro i hi; exact mem_filter.mpr ⟨(mem_filter.mp hi).1,yes i (mem_filter.mp hi).2⟩
  rw [card_range] at cover
  unfold missed at clean; unfold votes; rw [Set.mem_ofPred_eq]; omega

omit [Fintype Ω] in
theorem votes_out {U : ℕ → Set (G → ℝ)} {e : ℕ → Prop} {n : ℕ} (clean : ¬ missed e n)
    {S : Region G} (no : ∀ j, ¬ e j → U j ⊆ S.carrier) : (region U n).carrier ⊆ S.carrier := by
  refine closure_minimal (convexHull_min ?_ S.convex) S.closed
  intro p hp; by_contra h; apply clean
  refine hp.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro j hj; obtain ⟨l,m⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨l,by by_contra hn; exact h (no _ hn m)⟩

/-- One-row assumption. Any subset of the first L raw estimates all fail
with probability at most 16⁻¹ per member. Independence across rows is unused. -/
def weak (w : Ω → ℝ) (e : Ω → ℕ → Prop) (L : ℕ) :=
  ∀ I : Finset ℕ, I ⊆ range L → prob w (fun o => ∀ i ∈ I, e o i) ≤ (1/16:ℝ)^I.card

theorem vote_bound {w : Ω → ℝ} {e : Ω → ℕ → Prop} {L n : ℕ}
    (hw : ∀ o, 0 ≤ w o) (h : weak w e L) (hn : n ≤ L) :
    prob w (fun o => missed (e o) n) ≤ (1/2:ℝ)^n := by
  let E := fun (I : Finset ℕ) o => n ≤ 2*I.card ∧ ∀ i ∈ I, e o i
  let P := (range n).powerset
  have each (I : Finset ℕ) (hI : I ∈ P) : prob w (E I) ≤ (1/4:ℝ)^n := by
    by_cases q : n ≤ 2 * I.card
    · have z := h I ((mem_powerset.mp hI).trans (range_mono hn))
      have r : (1/16:ℝ)^I.card ≤ (1/4:ℝ)^n := by
        rw [show (1/16:ℝ) = (1/4:ℝ)^2 by norm_num,← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) q
      simpa only [E,q,true_and] using z.trans r
    simp [E,q,prob]
  calc
    _ ≤ ∑ I ∈ P, prob w (E I) := by
      unfold prob; rw [sum_comm]; refine sum_le_sum fun o _ => ?_
      have pos (I : Finset ℕ) (_ : I ∈ P) : 0 ≤ w o * @ite ℝ (E I o) (Classical.propDecidable _) 1 0 := by
        split <;> simp [hw o]
      split
      · rename_i a
        let I := (range n).filter (e o)
        have z : E I o := ⟨a,fun i hi => (mem_filter.mp hi).2⟩
        exact le_trans (by rw [if_pos z] : w o * 1 ≤ w o * @ite ℝ (E I o) (Classical.propDecidable _) 1 0)
          (single_le_sum pos (mem_powerset.mpr (filter_subset (e o) (range n))))
      · simp only [mul_zero]; exact sum_nonneg pos
    _ ≤ ∑ _I ∈ P, (1/4:ℝ)^n := sum_le_sum each
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,P,card_powerset,card_range,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
      norm_num

#print axioms vote_bound
end
end TransportGame.Conflict
