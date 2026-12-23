import Approx.Moments

/-! # A tied MAP section with more budget on singleton coordinates -/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.APFace
open Chain Rewards

variable {X : Type*} [DecidableEq X] [Fintype X]

abbrev Rows (X : Type*) := Active X {1,2}

def embed (X : Type*) : Rows X ↪ Finset X := ⟨Subtype.val,Subtype.val_injective⟩

def one (i : X) : Rows X := ⟨{i},by simp⟩

def budget (t : Rows X) : ℝ := if #t.val = 1 then Fintype.card X else 1

omit [DecidableEq X] [Fintype X] in
theorem size (t : Rows X) : #t.val = 1 ∨ #t.val = 2 := by simpa using t.property

omit [DecidableEq X] in
theorem pos [Nonempty X] (t : Rows X) : 0 < budget t := by
  have h := Fintype.card_pos (α := X)
  unfold budget; split <;> positivity

theorem cost : ∑ t : Rows X, budget t =
    (Fintype.card X:ℝ)^2 + (Fintype.card X).choose 2 := by
  let f (s : Finset X) : ℝ := if #s = 1 then Fintype.card X else 1
  change ∑ t : Rows X, f t.val = _
  rw [← sum_subtype (univ.filter fun s : Finset X => #s ∈ ({1,2} : Finset ℕ)) (by simp)]
  rw [show (univ.filter fun s : Finset X => #s ∈ ({1,2} : Finset ℕ)) =
      (univ.filter (fun s => #s = 1)) ∪ (univ.filter (fun s => #s = 2)) by ext; simp,
    sum_union (disjoint_filter.mpr (by intro i _ h h'; omega))]
  have H (k : ℕ) : #(univ.filter fun s : Finset X => #s = k) = (Fintype.card X).choose k := by
    rw [← Fintype.card_subtype,Fintype.card_finset_len]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_congr rfl (g := fun _ => (Fintype.card X:ℝ)) (fun t ht => by
      simp [f,(mem_filter.mp ht).2]), sum_const,H,Nat.choose_one_right,nsmul_eq_mul]; ring
  rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun t ht => by simp [f,(mem_filter.mp ht).2]),
    sum_const,H,nsmul_eq_mul,mul_one]

theorem center : tied (mapScore X) (inject (embed X) budget) := by
  have he (s : Finset X) : inject (embed X) budget s =
      if #s ∈ ({1,2} : Finset ℕ) then (if #s = 1 then (Fintype.card X:ℝ) else 1) else 0 := by
    rw [inject_val]
    split
    next h =>
      rw [sum_eq_single_of_mem (⟨s,h⟩ : Rows X) (mem_univ _)]
      · simp [show ∀ t, embed X t = t.val from fun _ => rfl,budget]
      intro t _ ht
      have hn : s ≠ embed X t := fun e => ht (Subtype.ext e.symm)
      simp [hn]
    next h =>
      refine sum_eq_zero fun t _ => ?_
      have hn : s ≠ embed X t := fun e => h (e.symm ▸ t.property)
      simp [hn]
  have hp : level (contain per_hit (inject (embed X) budget)) := by
    simp_rw [show contain per_hit (inject (embed X) budget) = fun s =>
      zeta (weight per_hit (inject (embed X) budget)) sᶜ from funext fun s => contain_apply s _]
    rw [compl_level,zeta_level]
    intro s t h
    simp [weight,he,card_compl,h]
  exact (score_tie (drop_ne reciprocal_dec) _).mpr fun b c h => hp b.val c.val (congrArg Subtype.val h)

abbrev obs (v : Vector (Rows X)) := contain per_hit (inject (embed X) v)

variable {s : Rows X} {D : ℝ}

theorem pair (v : Vector (Rows X)) (hs : #s.val = 2) : obs v s.val = v s / 2 := by
  rw [obs,on_face,sum_eq_single_of_mem s (mem_univ _)]
  · simp [show ∀ t, embed X t = t.val from fun _ => rfl,hs,per_hit,div_eq_mul_inv]
  intro t _ hn
  have ht := size t
  exact if_neg (fun he => hn (Subtype.ext (eq_of_subset_of_card_le he (by omega)).symm))

theorem incident (i : X) : #(univ.filter (fun s : Rows X => i ∈ s.val ∧ #s.val = 2)) ≤
    Fintype.card X := by
  let f (j : X) : Finset X := {i,j}
  have hh : (univ.filter (fun s : Rows X => i ∈ s.val ∧ #s.val = 2)).image Subtype.val ⊆
      univ.image f := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hi,hk⟩ := (mem_filter.mp hs).2
    obtain ⟨j,hj,he⟩ := exists_eq_insert_iff.mpr (show ({i} : Finset X) ⊆ s.val ∧ #{i} + 1 = #s.val by
      simp [hi,hk])
    exact mem_image.mpr ⟨j,mem_univ _,by rw [← he]; exact pair_comm _ _⟩
  simpa [card_image_of_injective _ Subtype.val_injective] using
    (card_le_card hh).trans (card_image_le.trans (card_le_univ _))

theorem singleton (v : Vector (Rows X)) (i : X) : obs v {i} = v (one i) +
    ∑ t : Rows X with i ∈ t.val ∧ #t.val = 2, obs v t.val := by
  rw [obs,on_face,← add_sum_erase _ _ (mem_univ (one i))]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp [show ∀ t, embed X t = t.val from fun _ => rfl,one,per_hit]
  have hh : (univ.filter (fun s : Rows X => i ∈ s.val ∧ #s.val = 2)) ⊆ univ.erase (one i) := by
    intro s hs
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    simpa [one] using (mem_filter.mp hs).2.2
  rw [← sum_subset hh]
  · refine sum_congr rfl fun t ht => ?_
    obtain ⟨hi,hs⟩ := (mem_filter.mp ht).2
    simp [show ∀ t, embed X t = t.val from fun _ => rfl,pair v hs,hi,hs,per_hit,div_eq_mul_inv]
  intro t ht hh
  apply if_neg
  intro hi
  rcases size t with h|h
  · exact (mem_erase.mp ht).1 (Subtype.ext (eq_of_subset_of_card_le hi (by change #t.val ≤ #{i}; simpa using h.le)).symm)
  exact hh (mem_filter.mpr ⟨mem_univ _,singleton_subset_iff.mp hi,h⟩)

end ConvexReports.Approx.APFace
