import ConvexReports.Precision

/-!
# First-hit rewards need exponentially many coordinates

A retrieval system receives d(k) for the first relevant item, or zero if
none is relevant. For any strictly decreasing discount, both convex
dimensions are exactly 2ⁿ − (n+1). In particular this applies to mean
reciprocal rank, and to every experiment in `Rewards.Rich`.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Chain

variable {X I : Type*} [DecidableEq X] [Fintype X] {P : I → Vector (Finset X)}
    {d : ℕ → ℝ}

def first (d : ℕ → ℝ) (y s : Finset X) (i : X) : ℝ :=
  if i ∈ y ∧ Disjoint s y then d (#s+1) else 0

/-- Credit −1 to a prefix if it has missed every relevant item. -/
def missed (y s : Finset X) : ℝ := if Disjoint s y then -1 else 0

omit [Fintype X] in
theorem hit_increment (y s : Finset X) (i : X) : first d y s i =
    d (#s+1) * (missed y (insert i s) - missed y s) := by
  by_cases hi : i ∈ y <;> by_cases hs : Disjoint s y <;>
    simp [first,missed,hi,hs,disjoint_insert_left]

def no_hit (d : ℕ → ℝ) (s : Finset X) : Vector (Finset X) →ₗ[ℝ] ℝ :=
  drop d #s • -(∑ t ∈ sᶜ.powerset, LinearMap.proj t)

theorem no_hit_apply (s : Finset X) (p : Vector (Finset X)) :
    no_hit d s p = drop d #s * -zeta p sᶜ := by
  simp [no_hit,LinearMap.sum_apply,zeta]

theorem no_hit_atom (a : Order X) (y : Finset X) :
    gain (no_hit d) a (Pi.single y 1) = walk (fun s => drop d #s * missed y s) ∅ a.val := by
  rw [gain,eval]
  have h (s : Finset X) : -zeta (Pi.single y 1) sᶜ = missed y s := by
    simp [zeta,Pi.single_apply,mem_powerset,subset_compl_iff_disjoint_left,missed]
    split <;> simp
  simp_rw [no_hit_apply,h]

theorem hit_decision (p : Vector (Finset X)) : best (first d) p =
    Rewards.optimal (gain (no_hit d)) p :=
  best_eq d missed no_hit_atom (fun y s i _ => hit_increment y s i) p

theorem hit_tie (hd : ∀ k, d (k+1) < d k) (p : Vector (Finset X)) :
    Rewards.tied (gain (no_hit d)) p ↔ level p := by
  rw [tie_iff]
  simp_rw [no_hit_apply]
  rw [rescale_level (drop_ne hd)]
  have hn : level (fun s => -zeta p sᶜ) ↔ level (fun s => zeta p sᶜ) := by
    simp [level]
  rw [hn,compl_level,zeta_level]

/-- Exactly n+1 nuisance dimensions, one for each possible set size. -/
def size (s : Finset X) : Fin (Fintype.card X + 1) := ⟨#s,Nat.lt_succ_of_le (card_le_univ s)⟩

omit [DecidableEq X] in
theorem size_onto : Function.Surjective (size (X := X)) := by
  intro j
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset X)) (n := j.val)
    (by rw [card_univ]; exact Nat.lt_succ_iff.mp j.isLt)
  exact ⟨s,Fin.ext hs⟩

theorem first_rank (hd : ∀ k, d (k+1) < d k) (a : Order X) :
    Rewards.rank (gain (no_hit d)) a = 2^Fintype.card X - (Fintype.card X + 1) := by
  have hk (z : Vector (Finset X)) : Rewards.tied (gain (no_hit d)) z ↔ z ∈ (liftSize size).range := by
    rw [hit_tie hd,size_range _ size_onto]
    exact ⟨fun h s t he => h _ _ (congrArg Fin.val he),fun h s t he => h _ _ (Fin.ext he)⟩
  rw [Rewards.kernel_rank a LinearMap.id Function.surjective_id
    (W := gain (no_hit d)) (fun _ _ => rfl) (liftSize size) (size_inj size_onto) hk,
    Fintype.card_finset,Fintype.card_fin]

theorem first_exact (hd : ∀ k, d (k+1) < d k) (hP : Rewards.Rich P (gain (no_hit d))) :
    Exact P (fun i => best (first d) (P i)) (2^Fintype.card X - (Fintype.card X + 1)) := by
  simp_rw [hit_decision]
  rw [← first_rank hd (ref X)]
  exact Rewards.sharp _ (p := fun _ => 1) (fun _ => one_pos)
    ((hit_tie hd _).mpr (fun _ _ _ => rfl)) hP

/-- Mean reciprocal rank on the simplex of binary relevance laws. -/
theorem mrr (X : Type*) [DecidableEq X] [Fintype X] :
    Exact (fun p : Rewards.Simplex (Finset X) => p.val) (fun p => best (first reciprocal) p.val)
      (2^Fintype.card X - (Fintype.card X + 1)) := first_exact reciprocal_dec (Rewards.full _)

end ConvexReports.Chain
