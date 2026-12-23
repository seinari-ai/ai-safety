import Approx.ChainFull
import Approx.Position

/-! # Promoting certain hits preserves every prefix count -/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.AP
open Chain

variable {X : Type*} [DecidableEq X] [Fintype X] {s y : Finset X} {j : ℕ}

def front (a : Order X) (j : ℕ) := (a.val.take j).toFinset

theorem size (a : Order X) (h : j ≤ Fintype.card X) : #(front a j) = j := by
  rw [front,List.toFinset_card_of_nodup ((Position.valid_at a).sublist (List.take_sublist ..)),
    List.length_take,Position.length,min_eq_left h]

def rest (a : Order X) (s : Finset X) := a.val.filter (fun i => decide (i ∉ s))

def promote (a : Order X) (s : Finset X) : Order X := by
  refine ⟨s.toList ++ rest a s,valid.mpr ?_⟩
  refine List.perm_of_nodup_nodup_toFinset_eq ((nodup_toList _).append
    ((Position.valid_at a).sublist List.filter_sublist) ?_) (nodup_toList _) ?_
  · intro i hi hj; exact (of_decide_eq_true (List.mem_filter.mp hj).2) (mem_toList.mp hi)
  ext i; simp [rest,(valid.mp a.property).mem_iff]; tauto

theorem first (a : Order X) (h : j ≤ #s) : front (promote a s) j ⊆ s := by
  change (List.take j (s.toList ++ rest a s)).toFinset ⊆ s
  rw [List.take_append_of_le_length (by simpa using h)]
  exact fun i hi => mem_toList.mp (List.take_subset _ _ (List.mem_toFinset.mp hi))

theorem tails (a : Order X) (h : #s ≤ j) : front (promote a s) j ⊆ front a j ∪ s := by
  change (List.take j (s.toList ++ rest a s)).toFinset ⊆ _
  let l := (a.val.take j).filter fun i => decide (i ∉ s)
  have ht : rest a s = l ++ (a.val.drop j).filter (fun i => decide (i ∉ s)) := by
    unfold rest l; rw [← List.filter_append,List.take_append_drop]
  rw [List.take_append,List.take_of_length_le (by simpa),length_toList,List.toFinset_append,
    toList_toFinset,ht]
  by_cases hj : j ≤ Fintype.card X
  · have hl : l.length = #(front a j \ s) := by
      rw [← List.toFinset_card_of_nodup (((Position.valid_at a).sublist
        (List.take_sublist j _)).sublist List.filter_sublist)]
      congr 1; ext i; simp [front]
    have hb : j - #s ≤ l.length := by
      rw [hl]
      have hp := card_sdiff_add_card_inter (front a j) s
      rw [size _ hj] at hp
      have hu : #(front a j ∩ s) ≤ #s := card_le_card inter_subset_right
      omega
    rw [List.take_append_of_le_length hb]
    refine union_subset subset_union_right (Subset.trans ?_ subset_union_left)
    intro i hi
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.take_subset _ _
      (List.mem_toFinset.mp hi))).1
  have he : front a j = univ := by
    rw [front,List.take_of_length_le (by rw [Position.length]; omega)]
    ext; simp [(valid.mp a.property).mem_iff]
  rw [he]; exact Subset.trans (subset_univ _) subset_union_left

def hits (a : Order X) (j : ℕ) (y : Finset X) := #(front a j ∩ y)

theorem early (a : Order X) (hs : s ⊆ y) (h : j ≤ #s) : hits (promote a s) j y = j := by
  rw [hits,inter_eq_left.mpr ((first _ h).trans hs),size _ (h.trans (card_le_univ _))]

theorem grows (a : Order X) (hs : s ⊆ y) (hj : j ≤ Fintype.card X) :
    hits a j y ≤ hits (promote a s) j y := by
  rcases le_total j #s with h|h
  · rw [early a hs h]; exact (card_le_card inter_subset_left).trans_eq (size a hj)
  have he : front (promote a s) j \ y ⊆ front a j \ y := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(mem_union.mp (tails _ h hi)).resolve_right (mt (@hs i) hn),hn⟩
  have h₁ := card_sdiff_add_card_inter (front a j) y
  have h₂ := card_sdiff_add_card_inter (front (promote a s) j) y
  rw [size _ hj] at h₁ h₂
  unfold hits; have := card_le_card he; omega

omit [DecidableEq X] [Fintype X] in
theorem triangle (m : ℕ) : 2*((m:ℝ) + m.choose 2) = (m:ℝ)*((m:ℝ)+1) := by
  have h := Nat.choose_succ_right_eq m 1
  rw [Nat.choose_one_right] at h
  cases m with
  | zero => norm_num
  | succ m =>
    rw [Nat.add_sub_cancel] at h
    have hh : ((m+1).choose 2:ℝ)*2 = (m+1:ℝ)*m := by exact_mod_cast h
    push_cast; linarith

theorem formula (a : Order X) (y : Finset X) : mapScore X a (Pi.single y 1) =
    ∑ i ∈ range (Fintype.card X), drop reciprocal (i+1) *
      (((hits a (i+1) y:ℝ) + (hits a (i+1) y).choose 2) * per_hit #y) := by
  rw [mapScore,binary_atom,Path.walk_range,Position.length]
  apply sum_congr rfl
  intro i hi
  have he := size a (Nat.succ_le_of_lt (mem_range.mp hi))
  unfold front at he
  simp [Path.atRank,he,polynomial,sum_pair (by decide : 1 ≠ (2:ℕ)),hits,front]

end ConvexReports.Approx.AP
