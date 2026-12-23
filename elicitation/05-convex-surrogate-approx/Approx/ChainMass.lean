import Approx.ChainPath

/-!
# From chain bounds to inverse row bounds

One chain beats the sum of level averages on a subcube. Apply this
weighted form of the chain inequality to the exceptional prefixes of any
ranking, then use the largest level size to bound the whole inverse row.
-/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.Path
open Chain

variable {X : Type*} [DecidableEq X] {w : Finset X → ℝ} {s t : Finset X}

def mass (w : Finset X → ℝ) (s : Finset X) := ∑ t ∈ s.powerset, w t / ((#s).choose #t : ℝ)

theorem average (w : Finset X → ℝ) (s : Finset X) :
    ∑ i ∈ s, mass w (s.erase i) = (#s:ℝ) * (mass w s - w s) := by
  let a (t : Finset X) := w t / (((#s-1).choose #t):ℝ)
  have he (i : X) (hi : i ∈ s) : mass w (s.erase i) = ∑ t ∈ s.powerset, if i ∉ t then a t else 0 := by
    rw [← sum_filter,mass,card_erase_of_mem hi]
    have hh : (s.erase i).powerset = s.powerset.filter fun t => i ∉ t := by
      ext; simp [subset_erase]
    rw [hh]
  have hs : s ∈ s.powerset := mem_powerset.mpr Subset.rfl
  rw [sum_congr rfl he,sum_comm,← sum_erase_add _ _ hs,mass,← sum_erase_add _ _ hs]
  have hz : ∑ i ∈ s, (if i ∉ s then a s else 0) = 0 := sum_eq_zero fun i hi => by simp [hi]
  rw [hz,add_zero,Nat.choose_self,Nat.cast_one,div_one,add_sub_cancel_right,mul_sum]
  apply sum_congr rfl
  intro t ht
  obtain ⟨hne,ht⟩ := mem_erase.mp ht
  have hu := mem_powerset.mp ht
  have hn := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hu,hne⟩)
  have hg : (0:ℝ) < ((#s-1).choose #t:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hh : (0:ℝ) < ((#s).choose #t:ℝ) := by exact_mod_cast Nat.choose_pos hn.le
  have hi := Nat.choose_mul_succ_eq (#s-1) #t
  rw [Nat.sub_add_cancel (by omega)] at hi
  have hi' : (((#s-1).choose #t):ℝ) * #s = ((#s).choose #t:ℝ) * ((#s-#t:ℕ):ℝ) := by exact_mod_cast hi
  rw [← sum_filter,filter_notMem_eq_sdiff,sum_const,nsmul_eq_mul,card_sdiff_of_subset hu]
  unfold a
  field_simp
  linear_combination -w t * hi'

variable [Fintype X]

theorem chain (w : Finset X → ℝ) (s : Finset X) : ∃ l : List X, l.Perm s.toList ∧
    mass w s ≤ w s + walk (fun t => w tᶜ) sᶜ l := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨[],by simp,by simp [mass,walk]⟩
    have hb : ∑ _i ∈ s, (mass w s - w s) ≤ ∑ i ∈ s, mass w (s.erase i) := by
      rw [sum_const,nsmul_eq_mul,average]
    obtain ⟨i,hi,he⟩ := exists_le_of_sum_le hs hb
    obtain ⟨l,hl,hv⟩ := ih _ (erase_ssubset hi)
    have hp := extend hl (notMem_erase i _)
    rw [insert_erase hi] at hp
    refine ⟨i::l,List.perm_append_comm.trans hp,?_⟩
    rw [walk,← compl_erase,compl_compl]
    linarith

omit [Fintype X] in
theorem append_perm (hl : ∀ i ∈ s, i ∉ t) {l : List X} (hp : l.Perm t.toList) :
    (s.toList ++ l).Perm (s ∪ t).toList := by
  refine List.perm_of_nodup_nodup_toFinset_eq
    ((nodup_toList _).append (hp.nodup_iff.mpr (nodup_toList _)) ?_) (nodup_toList _)
    (by simp [eq_set hp])
  simpa [List.disjoint_left,hp.mem_iff] using hl

omit [Fintype X] in
theorem end_cost (hw : ∀ t, 0 ≤ w t) (hz : w ∅ = 0) (s : Finset X) :
    w s ≤ walk w ∅ s.toList := by
  have h (l : List X) (t : Finset X) : w (t ∪ l.toFinset) ≤ w t + walk w t l := by
    induction l generalizing t with
    | nil => simp [walk]
    | cons i l ih =>
      rw [List.toFinset_cons,union_insert,← insert_union,walk]
      exact (ih _).trans (le_add_of_nonneg_left (hw _))
  simpa [hz] using h s.toList ∅

/-- Largest size layer. -/
def peak (n : ℕ) := (n.choose (n/2):ℝ)

theorem positive (n : ℕ) : 0 < peak n := by
  unfold peak; exact_mod_cast Nat.choose_pos (by omega)

theorem cube (hw : ∀ s, 0 ≤ w s) (hz : w ∅ = 0) {D : ℝ}
    (h : ∀ a : Order X, walk w ∅ a.val ≤ D) (s : Finset X) :
    ∑ t ∈ s.powerset, w tᶜ ≤ peak #s * D := by
  obtain ⟨l,hl,he⟩ := chain (fun t => w tᶜ) s
  have ha := append_perm (s := sᶜ) (fun i hi => mem_compl.mp hi) hl
  rw [show sᶜ ∪ s = univ by ext; simp; tauto] at ha
  have hb := h ⟨_,valid.mpr ha⟩
  simp only [Chain.append,empty_union,toList_toFinset,compl_compl] at hb he
  have hh : mass (fun t => w tᶜ) s ≤ D := by linarith [end_cost hw hz sᶜ]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (positive #s).le)
  rw [mass,mul_sum]
  apply sum_le_sum
  intro t ht
  have hn : (0:ℝ) < ((#s).choose #t:ℝ) := by
    exact_mod_cast Nat.choose_pos (card_le_card (mem_powerset.mp ht))
  rw [← mul_div_assoc,le_div_iff₀ hn,mul_comm]
  exact mul_le_mul_of_nonneg_right (by unfold peak; exact_mod_cast Nat.choose_le_middle _ _) (hw _)

end ConvexReports.Approx.Path
