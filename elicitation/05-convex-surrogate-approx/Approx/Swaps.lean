import Approx.MRR

/-!
# Localizing an oscillation bound on ranking gains

One adjacent exchange cancels all but a single layer. For different
prefixes on that layer, replace one item outside the destination at a time.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx
open Chain

variable {X : Type*} [DecidableEq X] {f : Finset X → ℝ} {D : ℝ}

theorem exchange {k : ℕ}
    (he : ∀ s : Finset X, #s+1 = k → ∀ i j, i ∉ s → j ∉ s →
      |f (insert i s) - f (insert j s)| ≤ D)
    {u v : Finset X} (hu : #u = k) (hv : #v = k) :
    |f u - f v| ≤ (#(u \ v) : ℝ) * D := by
  generalize hs : #(u \ v) = n
  induction n generalizing u with
  | zero =>
    have he : u ⊆ v := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hs)
    rw [eq_of_subset_of_card_le he (hv.trans_le hu.ge)]; simp
  | succ n ih =>
    have hh : #(u \ v) = #(v \ u) := by rw [card_sdiff_comm (hu.trans hv.symm)]
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(u \ v) by omega)
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(v \ u) by omega)
    obtain ⟨hiu,hiv⟩ := mem_sdiff.mp hi
    obtain ⟨hjv,hju⟩ := mem_sdiff.mp hj
    have hc : #(u.erase i)+1 = k := by rw [card_erase_add_one hiu,hu]
    have hje : j ∉ u.erase i := fun e => hju (mem_erase.mp e).2
    have hj' := he _ hc i j (notMem_erase i u) hje
    rw [insert_erase hiu] at hj'
    have hc' : #(insert j (u.erase i)) = k := by rw [card_insert_of_notMem hje,hc]
    have hd : insert j (u.erase i) \ v = (u \ v).erase i := by
      ext z
      by_cases e : z = j
      · subst z; simp [hjv]
      simp [e]; tauto
    have hn : #(insert j (u.erase i) \ v) = n := by rw [hd,card_erase_of_mem hi,hs]; rfl
    refine (abs_sub_le _ _ _).trans ((add_le_add hj' (ih hc' hn)).trans_eq ?_)
    push_cast; ring

variable [Fintype X]

theorem adjacent (h : ∀ a b : Order X, |walk f ∅ a.val - walk f ∅ b.val| ≤ D)
    (s : Finset X) (i j : X) (hi : i ∉ s) (hj : j ∉ s) :
    |f (insert i s) - f (insert j s)| ≤ D := by
  by_cases hij : i = j
  · subst j; simpa using h (ref X) (ref X)
  have hl : (s.toList ++ [i,j]).Nodup := (nodup_toList _).append (by simp [hij])
    (by simp [List.disjoint_left]; grind)
  obtain ⟨r,hr⟩ := complete hl
  rw [List.append_assoc] at hr
  have hp := ((List.Perm.swap i j r).append_left s.toList).trans hr
  have e := h ⟨_,valid.mpr hr⟩ ⟨_,valid.mpr hp⟩
  simp only [Chain.append,toList_toFinset,empty_union,List.cons_append,List.nil_append,walk,
    insert_comm j i,add_sub_add_left_eq_sub,add_sub_add_right_eq_sub] at e
  exact e

theorem layer (hD : 0 ≤ D) (h : ∀ a b : Order X, |walk f ∅ a.val - walk f ∅ b.val| ≤ D)
    {s t : Finset X} (hc : #s = #t) : |f s - f t| ≤ (#s:ℝ)*D := by
  apply (exchange (f := f) (fun r _ => adjacent h r) rfl hc.symm).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) hD

theorem inverse_drop {a b : ℝ} {s : ℕ} (hs : 0 < s)
    (h : |drop reciprocal s * a - drop reciprocal s * b| ≤ D) :
    |a-b| ≤ ((s:ℝ)*(s+1)) * D := by
  rw [← mul_sub,abs_mul,abs_of_pos (drop_pos _)] at h
  have h₁ : (0:ℝ) < s := by exact_mod_cast hs
  have hi : ((s:ℝ)*(s+1)) * drop reciprocal s = 1 := by
    simp only [drop,reciprocal,if_neg hs.ne',if_neg (Nat.succ_ne_zero s),Nat.cast_add,Nat.cast_one]
    field_simp; ring
  simpa only [← mul_assoc,hi,one_mul] using
    mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (s:ℝ)*(s+1) by positivity)

def factor (k : ℕ) : ℝ := k * ((k:ℝ)*(k+1))

theorem factor_nonneg (k : ℕ) : 0 ≤ factor k := by unfold factor; positivity

theorem factor_le {j k : ℕ} (h : j ≤ k) : factor j ≤ factor k := by
  unfold factor
  have he : (j:ℝ) ≤ k := by exact_mod_cast h
  gcongr

def emptyMass (s : Finset X) := test (missed · s)

theorem emptyMass_apply (s : Finset X) (v : Vector (Finset X)) :
    emptyMass s v = -zeta v sᶜ := by
  unfold emptyMass
  rw [test_apply]
  simp only [missed,mul_ite,mul_neg,mul_one,mul_zero,← sum_filter,sum_neg_distrib,zeta]
  congr 2
  ext t; simp [subset_compl_iff_disjoint_left]

theorem emptyMass_span (hD : 0 ≤ D) {v : Vector (Finset X)}
    (h : ∀ a b : Order X, |MRR X a v - MRR X b v| ≤ D)
    {s t : Finset X} (hc : #s = #t) :
    |emptyMass s v - emptyMass t v| ≤ factor #s * D := by
  by_cases hz : #s = 0
  · have ht := hc.symm.trans hz
    rw [card_eq_zero.mp hz,card_eq_zero.mp ht]; simp [factor]
  have hw (a : Order X) : MRR X a v =
      walk (fun u => drop reciprocal #u * emptyMass u v) ∅ a.val := by
    simp only [MRR,gain,eval,no_hit_apply,emptyMass_apply]
  have he := layer (f := fun u => drop reciprocal #u * emptyMass u v) hD
    (fun a b => by rw [← hw,← hw]; exact h a b) hc
  rw [← hc] at he
  exact (inverse_drop (Nat.pos_of_ne_zero hz) he).trans_eq (by unfold factor; ring)

end ConvexReports.Approx
