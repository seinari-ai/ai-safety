import Approx.ChainSignal

/-! # Separation between the two ends of each size layer -/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.Path
open Chain Weak

variable {X : Type*} [DecidableEq X] {m j n : ℕ} {A U : Finset X}

theorem cost (hm : 0 < m) (hn : 3*m ≤ n) (hj : m ≤ j) :
    2*(m:ℝ)^2 * (j.choose m:ℝ) ≤ slope n m j := by
  have hp (i : ℕ) (hi : i ≤ m+1) : 2*(m:ℝ)^2 ≤ price n i := by
    have h₁ : (m:ℝ) ≤ ((n-i:ℕ):ℝ) := by exact_mod_cast (show m ≤ n-i by omega)
    have h₂ : 2*(m:ℝ) ≤ ((n-i:ℕ):ℝ)+1 := by exact_mod_cast (show 2*m ≤ n-i+1 by omega)
    rw [show 2*(m:ℝ)^2 = m*(2*(m:ℝ)) by ring]
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have he := Nat.choose_succ_succ (j-1) (m-1)
  rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one,Nat.sub_add_cancel hm,Nat.sub_add_cancel (by omega : 1 ≤ j)] at he
  rw [he,Nat.cast_add,mul_add,slope]
  exact add_le_add (mul_le_mul_of_nonneg_right (hp _ (by omega)) (by positivity))
    (mul_le_mul_of_nonneg_right (hp _ le_rfl) (by positivity))

theorem ends (hs : A ⊆ U) (ha : #A = m) (hu : #U = 3*m) (hj : m ≤ j) (hj' : j ≤ 3*m) :
    ∃ s t : Finset X, #s = j ∧ #t = j ∧ (3*m-j) + 2*#(t ∩ A) ≤ 2*#(s ∩ A) := by
  obtain ⟨s,has,_,he⟩ := exists_subsuperset_card_eq hs (ha.trans_le hj) (le_of_le_of_eq hj' hu.symm)
  have hb : #(U \ A) = 2*m := by rw [card_sdiff_of_subset hs,hu,ha]; omega
  have hg : #(s ∩ A) = m := by rw [inter_eq_right.mpr has,ha]
  by_cases h : j ≤ 2*m
  · obtain ⟨t,ht,hj⟩ := exists_subset_card_eq (h.trans_eq hb.symm)
    have ht' : t ∩ A = ∅ := by
      ext x; simp; exact fun hx => (mem_sdiff.mp (ht hx)).2
    refine ⟨s,t,he,hj,?_⟩
    rw [ht',card_empty,hg]; omega
  obtain ⟨t,ht,_,ht'⟩ := exists_subsuperset_card_eq (sdiff_subset (s := U) (t := A))
    (by omega : #(U \ A) ≤ j) (by omega)
  have hc := card_le_card (show U \ A ⊆ t \ A from
    fun _ hx => mem_sdiff.mpr ⟨ht hx,(mem_sdiff.mp hx).2⟩)
  have hd := card_sdiff_add_card_inter t A
  exact ⟨s,t,he,ht',by omega⟩

theorem separated (hm : 0 < m) (hn : 3*m ≤ n) (hs : A ⊆ U) (ha : #A = m) (hu : #U = 3*m)
    {v : Vector (Finset X)} (h : zeta v = burst n m A) (hj : j ≤ 3*m) :
    ∃ s t : Finset X, #s = j ∧ #t = j ∧
      (m:ℝ)^2 * ((j.choose m:ℝ) * ((3*m-j:ℕ):ℝ)) ≤ v s - v t := by
  by_cases hl : m ≤ j
  · obtain ⟨s,t,h₁,h₂,he⟩ := ends hs ha hu hl hj
    have he' : ((3*m-j:ℕ):ℝ) + 2*(#(t ∩ A):ℝ) ≤ 2*(#(s ∩ A):ℝ) := by exact_mod_cast he
    have hD : 0 ≤ (#(s ∩ A):ℝ) - #(t ∩ A) := by linarith [Nat.cast_nonneg (α := ℝ) (3*m-j)]
    have hg := congrArg abs (congrArg₂ (· - ·) (height hm h s) (height hm h t))
    rw [h₁,h₂,← mul_sub,← mul_sub,abs_mul,abs_mul,abs_neg,abs_pow,abs_pow,abs_neg,abs_one,
      one_pow,one_pow,one_mul,one_mul,← mul_sub] at hg
    have hy : (m:ℝ)^2 * ((j.choose m:ℝ) * ((3*m-j:ℕ):ℝ)) ≤ |v s - v t| := by
      rw [hg]
      apply le_trans _ (le_abs_self _)
      linear_combination mul_le_mul_of_nonneg_right (cost hm hn hl) hD + ((m:ℝ)^2 * (j.choose m:ℝ))*he'
    rcases le_total 0 (v s - v t) with hz|hz
    · exact ⟨s,t,h₁,h₂,by rwa [abs_of_nonneg hz] at hy⟩
    exact ⟨t,s,h₂,h₁,by rwa [abs_of_nonpos hz,neg_sub] at hy⟩
  obtain ⟨s,_,he⟩ := exists_subset_card_eq (hj.trans_eq hu.symm)
  exact ⟨s,s,he,he,by simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hl)]⟩

end ConvexReports.Approx.Path
