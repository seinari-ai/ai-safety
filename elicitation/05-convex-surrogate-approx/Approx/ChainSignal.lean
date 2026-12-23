import Approx.Trinomial
import Approx.Weak

/-!
# A direction supported on two consecutive layers in transform space

Two successive prefix counts cancel to the membership bit of one item.
In the inverse transform both layers contribute with the same sign.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.Path
open Chain Weak

variable {X : Type*} [DecidableEq X] {m n : ℕ} {A : Finset X}

def wave (m : ℕ) (A t : Finset X) : ℝ :=
  (if #t = m then (#(t ∩ A):ℝ) else 0) - (if #t = m+1 then (#(t ∩ A):ℝ) else 0)

def burst (n m : ℕ) (A t : Finset X) := wave m A t * -price n #t

theorem count (A y : Finset X) (m : ℕ) :
    ∑ t ∈ y.powerset, (if #t = m+1 then (#(t ∩ A):ℝ) else 0) =
      (#(y ∩ A):ℝ) * ((#y-1).choose m:ℝ) := by
  have he (t : Finset X) : (#(t ∩ A):ℝ) = ∑ x ∈ A, if x ∈ t then (1:ℝ) else 0 := by
    rw [sum_boole,filter_mem_eq_inter,inter_comm]
  have hb (t : Finset X) : (if #t = m+1 then (#(t ∩ A):ℝ) else 0) =
      ∑ x ∈ A, if #t = m+1 then if x ∈ t then (1:ℝ) else 0 else 0 := by
    rw [sum_ite_irrel,he,sum_const_zero]
  simp_rw [hb]
  rw [sum_comm]
  have h (x : X) : ∑ t ∈ y.powerset, (if #t = m+1 then if x ∈ t then (1:ℝ) else 0 else 0) =
      (if x ∈ y then 1 else 0) * ((#y-1).choose m:ℝ) := by
    by_cases hx : x ∈ y
    · have hh : ∑ t ∈ (insert x (y.erase x)).powerset,
          (if #t = m+1 then if x ∈ t then (1:ℝ) else 0 else 0) =
          ∑ t ∈ (y.erase x).powerset, if #t = m then (1:ℝ) else 0 := by
        rw [sum_powerset_insert (notMem_erase _ _),← sum_add_distrib]
        refine sum_congr rfl fun t ht => ?_
        have hn : x ∉ t := fun e => notMem_erase _ _ (mem_powerset.mp ht e)
        simp [hn,card_insert_of_notMem hn]
      rw [insert_erase hx] at hh
      rw [hh,sum_boole,← powersetCard_eq_filter,card_powersetCard,card_erase_of_mem hx,if_pos hx,one_mul]
    rw [if_neg hx,zero_mul]
    exact sum_eq_zero fun t ht => by simp [show x ∉ t from fun e => hx (mem_powerset.mp ht e)]
  simp_rw [h,← sum_mul,← he]

def slope (n m j : ℕ) : ℝ := price n m * (j-1).choose (m-1) + price n (m+1) * (j-1).choose m

theorem height (hm : 0 < m) {v : Vector (Finset X)} (h : zeta v = burst n m A)
    (y : Finset X) :
    -(-1:ℝ)^m * ((-1:ℝ)^#y * v y) = slope n m #y * #(y ∩ A) := by
  have he (t : Finset X) : -(-1:ℝ)^m * ((-1:ℝ)^#t * zeta v t) =
      price n m * (if #t = m then (#(t ∩ A):ℝ) else 0) +
      price n (m+1) * (if #t = m+1 then (#(t ∩ A):ℝ) else 0) := by
    have hp : ((-1:ℝ)^m)^2 = 1 := by rw [pow_right_comm]; norm_num
    rw [h,burst,wave]
    by_cases ha : #t = m
    · rw [if_pos ha,if_neg (by omega : #t ≠ m+1),ha]
      linear_combination price n m * (#(t ∩ A):ℝ) * hp
    by_cases hb : #t = m+1
    · rw [if_neg ha,if_pos hb,hb,pow_succ]
      linear_combination price n (m+1) * (#(t ∩ A):ℝ) * hp
    simp [ha,hb]
  have hh := count A y (m-1)
  rw [Nat.sub_add_cancel hm] at hh
  rw [invert,mul_sum]
  simp_rw [he,sum_add_distrib,← mul_sum,hh,count]
  unfold slope; ring

variable [Fintype X] {v : Vector (Finset X)}

theorem undo (h : zeta v = burst (Fintype.card X) m A) (s : Finset X) (hs : 0 < #s) :
    no_hit reciprocal s v = wave m A sᶜ := by
  have h₁ : (0:ℝ) < #s := by exact_mod_cast hs
  have hc : Fintype.card X - #sᶜ = #s := by rw [card_compl,Nat.sub_sub_self (card_le_univ s)]
  rw [no_hit_apply,h,burst,price,hc]
  simp only [drop,reciprocal,if_neg hs.ne',if_neg (Nat.succ_ne_zero _),Nat.cast_add,Nat.cast_one]
  field_simp; ring

theorem pulse_at (h : zeta v = burst (Fintype.card X) m A) (hm : m+1 < Fintype.card X)
    (a : Order X) : -1 ≤ MRR X a v ∧ MRR X a v ≤ 0 := by
  let n := Fintype.card X
  let k := n-(m+2)
  have hl : a.val.length = n := by rw [(valid.mp a.property).length_eq,length_toList,card_univ]
  have hn : m+1 < n := hm
  let t (j : ℕ) := (atRank ∅ a.val (j+1))ᶜ
  have h₁ (j : ℕ) (hj : j < a.val.length) : #(atRank ∅ a.val (j+1)) = j+1 := by
    have hh := (valid.mp a.property).nodup_iff.mpr (nodup_toList _)
    rw [atRank,empty_union,List.toFinset_card_of_nodup (hh.sublist (List.take_sublist ..)),
      List.length_take,Nat.min_eq_left hj]
  have he (j : ℕ) (hj : j ∈ range a.val.length) : no_hit reciprocal (atRank ∅ a.val (j+1)) v =
      (if j = k+1 then (#(t j ∩ A):ℝ) else 0) - (if j = k then (#(t j ∩ A):ℝ) else 0) := by
    have hj := mem_range.mp hj
    rw [undo h _ (by rw [h₁ j hj]; omega),wave]
    simp only [card_compl,h₁ j hj]
    change (if n-(j+1) = m then _ else _) - (if n-(j+1) = m+1 then _ else _) = _
    simp only [t,show (n-(j+1) = m) = (j=k+1) from propext (by unfold k; omega),
      show (n-(j+1) = m+1) = (j=k) from propext (by unfold k; omega)]
  have hk : k+1 < a.val.length := by unfold k; omega
  have hi : t (k+1) ⊆ t k := by
    apply compl_le_compl
    rw [atRank,atRank,empty_union,empty_union,List.take_succ_eq_append_getElem hk,List.toFinset_append]
    exact subset_union_left
  have hs : #(t (k+1)) + 1 = #(t k) := by
    rw [show t (k+1) = _ from rfl,show t k = _ from rfl,card_compl,card_compl,h₁ _ hk,h₁ _ (by omega)]
    unfold n at *; omega
  have hc := card_le_card (inter_subset_inter hi (Subset.refl A))
  have hd := card_le_card (sdiff_subset_sdiff hi (Subset.refl A))
  have hx : (#(t k ∩ A):ℝ) ≤ (#(t (k+1) ∩ A):ℝ) + 1 := by
    have := card_sdiff_add_card_inter (t k) A
    have := card_sdiff_add_card_inter (t (k+1)) A
    exact_mod_cast (by omega : #(t k ∩ A) ≤ #(t (k+1) ∩ A) + 1)
  have hg : MRR X a v = (#(t (k+1) ∩ A):ℝ) - #(t k ∩ A) := by
    rw [MRR,gain,eval,walk_range,sum_congr rfl he,sum_sub_distrib,sum_ite_eq',sum_ite_eq',
      if_pos (mem_range.mpr hk),if_pos (mem_range.mpr (by omega))]
  rw [hg]; exact ⟨by linarith,sub_nonpos.mpr (by exact_mod_cast hc)⟩

end ConvexReports.Approx.Path
