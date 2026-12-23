import Approx.APTensor
import Approx.SignDual

/-! # The average-precision spread as a matrix ordering problem

Count singleton moments twice on the diagonal. Each ordered entry then
pays the reciprocal of the later position, up to a common final offset.
-/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.Arrange
open Chain Ball

variable {X : Type*} [Fintype X] [DecidableEq X] {D : ℝ}

abbrev Place (X : Type*) [Fintype X] := X ≃ Fin (Fintype.card X)

def list (b : Place X) : Order X := by
  refine ⟨List.ofFn b.symm,valid.mpr ((List.perm_ext_iff_of_nodup
    (List.nodup_ofFn.mpr b.symm.injective) (nodup_toList _)).mpr fun i => ?_)⟩
  simp only [List.mem_ofFn,mem_toList,mem_univ,iff_true]; exact b.symm.surjective _

theorem front (b : Place X) (i : X) (k : ℕ) :
    i ∈ AP.front (list b) k ↔ (b i).val < k := by
  simp only [AP.front,list,List.mem_toFinset,List.mem_take_iff_getElem,List.length_ofFn,
    List.getElem_ofFn,Equiv.symm_apply_eq]
  constructor
  · rintro ⟨j,hj,he⟩; exact (congrArg Fin.val he).symm.trans_lt (lt_min_iff.mp hj).1
  intro hi; exact ⟨_,lt_min hi (b i).isLt,rfl⟩

def val (v : Vector (Finset X)) : Mat X := fun i j =>
  (if i = j then 2 else 1) * contain per_hit v {i,j}

theorem same (v : Vector (Finset X)) : twin (val v) := by
  intro i j; simp only [val,eq_comm (a := i),pair_comm i j]

def w (j : ℕ) : ℝ := 1/(j+1:ℝ)

def term (U : Mat X) (b : Place X) (i j : X) := U i j * w (max (b i).val (b j).val)

def score (U : Mat X) (b : Place X) := ∑ i, ∑ j, term U b i j

def spread (U : Mat X) (D : ℝ) := ∀ a b, |score U a - score U b| ≤ D

theorem count (s y : Finset X) :
    (∑ i, ∑ j, if i ∈ s ∧ j ∈ s then val (Pi.single y 1) i j else 0) =
      2 * (((#(s ∩ y):ℝ) + (#(s ∩ y)).choose 2) * per_hit #y) := by
  let t := s ∩ y
  have he (i j : X) : (if i ∈ s ∧ j ∈ s then val (Pi.single y 1) i j else 0) =
      ((if i ∈ t then (1:ℝ) else 0) * (if j ∈ t then 1 else 0) +
        (if i = j then (if i ∈ t then 1 else 0) else 0)) * per_hit #y := by
    by_cases h : i = j
    · subst j; simp [val,contain_atom,t]; split_ifs <;> simp_all ; norm_num
    simp [val,contain_atom,t,h,insert_subset_iff]; split_ifs <;> simp_all
  simp only [he,← sum_mul,sum_add_distrib,← mul_sum,Fintype.sum_ite_eq,sum_boole,
    filter_mem_eq_inter,univ_inter]
  unfold t
  linear_combination (-per_hit #y) * AP.triangle #(s ∩ y)

theorem tail (j n : ℕ) (h : j ≤ n) :
    (∑ k ∈ range n, if j ≤ k then drop reciprocal (k+1) else 0) = w j - w n := by
  induction n,h using Nat.le_induction with
  | base => rw [sum_eq_zero (fun i hi => if_neg (mem_range.mp hi).not_ge),sub_self]
  | succ n hn ih =>
    rw [sum_range_succ,if_pos hn,ih,drop,show reciprocal (n+1) = w n by simp [w,reciprocal],
      show reciprocal (n+1+1) = w (n+1) by simp [w,reciprocal]]; ring

theorem twice (v : Vector (Finset X)) (b : Place X) :
    2*mapScore X (list b) v = score (val v) b - (∑ i, ∑ j, val v i j) * w (Fintype.card X) := by
  have ht (s : Finset X) : (∑ i, ∑ j, if i ∈ s ∧ j ∈ s then val v i j else 0) =
      2 * ∑ y, v y * (((#(s ∩ y):ℝ) + (#(s ∩ y)).choose 2) * per_hit #y) := by
    have h (i j : X) : val v i j = ∑ y, v y * val (Pi.single y 1) i j := by
      let F := (LinearMap.proj {i,j}).comp (contain (X := X) per_hit)
      change _ * F v = ∑ y, v y * (_ * F (Pi.single y 1))
      simp_rw [mul_left_comm (v _),← mul_sum,sum_basis]
    simp_rw [h]
    rw [mul_sum]
    simp_rw [mul_left_comm 2 (v _),← count,Finset.mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro i _; conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun j _ => by split <;> simp
  rw [← sum_basis v (mapScore X (list b))]
  simp_rw [AP.formula,AP.hits,Finset.mul_sum]
  rw [sum_comm]
  have hu (k : ℕ) : (∑ y, 2 * (v y * (drop reciprocal (k+1) *
      (((#(AP.front (list b) (k+1) ∩ y):ℝ) + (#(AP.front (list b) (k+1) ∩ y)).choose 2) * per_hit #y)))) =
      ∑ i, ∑ j, (if max (b i).val (b j).val ≤ k then drop reciprocal (k+1) else 0) * val v i j := by
    have hf := congrArg (drop reciprocal (k+1) * ·) (ht (AP.front (list b) (k+1)))
    simp only [mul_sum,front,Nat.lt_succ_iff,← max_le_iff] at hf
    refine Eq.trans (sum_congr rfl fun _ _ => by ring) (hf.symm.trans ?_)
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> simp
  simp_rw [hu]
  rw [sum_comm]
  simp only [score,term,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl; intro i _; rw [sum_comm]
  apply sum_congr rfl; intro j _
  rw [← sum_mul,tail _ _ (max_le (b i).isLt.le (b j).isLt.le)]; ring

theorem map_spread (v : Vector (Finset X)) (h : ∀ a b : Order X, |mapScore X a v - mapScore X b v| ≤ D) :
    spread (val v) (2*D) := by
  intro a b
  rw [show score (val v) a - score (val v) b = 2*(mapScore X (list a) v - mapScore X (list b) v)
    by linarith only [twice v a,twice v b],abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (h _ _) (by norm_num)

end ConvexReports.Approx.Arrange
