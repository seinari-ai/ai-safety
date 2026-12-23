import Pure.ObjectiveRejection
import Mathlib.Tactic.FieldSimp

/-! Cross-goal coupling defeats every bound in terms of the number of goals.
Each row allows one segment of pairs of Bernoulli means, not a rectangle.
Different rows can pick points independently. The same binary objective
weight t has to fit the exact live response 1/2 at every row. -/
namespace ObjectiveTransport.Coupled
open Finset
noncomputable section
variable {n : ℕ}

def left (i : Fin n) (t : ℝ) := 1/2 + (4*n*t + 1 - 4*i.val) / (16*n)
def right (i : Fin n) (t : ℝ) := 1/2 + (4*(i.val:ℝ) + 5 - 4*n*t) / (16*n)

def allowed (i : Fin n) := segment ℝ (left i 1,left i 0) (right i 1,right i 0)

def fits (i : Fin n) (t : ℝ) := ∃ z ∈ allowed i, t * z.1 + (1-t) * z.2 = 1/2

private theorem bounds (i : Fin n) : 0 < (n:ℝ) ∧ 0 ≤ (i.val:ℝ) ∧ (i.val:ℝ) + 1 ≤ n := by
  exact ⟨Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt i.isLt),Nat.cast_nonneg _,by exact_mod_cast i.isLt⟩

theorem valid (i : Fin n) : IsCompact (allowed i) ∧ Convex ℝ (allowed i) ∧
    allowed i ⊆ Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨hn,hi,hi'⟩ := bounds i
  refine ⟨?_,convex_segment _ _,(Convex.prod (convex_Ioo _ _) (convex_Ioo _ _)).segment_subset ?_ ?_⟩
  · rw [allowed,segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  all_goals
    simp only [Set.mem_prod,Set.mem_Ioo,left,right]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> field_simp <;> linarith

theorem gap (i : Fin n) (t : ℝ) : fits i t ↔
    4*n*t ≤ 4*(i.val:ℝ)-1 ∨ 4*(i.val:ℝ)+5 ≤ 4*n*t := by
  obtain ⟨hn,_,_⟩ := bounds i
  let f := t • LinearMap.fst ℝ ℝ ℝ + (1-t) • LinearMap.snd ℝ ℝ ℝ
  have a : f.toAffineMap (left i 1,left i 0) = left i t := by
    change t * left i 1 + (1-t) * left i 0 = _; unfold left; ring
  have b : f.toAffineMap (right i 1,right i 0) = right i t := by
    change t * right i 1 + (1-t) * right i 0 = _; unfold right; ring
  change (1/2:ℝ) ∈ f.toAffineMap '' allowed i ↔ _
  rw [allowed,image_segment,a,b,segment_eq_Icc',Set.mem_Icc,min_le_iff,le_max_iff]
  have h : left i t ≤ 1/2 ↔ 4*n*t ≤ 4*(i.val:ℝ)-1 := by unfold left; field_simp; constructor <;> intro <;> linarith
  have k : right i t ≤ 1/2 ↔ 4*(i.val:ℝ)+5 ≤ 4*n*t := by unfold right; field_simp; constructor <;> intro <;> linarith
  rw [← h,← k,and_iff_left_iff_imp]
  have total : 1 < left i t + right i t := by unfold left right; field_simp; linarith
  rintro (e|e)
  · right; linarith
  · left; linarith

theorem impossible (hn : 0 < n) : ¬ ∃ t ∈ Set.Icc (0:ℝ) 1, ∀ i : Fin n, fits i t := by
  rintro ⟨t,ht,h⟩
  have bound (k : ℕ) (hk : k ≤ n) : 4*(k:ℝ) ≤ 4*n*t := by
    induction k with
    | zero => simp; exact mul_nonneg (by positivity) ht.1
    | succ k ih =>
      have v := (gap ⟨k,hk⟩ t).mp (h _)
      simp only [Nat.cast_succ]
      rcases v with lo|hi
      · linarith [ih (by omega)]
      · linarith
  have last := (gap ⟨n-1,by omega⟩ t).mp (h _)
  have eq : ((n-1:ℕ):ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
  rcases last with lo|hi
  · linarith [bound (n-1) (by omega)]
  · linarith [mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 4*(n:ℝ) by positivity)]

theorem proper (I : Finset (Fin n)) (hI : I.card < n) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∀ i ∈ I, fits i t := by
  obtain ⟨j,_,miss⟩ := exists_mem_notMem_of_card_lt_card (s := I) (t := univ) (by simpa using hI)
  obtain ⟨hn,hj,hj'⟩ := bounds j
  let t := (4*(j.val:ℝ)+2)/(4*n)
  have e : 4*n*t = 4*(j.val:ℝ)+2 := mul_div_cancel₀ _ (by positivity)
  refine ⟨t,⟨by unfold t; positivity,(div_le_iff₀ (by positivity : 0 < 4*(n:ℝ))).mpr (by linarith)⟩,?_⟩
  intro i hi; rw [gap,e]
  rcases lt_or_gt_of_ne (show j ≠ i from fun e => miss (e.symm ▸ hi)) with h|h
  · left; linarith [show (j.val:ℝ) + 1 ≤ i.val by exact_mod_cast (show j.val+1 ≤ i.val from h)]
  · right; linarith [show (i.val:ℝ) + 1 ≤ j.val by exact_mod_cast (show i.val+1 ≤ j.val from h)]

#print axioms valid
#print axioms gap
#print axioms impossible
#print axioms proper
end
end ObjectiveTransport.Coupled
