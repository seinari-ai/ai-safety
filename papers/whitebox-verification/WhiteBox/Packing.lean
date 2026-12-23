import WhiteBox.Adversary
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Product and pair-counting obstructions for a code of frozen transcripts. -/
namespace WhiteBox.Robust
noncomputable section
variable {B U : Type} [Fintype B] [Fintype U] {L f p : ℕ} {δ : ℝ}

/-- Closed endpoints: the left endpoint can share the first interval. -/
theorem bins (hd : 0 < δ) : ∃ c : ℝ → Fin ⌈2/δ⌉₊, ∀ x y, |x| ≤ 1 → |y| ≤ 1 →
    c x = c y → |x-y| ≤ δ := by
  let n := ⌈2/δ⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have aux (x : ℝ) : ∃ j : Fin n, |x| ≤ 1 → (j.val:ℝ)*δ ≤ x+1 ∧ x+1 ≤ (j.val+1:ℝ)*δ := by
    by_cases hx : |x| ≤ 1
    · obtain ⟨h1,h2⟩ := abs_le.mp hx
      by_cases h : 0 < x+1
      · let k := ⌈(x+1)/δ⌉₊
        have hk : 0 < k := Nat.ceil_pos.mpr (div_pos h hd)
        have hk' : k ≤ n := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hd.le)
        refine ⟨⟨k-1,by omega⟩,fun _ => ?_⟩
        have hu : (x+1)/δ ≤ (k:ℝ) := Nat.le_ceil _
        have hl : (k:ℝ) < (x+1)/δ + 1 := Nat.ceil_lt_add_one (div_nonneg h.le hd.le)
        simp only [Nat.cast_sub hk,Nat.cast_one]
        exact ⟨(le_div_iff₀ hd).mp (by linarith), (div_le_iff₀ hd).mp (by linarith)⟩
      · exact ⟨⟨0,hn⟩,fun _ => by simp; constructor <;> linarith⟩
    · exact ⟨⟨0,hn⟩,fun h => (hx h).elim⟩
  choose c hc using aux
  refine ⟨c,fun x y hx hy e => ?_⟩
  have h := hc x hx
  rw [e] at h
  exact abs_le.mpr ⟨by linarith [hc y hy],by linarith [hc y hy]⟩

/-- Each coordinate pays for all its monochromatic ordered pairs, including the diagonal. -/
private theorem pairs [DecidableEq U] (c : B → U) :
    (Fintype.card B)^2 ≤ Fintype.card U * ∑ x, ∑ y, if c y = c x then 1 else 0 := by
  let n := fun u => (Finset.univ.filter fun x => c x = u).card
  have hs : ∑ u, n u = Fintype.card B := by
    simpa [n] using Finset.sum_fiberwise Finset.univ c (fun _ => (1:ℕ))
  have he : (∑ x, ∑ y, if c y = c x then 1 else 0) = ∑ u, (n u)^2 := by
    simp only [← Finset.card_filter]
    change (∑ x, n (c x)) = _
    rw [← Finset.sum_fiberwise Finset.univ c (fun x => n (c x))]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_eq_card_nsmul (b := n u) (fun i hi => congrArg n (Finset.mem_filter.mp hi).2),
      smul_eq_mul, sq]
  rw [he,← hs]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : U => (1:ℕ)) n

/-- The projection bound and the q-ary Plotkin count for the same code. -/
theorem packing (hn : 2 ≤ Fintype.card B) (hl : f+1 ≤ L) (c : Fin L → B → U)
    (inj : ∀ J : Finset (Fin L), J.card = f+1 → ∀ x y, (∀ i ∈ J, c i x = c i y) → x = y) :
    Fintype.card B ≤ Fintype.card U ^ (f+1) ∧
    L * Fintype.card B ≤ Fintype.card U * (L + f * (Fintype.card B - 1)) := by
  classical
  constructor
  · obtain ⟨J,_,hj⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin L))) (show f+1 ≤ (Finset.univ : Finset (Fin L)).card by rw [Finset.card_univ,Fintype.card_fin]; exact hl)
    have hi : Function.Injective (fun x (i : J) => c i x) := fun x y h =>
      inj J hj x y (fun i hi => congrFun h ⟨i,hi⟩)
    simpa [Fintype.card_fun,hj] using Fintype.card_le_of_injective _ hi
  · have per (x : B) : (∑ y, ∑ i, if c i y = c i x then 1 else 0) ≤ L + f * (Fintype.card B - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      simp only [ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
      apply Nat.add_le_add_left
      have hu : (∑ _y ∈ Finset.univ.erase x, f) = f * (Fintype.card B - 1) := by
        simp [Finset.card_erase_of_mem,mul_comm]
      rw [← hu]
      refine Finset.sum_le_sum fun y hy => ?_
      rw [← Finset.card_filter]
      by_contra! h
      obtain ⟨J,hj,he⟩ := Finset.exists_subset_card_eq h
      exact (Finset.mem_erase.mp hy).1 (inj J he y x (fun i hi => (Finset.mem_filter.mp (hj hi)).2))
    have low := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pairs (c i))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum,
      Finset.sum_comm] at low
    have high := Finset.sum_le_sum (s := Finset.univ) (fun x _ => per x)
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at high
    have ht := low.trans (Nat.mul_le_mul_left _ (by
      apply le_trans _ high
      exact le_of_eq (Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card B by omega)
    convert ht using 1 <;> first | rfl | ring

end
end WhiteBox.Robust
