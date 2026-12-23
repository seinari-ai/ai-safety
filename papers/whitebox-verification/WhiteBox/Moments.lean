import WhiteBox.Obstruction

/-! Robust decoding on an injectively hashed support by bounded power masks.
Eliminating one atom takes first differences of successive moments. -/
namespace WhiteBox.Robust
noncomputable section
variable {B D : Type} [Fintype D] {s q : ℕ} {r : ℝ}

private def moment (T : Finset B) (a : Vec B) (X : B → Vec D) (m : ℕ) :=
  ∑ i ∈ T, (a i)^m • X i

private theorem moment_bound (a : Vec B) (ha : ∀ i, |a i| ≤ 1) (hq : 0 < q)
    {T : Finset B} (ht : T.card ≤ s) (sep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 ≤ q*|a x-a y|)
    (X : B → Vec D) (hr : 0 ≤ r) (hm : ∀ m < s, ‖moment T a X m‖ ≤ r) :
    ∀ x ∈ T, ‖X x‖ ≤ (2*q:ℝ)^s * r := by
  classical
  induction s generalizing T X r with
  | zero => simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)]
  | succ s ih =>
    intro x hx
    by_cases h : ∀ y ∈ T, y = x
    · have he : T = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx,h⟩
      have hb : ‖X x‖ ≤ r := by simpa [moment,he] using hm 0 (Nat.succ_pos _)
      have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
      exact hb.trans (le_mul_of_one_le_left hr (one_le_pow₀ (by linarith)))
    push Not at h
    obtain ⟨y,hy,hyx⟩ := h
    let Y := fun i => (a i-a y) • X i
    have he (m : ℕ) : moment (T.erase y) a Y m = moment T a X (m+1) - a y • moment T a X m := by
      unfold moment
      have eq := Finset.add_sum_erase T (fun i => a i ^ m • Y i) hy
      rw [show a y ^ m • Y y = 0 by simp [Y],zero_add] at eq
      rw [eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Y,smul_smul,← sub_smul,pow_succ]
      congr 1
      ring
    have ht' : (T.erase y).card ≤ s := by rw [Finset.card_erase_of_mem hy]; omega
    have hm' (m) (hms : m < s) : ‖moment (T.erase y) a Y m‖ ≤ 2*r := by
      rw [he,two_mul]
      refine (norm_sub_le ..).trans (add_le_add (hm _ (by omega)) ?_)
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha y)).trans (hm _ (by omega))
    have hy' := ih ht' (fun i hi j hj => sep i (Finset.mem_of_mem_erase hi) j
      (Finset.mem_of_mem_erase hj)) Y (by positivity) hm' x (Finset.mem_erase.mpr ⟨hyx.symm,hx⟩)
    rw [show Y x = (a x-a y) • X x from rfl,norm_smul,Real.norm_eq_abs] at hy'
    calc
      ‖X x‖ ≤ (q*|a x-a y|)*‖X x‖ := le_mul_of_one_le_left (norm_nonneg _) (sep x hx y hy hyx.symm)
      _ = q*(|a x-a y| *‖X x‖) := mul_assoc ..
      _ ≤ q*((2*q:ℝ)^s*(2*r)) := mul_le_mul_of_nonneg_left hy' (by positivity)
      _ = _ := by ring

variable [Fintype B]

omit [Fintype D] in
private theorem restrict_mix {T : Finset B} {X : B → Vec D} (hx : ∀ i ∉ T, X i = 0)
    (a : Vec B) : mixPatch D a X = ∑ i ∈ T, a i • X i := by
  exact (Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => by simp [hx i hi])).symm

/-- Turn one hash function into a block of bounded masks. For the small
alphabet read buckets directly. For larger alphabets use powers 0 through s-1. -/
theorem block (a : B → Fin q) (hq : 0 < q) (hs : 2 ≤ s) {δ : ℝ} (hd : 0 < δ)
    (hd' : δ < 1/2) (scale : q ≤ 2*s*s ∨ 2*δ*(2*q:ℝ)^s < 1) :
    ∃ m : Fin (2*s*s) → Mask B, ∀ T : Finset B, T.card ≤ s → Set.InjOn a T →
      ∀ X : B → Vec D, (∀ i ∉ T, X i = 0) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ ‖X‖ →
        ∃ j, 2*(δ*ρ) < ‖mixPatch D (m j).val X‖ := by
  classical
  rcases scale with small|fine
  · let m (j : Fin (2*s*s)) : Mask B := ⟨fun x => if (a x).val = j.val then 1 else 0,
      fun i => by dsimp only; split <;> norm_num⟩
    refine ⟨m,fun T _ hi X hx ρ hp hX => ?_⟩
    by_contra! h
    apply (show 2*(δ*ρ) < ρ by nlinarith).not_ge
    refine hX.trans ((pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_))
    by_cases hit : i ∈ T
    · let j := Fin.castLE small (a i)
      have he : mixPatch D (m j).val X = X i := by
        rw [restrict_mix hx,Finset.sum_eq_single_of_mem i hit]
        · simp [m,j]
        · intro k hk hki
          have hn : (a k).val ≠ (a i).val := fun h => hki (hi hk hit (Fin.ext h))
          simp [m,j,hn]
      rw [← he]; exact h j
    · rw [hx i hit,norm_zero]; positivity
  · let z := fun i => ((a i).val : ℝ) / q
    have qpos : (0:ℝ) < q := by positivity
    have hz (i) : |z i| ≤ 1 := by
      rw [abs_of_nonneg (show 0 ≤ z i by unfold z; positivity),show z i = _ from rfl,div_le_iff₀ qpos,one_mul]
      exact_mod_cast (a i).isLt.le
    let m (j : Fin (2*s*s)) : Mask B := ⟨fun x => z x ^ j.val,
      fun i => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hz _)⟩
    refine ⟨m,fun T ht hi X hx ρ hp hX => ?_⟩
    by_contra! h
    have sep (x) (hxt : x ∈ T) (y) (hyt : y ∈ T) (hne : x ≠ y) : 1 ≤ q*|z x-z y| := by
      have hn : (a x).val ≠ (a y).val := fun h => hne (hi hxt hyt (Fin.ext h))
      unfold z
      rw [← sub_div,abs_div,abs_of_pos qpos,mul_div_cancel₀ _ qpos.ne']
      rcases lt_or_gt_of_ne hn with hl|hl
      · have hle : ((a x).val:ℝ) + 1 ≤ (a y).val := by exact_mod_cast hl
        linarith [neg_le_abs (((a x).val:ℝ) - (a y).val)]
      · have hle : ((a y).val:ℝ) + 1 ≤ (a x).val := by exact_mod_cast hl
        linarith [le_abs_self (((a x).val:ℝ) - (a y).val)]
    have hm (j) (hj : j < s) : ‖moment T z X j‖ ≤ 2*(δ*ρ) := by
      have hh := h ⟨j,by nlinarith⟩
      rw [restrict_mix hx] at hh
      exact hh
    have hb := moment_bound z hz hq ht sep X (by positivity) hm
    have le : ρ ≤ (2*q:ℝ)^s * (2*(δ*ρ)) := by
      refine hX.trans ((pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_))
      by_cases hit : i ∈ T
      · exact hb i hit
      · rw [hx i hit,norm_zero]; positivity
    linarith [mul_lt_mul_of_pos_right fine hp]

end
end WhiteBox.Robust
