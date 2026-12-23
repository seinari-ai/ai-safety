import WhiteBox.Obstruction

/-! Two interface checks: how many coefficients actually have to be driven,
and how error in a synthesized mask contributes to answer error. -/
namespace WhiteBox.Robust
noncomputable section
variable {B D C : Type} [Fintype B] [Fintype D] {s p L f : ℕ} {η ρ : ℝ}
  {obs : (B → Vec D) → C} {bad : (B → Vec D) → Prop}

/-- Count coefficients exceeding the cancellation radius on the zero paths.
The bound applies to every successful design, including adaptive ones. -/
theorem traffic (H : Shell obs bad s ρ) (hn : 2 ≤ Fintype.card B) (he : 0 ≤ η)
    (d : Fin L → Plan B D p) (hc : ∀ i, ¬ (d i).possible η 0 false)
    (hb : ∀ X, bad X → obs X = obs 0 → ∀ J : Finset (Fin L), J.card = f+1 →
      ¬ ∀ i ∈ J, (d i).possible η X true) :
    Fintype.card B * (L-f) ≤ ∑ i, ∑ j, (Finset.univ.filter fun x =>
      η < |((d i).frozen j).val x| * ρ).card := by
  classical
  let hit := fun (x : B) i j => η < |((d i).frozen j).val x| * ρ
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp hn
  have per (x : B) : L-f ≤ ∑ i, ∑ j, if hit x i j then 1 else 0 := by
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨X,hx,ho,ha⟩ := H.pair x y hy.symm 0 (by norm_num)
    let S := Finset.univ.filter fun i => ∃ j, hit x i j
    have hmiss : Sᶜ.card ≤ f := by
      by_contra! h
      obtain ⟨J,hj,hJ⟩ := Finset.exists_subset_card_eq h
      apply hb X hx ho J hJ
      intro i hi
      apply (d i).zeroPath he (hc i) X
      intro j
      rw [ha,zero_mul,sub_zero]
      exact le_of_not_gt fun h' => Finset.mem_compl.mp (hj hi)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,h'⟩)
    rw [Finset.card_compl,Fintype.card_fin] at hmiss
    apply le_trans (show L-f ≤ S.card by omega)
    unfold S
    rw [Finset.card_filter]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← Finset.card_filter]
    split
    · next h =>
        obtain ⟨j,hj⟩ := h
        exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    · exact Nat.zero_le _
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => per x)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Finset.sum_comm] at h
  exact h.trans (le_of_eq (Finset.sum_congr rfl (fun i _ => by
    rw [Finset.sum_comm]; simp only [Finset.card_filter,hit])))

/-- If a controller delivers m' instead of m and a readout errs by β, the
answer is admissible for the ideal protocol at radius β+sαε. -/
theorem synthesis {X : B → Vec D} {m m' : Vec B} {y : Vec D} {α β ε : ℝ}
    (hs : Sparse s X) (hx : ‖X‖ ≤ ε) (ha : ‖m'-m‖ ≤ α)
    (hy : ‖y - mixPatch D m' X‖ ≤ β) : ‖y - mixPatch D m X‖ ≤ β + s*α*ε := by
  obtain ⟨T,hT⟩ := hs
  refine (norm_sub_le_norm_sub_add_norm_sub y (mixPatch D m' X) _).trans (add_le_add hy ?_)
  change ‖mix X m' - mix X m‖ ≤ _
  rw [← map_sub]
  change ‖∑ i, (m'-m) i • X i‖ ≤ _
  rw [← Finset.sum_subset (Finset.subset_univ T.val) (fun i _ hi => by simp [hT i hi])]
  have hα := (norm_nonneg _).trans ha
  have hε := (norm_nonneg _).trans hx
  calc
    _ ≤ ∑ _i ∈ T.val, α*ε := (norm_sum_le ..).trans (Finset.sum_le_sum (fun i _ => by
      rw [norm_smul]
      exact mul_le_mul ((norm_le_pi_norm _ i).trans ha) ((norm_le_pi_norm X i).trans hx)
        (norm_nonneg _) hα))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr T.property) hα) hε

end
end WhiteBox.Robust
