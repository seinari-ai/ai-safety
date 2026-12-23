import WhiteBox.Examples

/-! An adaptivity gap for full classification. On the clean report a fixed
slate must have zero kernel even on supports of size 2s−1, whereas adaptive
classification can end with a single transcript-dependent scalar. -/
namespace WhiteBox
open Module
noncomputable section

variable {B D : Type} [Fintype B] [Fintype D] {s : ℕ} {H : Submodule ℝ (Vec D)}

/-- Split a sparse direction into two s-sparse arrays, sharing a peak column.
Their difference is half the original; the second has at most half the norm. -/
private theorem peak_split {Z : B → Vec D} (hz : Sparse (2*s-1) Z)
    (hh : ∀ i, Z i ∈ H) (hp : 0 < ‖Z‖) :
    ∃ X Y : B → Vec D, Sparse s X ∧ Sparse s Y ∧ (∀ i, X i ∈ H) ∧ (∀ i, Y i ∈ H) ∧
      ‖X‖ = ‖Z‖ ∧ ‖Y‖ < ‖Z‖ ∧ X - Y = (1/2:ℝ) • Z := by
  classical
  obtain ⟨⟨T,ht⟩,hs⟩ := hz
  change ∀ i ∉ T, Z i = 0 at hs
  have hex : ¬ ∀ i, ‖Z i‖ < ‖Z‖ := fun h => (lt_irrefl _) ((pi_norm_lt_iff hp).mpr h)
  obtain ⟨i,hi⟩ := not_forall.mp hex
  have hit : i ∈ T := by by_contra h; rw [hs i h,norm_zero] at hi; exact hi hp
  have htp := Finset.card_pos.mpr ⟨i,hit⟩
  obtain ⟨U,hu,hc⟩ := Finset.exists_subset_card_eq (min_le_right (s-1) (T.erase i).card)
  let V := T \ U
  have hiu : i ∉ U := fun h => (Finset.mem_erase.mp (hu h)).1 rfl
  have hv : V.card ≤ s := by
    rw [Finset.card_erase_of_mem hit] at hc
    rw [show V = _ from rfl,Finset.card_sdiff_of_subset (hu.trans (Finset.erase_subset ..))]
    omega
  let A := (1/2:ℝ) • Z
  let X := fun j => if j = i then Z j else if j ∈ U then A j else 0
  let Y := X - A
  have ha (j) : ‖A j‖ ≤ ‖Z‖/2 := by
    simp only [A,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (show (0:ℝ)<1/2 by norm_num)]
    linarith [norm_le_pi_norm Z j]
  have hy : Y i = A i := by
    change X i - A i = A i
    rw [show X i = Z i by simp [X],sub_eq_iff_eq_add]
    simp only [A,Pi.smul_apply,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  have ha' (j) : A j ∈ H := H.smul_mem _ (hh j)
  have hx (j) : X j ∈ H := by
    unfold X; split
    · exact hh _
    · split
      · exact ha' _
      · exact H.zero_mem
  refine ⟨X,Y,⟨⟨insert i U,(Finset.card_insert_le ..).trans (by omega)⟩,?_⟩,
    ⟨⟨V,hv⟩,?_⟩,hx,fun j => H.sub_mem (hx j) (ha' j),?_,?_,sub_sub_cancel ..⟩
  · intro j hj
    change j ∉ insert i U at hj
    simp only [Finset.mem_insert,not_or] at hj
    simp [X,hj.1,hj.2]
  · intro j hj
    change j ∉ T \ U at hj
    have hji : j ≠ i := fun e => hj (e.symm ▸ Finset.mem_sdiff.mpr ⟨hit,hiu⟩)
    by_cases h : j ∈ U
    · simp [Y,X,hji,h]
    · have ht' : j ∉ T := fun ht' => hj (Finset.mem_sdiff.mpr ⟨ht',h⟩)
      simp [Y,X,hji,h,A,hs j ht']
  · apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg hp.le]
      intro j
      unfold X; split
      · exact norm_le_pi_norm _ _
      · split
        · linarith [ha j]
        · rw [norm_zero]; exact hp.le
    · exact (le_of_not_gt hi).trans (by simpa [X] using norm_le_pi_norm X i)
  · apply lt_of_le_of_lt _ (show ‖Z‖/2 < ‖Z‖ by linarith)
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    by_cases hji : j = i
    · rw [hji,hy]; exact ha i
    by_cases h : j ∈ U
    · simp [Y,X,hji,h]; positivity
    · simpa [Y,X,hji,h] using ha j

namespace Trial
variable {F C : Type} [Fintype F] {w : Trial F D C} {p q : ℕ}

/-- The slate can depend arbitrarily on the free report. Its final classifier
may apply any function to that report and all observed answers. -/
def Fixed (w : Trial F D C) (p q : ℕ) : Prop :=
  ∀ c : w.Branch → C, ∃ (S : Finset (Vec w.Branch)) (a : Fin q → Row w.Weights), S.card ≤ p ∧
    ∀ X Y, w.Rare X → w.Fidelity X → w.report X = c →
      w.Rare Y → w.Fidelity Y → w.report Y = c →
      (∀ m ∈ S, mixPatch D m X = mixPatch D m Y) → (∀ j, a j X = a j Y) → w.clear X = w.clear Y

theorem fixed_lower (h : w.Regular) (hf : w.monitor.Fiber w.ε H) (hm : w.margin ≤ w.gain*w.ε)
    (d : w.Fixed p q) : min (2*w.s-1) (Fintype.card w.Branch) * finrank ℝ H ≤ q + p*finrank ℝ H := by
  classical
  let v := {w with s := 2*w.s-1}
  have hv : v.Regular := ⟨h.geometry,h.noise,h.separation,h.tolerance,h.positive⟩
  have hg := pos_of_mul_pos_left (h.positive.trans_le hm) h.tolerance
  have hg' : w.g^w.L ≠ 0 := by rw [← abs_pos,abs_pow]; exact hg
  obtain ⟨S,a,hs,hd⟩ := d (w.report 0)
  have can : CanAudit (mixPatch D) v.report v.Bad Unit p q 0 0 := by
    rw [normal_form]
    refine ⟨Finset.univ,fun _ => S,fun _ => a,by simp,fun _ => hs,?_⟩
    intro J _ hj W hw ho hz
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hj
    obtain ⟨⟨T,hT⟩,hh,_,hw'⟩ := (blind_iff hv W hf).mp ⟨hw,ho⟩
    let r := w.margin / w.gain
    have hr : 0 < r := div_pos h.positive hg
    have hw0 := hr.trans_le ((div_le_iff₀' hg).mpr hw')
    let b := r / ‖W‖
    let Z : w.Weights := b • W
    have hn : ‖Z‖ = r := by
      rw [show Z = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg
        (div_nonneg hr.le hw0.le),div_mul_cancel₀ _ hw0.ne']
    have hZ : Sparse (2*w.s-1) Z := ⟨T,fun j hj => by simp [Z,hT j hj]⟩
    obtain ⟨X,Y,hx,hy,hhx,hhy,hX,hY,he⟩ := peak_split hZ (fun j => H.smul_mem b (hh j))
      (hn.symm ▸ hr : 0 < ‖Z‖)
    have heps : ‖Z‖ ≤ w.ε := hn.le.trans ((div_le_iff₀' hg).mpr hm)
    have fit (V : w.Weights) (hV : ∀ j, V j ∈ H) (le : ‖V‖ ≤ ‖Z‖) :
        w.Fidelity V ∧ w.report V = w.report 0 := by
      have hb (j) := (Monitor.blind_iff hf (V j)).mpr
        ⟨(norm_le_pi_norm V j).trans (le.trans heps),hV j⟩
      refine ⟨(fidelity_iff h V).mpr (fun j => (hb j).1),funext (fun j => ?_)⟩
      rw [report_eval h,report_eval h]; exact (hb j).2
    obtain ⟨fx,ox⟩ := fit X hhx hX.le
    obtain ⟨fy,oy⟩ := fit Y hhy hY.le
    have eq := hd X Y ((rare_iff h X hg').mpr hx) fx ox ((rare_iff h Y hg').mpr hy) fy oy
      (fun m hm => sub_eq_zero.mp (by rw [← map_sub,he,map_smul,show Z = b • W from rfl,
        map_smul,hz.1 i hi m hm,smul_zero,smul_zero]))
      (fun j => sub_eq_zero.mp (by rw [← map_sub,he,map_smul,show Z = b • W from rfl,
        map_smul,hz.2 i hi j,smul_zero,smul_zero]))
    have hy' : w.gain * ‖Y‖ < w.margin := (lt_div_iff₀' hg).mp (hY.trans_eq hn)
    have hx' : w.margin ≤ w.gain * ‖X‖ := (div_le_iff₀' hg).mp (hX.trans hn).symm.le
    simp [clear,hy',hx'.not_gt] at eq
  have hk := (mixed_law (hidden hv hf hm)).mp can
  simpa [v] using hk

end Trial

theorem Example.adaptivity_gap : Example.demo.Decides (mixPatch Example.D) 1 97 ∧
    ∀ q, Example.demo.Fixed 1 q → 192 ≤ q := by
  refine ⟨Example.full_margin.1,fun q h => ?_⟩
  have hb := Trial.fixed_lower Example.valid (SAE.fiber Example.slack) Example.boundary h
  rw [Example.nullity,show Fintype.card Example.demo.Branch = 58653 from Example.shape.2.2.2] at hb
  norm_num [Example.demo,Example.family] at hb
  omega

end
end WhiteBox
