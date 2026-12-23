import WhiteBox.Packing

/-! A two-cell subfamily suffices for the general adaptive rate obstruction. -/
namespace WhiteBox.Robust
noncomputable section
variable {B D C : Type} [Fintype B] [Fintype D] {s p L f : ℕ} {η ρ δ : ℝ}
  {obs : (B → Vec D) → C} {bad : (B → Vec D) → Prop}

structure Shell (obs : (B → Vec D) → C) (bad : (B → Vec D) → Prop) (s : ℕ) (ρ : ℝ) : Prop where
  positive : 0 < ρ
  large : ∀ X, bad X → obs X = obs 0 → Sparse s X ∧ ρ ≤ ‖X‖
  pair : ∀ x y : B, x ≠ y → ∀ k : ℝ, |k| ≤ 1 → ∃ X, bad X ∧ obs X = obs 0 ∧
    ∀ a : Vec B, ‖mixPatch D a X‖ = |a x - k*a y| * ρ

/-- All signed sparse rays of the flat fiber occur on the decision boundary. -/
theorem network_ray {F : Type} [Fintype F] {w : Trial F D C} {H : Submodule ℝ (Vec D)}
    (hw : w.Regular) (hf : w.monitor.Fiber w.ε H) (hr : 0 < Module.finrank ℝ H)
    (hm : w.margin ≤ w.gain*w.ε) (c : Vec w.Branch) (hs : Sparse w.s c)
    (hc : ∀ i, |c i| ≤ 1) (x : w.Branch) (hx : c x = 1) :
    ∃ X, w.Bad X ∧ w.report X = w.report 0 ∧ ∀ a : Vec w.Branch,
      ‖mixPatch D a X‖ = |∑ i, a i * c i| * (w.margin / w.gain) := by
  have hg := pos_of_mul_pos_left (hw.positive.trans_le hm) hw.tolerance
  let r := w.margin / w.gain
  have hp : 0 < r := div_pos hw.positive hg
  have : Nontrivial H := Module.finrank_pos_iff.mp hr
  obtain ⟨v,hv⟩ := exists_ne (0 : H)
  let u := (r / ‖v.val‖) • v.val
  have hu : ‖u‖ = r := by
    have hn : v.val ≠ 0 := fun h => hv (Subtype.ext h)
    rw [show u = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (div_nonneg hp.le (norm_nonneg _)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
  have hm' : u ∈ H := H.smul_mem _ v.property
  let X : w.Weights := fun i => c i • u
  have hn : ‖X‖ = r := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hp.le).mpr fun i => ?_) ?_
    · simp only [X,norm_smul,Real.norm_eq_abs,hu]; exact mul_le_of_le_one_left hp.le (hc i)
    · simpa [X,hx,hu] using norm_le_pi_norm X x
  have hb : w.Bad X ∧ w.report X = w.report 0 := by
    apply (Trial.blind_iff hw X hf).mpr
    rw [hn]
    obtain ⟨T,hT⟩ := hs
    exact ⟨⟨T,fun i hi => by simp [X,hT i hi]⟩,fun i => H.smul_mem _ hm',
      (div_le_iff₀' hg).mpr hm,(div_le_iff₀' hg).mp le_rfl⟩
  refine ⟨X,hb.1,hb.2,fun a => ?_⟩
  simp only [mixPatch,LinearMap.coe_mk,AddHom.coe_mk,X,smul_smul,← Finset.sum_smul,
    norm_smul,Real.norm_eq_abs,hu,r]

/-- A flat fitting fiber contains the entire signed two-cell family at the
behavioral boundary. The theorem also applies to other reports via `Shell`. -/
theorem network_shell {F : Type} [Fintype F] {w : Trial F D C} {H : Submodule ℝ (Vec D)}
    (hw : w.Regular) (hf : w.monitor.Fiber w.ε H) (hr : 0 < Module.finrank ℝ H)
    (hs : 2 ≤ w.s) (hm : w.margin ≤ w.gain*w.ε) :
    Shell w.report w.Bad w.s (w.margin / w.gain) := by
  classical
  have hg := pos_of_mul_pos_left (hw.positive.trans_le hm) hw.tolerance
  let r := w.margin / w.gain
  have hp : 0 < r := div_pos hw.positive hg
  refine ⟨hp,fun X hx he => ?_,?_⟩
  · obtain ⟨ha,_,_,hb⟩ := (Trial.blind_iff hw X hf).mp ⟨hx,he⟩
    exact ⟨ha,(div_le_iff₀' hg).mpr hb⟩
  intro x y hxy k hk
  let c : Vec w.Branch := fun i => if i = x then 1 else if i = y then -k else 0
  have hs' : Sparse w.s c := ⟨⟨{x,y},by simpa [hxy] using hs⟩,by
    intro i hi; simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    simp [c,hi]⟩
  obtain ⟨X,hb,ho,ha⟩ := network_ray hw hf hr hm c hs' (by
    intro i; unfold c; split; norm_num; split <;> simp [hk]) x (by simp [c])
  refine ⟨X,hb,ho,fun a => ?_⟩
  rw [ha,← Finset.sum_subset (Finset.subset_univ ({x,y} : Finset w.Branch)) (by
    intro i _ hi; simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    simp [c,hi])]
  simp [c,hxy,hxy.symm,sub_eq_add_neg,mul_comm]

private theorem two (hn : 2 ≤ Fintype.card B) : ∃ x y : B, x ≠ y := by
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp hn
  exact exists_pair_ne B

theorem barrier (H : Shell obs bad s ρ) (hn : 2 ≤ Fintype.card B) (hl : f+1 ≤ L)
    (he : ρ ≤ 2*η) : ¬ Can obs bad L f p η := by
  rintro ⟨d,hc,hb⟩
  obtain ⟨x,y,hxy⟩ := two hn
  obtain ⟨X,hx,ho,ha⟩ := H.pair x y hxy 0 (by norm_num)
  obtain ⟨J,_,hj⟩ := Finset.exists_subset_card_eq (show f+1 ≤ (Finset.univ : Finset (Fin L)).card by
    rw [Finset.card_univ,Fintype.card_fin]; exact hl)
  refine hb X hx ho J hj fun i _ => (d i).midpoint (hc i) X (fun a => ?_)
  rw [ha,zero_mul,sub_zero]
  exact (mul_le_of_le_one_left H.positive.le (a.property x)).trans he

/-- Stronger than distinct colors: no scaled pair can be close on a coalition. -/
theorem separated (H : Shell obs bad s ρ) (hd : 0 < δ) (he : δ*ρ ≤ η)
    (hc : Can obs bad L f p η) : ∃ a : Fin L → Fin p → Mask B,
    ∀ J : Finset (Fin L), J.card = f+1 → ∀ x y : B, x ≠ y → ∀ k : ℝ, |k| ≤ 1 →
      ¬ ∀ i ∈ J, ∀ j, |(a i j).val x - k*(a i j).val y| ≤ δ := by
  obtain ⟨d,hc,hb⟩ := hc
  refine ⟨fun i => (d i).frozen,fun J hj x y hxy k hk ha => ?_⟩
  obtain ⟨X,hx,ho,hm⟩ := H.pair x y hxy k hk
  refine hb X hx ho J hj fun i hi => (d i).zeroPath ((mul_pos hd H.positive).le.trans he)
    (hc i) X (fun j => ?_)
  rw [hm]
  exact (mul_le_mul_of_nonneg_right (ha i hi j) H.positive.le).trans he

theorem lower (H : Shell obs bad s ρ) (hn : 2 ≤ Fintype.card B) (hl : f+1 ≤ L)
    (hd : 0 < δ) (he : δ*ρ ≤ η) (hc : Can obs bad L f p η) :
    let Q := ⌈2/δ⌉₊ ^ p
    0 < p ∧ Fintype.card B ≤ Q ^ (f+1) ∧
    L * Fintype.card B ≤ Q * (L + f * (Fintype.card B - 1)) := by
  obtain ⟨a,ha⟩ := separated H hd he hc
  obtain ⟨c,hc⟩ := bins hd
  let col (i : Fin L) (x : B) (j : Fin p) := c ((a i j).val x)
  have h := packing hn hl col (by
    intro J hj x y hh
    by_contra hxy
    apply ha J hj x y hxy 1 (by norm_num)
    intro i hi j
    rw [one_mul]
    exact hc _ _ ((a i j).property x) ((a i j).property y) (congrFun (hh i hi) j))
  simp only [Fintype.card_fun,Fintype.card_fin] at h
  refine ⟨?_,h⟩
  by_contra! hz
  have := h.1
  rw [Nat.eq_zero_of_le_zero hz,pow_zero,one_pow] at this
  omega

end
end WhiteBox.Robust
