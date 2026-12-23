import WhiteBox.Certify

/-! Count raw weight traffic as well as powerful global measurements. -/

namespace WhiteBox
open Module
noncomputable section

variable {B D C A E : Type} [AddCommGroup E] [Module ℝ E]

/-- Select at most `dim W` pivot coordinates from any separating family. -/
theorem pivots [FiniteDimensional ℝ E] (P : A → Row E)
    (sep : ∀ x, x ≠ 0 → ∃ i, P i x ≠ 0) (W : Submodule ℝ E) :
    ∃ S : Finset A, S.card ≤ finrank ℝ W ∧ ∀ x ∈ W, (∀ i ∈ S, P i x = 0) → x = 0 := by
  classical
  induction W using (measure fun W : Submodule ℝ E => finrank ℝ W).wf.induction with
  | h W ih =>
    by_cases h : W = ⊥
    · exact ⟨∅,by simp,fun x hx _ => by simpa [h] using hx⟩
    obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨i,hi⟩ := sep x hn
    let V := W ⊓ (P i).ker
    have hc : finrank ℝ V < finrank ℝ W := by
      apply Submodule.finrank_lt_finrank_of_lt
      exact lt_of_le_not_ge inf_le_left (fun he => hi (he hx).2)
    obtain ⟨S,hs,hS⟩ := ih V hc
    exact ⟨insert i S, (Finset.card_insert_le ..).trans (by omega),fun y hy hz =>
      hS y ⟨hy,hz i (Finset.mem_insert_self ..)⟩ (fun j hj => hz j (Finset.mem_insert_of_mem hj))⟩

/-- One literal matrix entry, not a linear combination of the parameters. -/
def entry (ij : B × D) : Row (B → Vec D) :=
  ⟨⟨fun x => x ij.1 ij.2, by intros; rfl⟩, by intros; rfl⟩

@[simp] theorem entry_apply (ij : B × D) (X : B → Vec D) : entry ij X = X ij.1 ij.2 := rfl

variable [Fintype B] [Fintype D] {s p : ℕ} {U : Submodule ℝ (Vec D)}
  {obs : (B → Vec D) → C} {bad : (B → Vec D) → Prop}

/-- With raw reads, even singleton rarity requires every cell to be covered by
pivots. The inspector is free to choose each entry after seeing all earlier ones. -/
theorem entry_law (hs : 0 < s) (h : Hidden obs bad (signals (fun _ => U) s)) :
    CanAudit entry obs bad Unit p 0 0 0 ↔ Fintype.card B * finrank ℝ U ≤ p := by
  classical
  let W := blocks (fun _ : B => U) Finset.univ
  have hr : finrank ℝ W = Fintype.card B * finrank ℝ U := by
    unfold W
    rw [blocks_rank]
    simp
  rw [← hr]
  constructor
  · intro can
    obtain ⟨d,hd,hb⟩ := (one_seed ..).mp can
    obtain ⟨S,a,hS,ht⟩ := Tree.trace entry (d (obs 0))
    refine (reading_bound W S entry ?_).trans hS
    intro x hx hz
    funext i
    change x i = 0
    by_contra hi
    let y := fun j => if j = i then x i else 0
    let t : Small B s := ⟨{i},by simp; omega⟩
    have hy : y ∈ signals (fun _ => U) s t := by
      refine ⟨fun j => ?_,fun j hj => ?_⟩
      · by_cases he : j = i
        · simpa [y,he] using hx.1 i
        · simp [y,he]
      · simp only [t,Finset.mem_singleton] at hj
        simp [y,hj]
    have hn : y ≠ 0 := fun he => hi (by simpa [y] using congrFun he i)
    obtain ⟨r,hbad,ho⟩ := h.realize _ _ hy hn
    have he : ∀ j ∈ S, entry j (r • y) = 0 := by
      intro j hj
      rw [map_smul]
      have hv : entry j y = 0 := by
        by_cases hi : j.1 = i
        · simpa [y,hi] using hz j hj
        · simp [y,hi]
      rw [hv,smul_zero]
    have hf := hb _ hbad
    rw [ho,ht _ he (fun j => Fin.elim0 j),hd] at hf
    contradiction
  · intro hc
    have sep (x : B → Vec D) (hn : x ≠ 0) : ∃ i, entry i x ≠ 0 := by
      by_contra! hzero
      exact hn (funext fun i => funext fun j => hzero (i,j))
    obtain ⟨S,hS,kill⟩ := pivots entry sep W
    apply (normal_form ..).mpr
    refine ⟨Finset.univ,fun _ => S,0,by simp,fun _ => hS.trans hc,?_⟩
    intro J _ hj x hx ho hz
    obtain ⟨hne,t,ht⟩ := h.cover _ hx ho
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hj
    exact hne (kill x ⟨ht.1,fun j hj => (hj (Finset.mem_univ _)).elim⟩ (hz.1 i hi))

theorem Trial.exact_entries {F : Type} [Fintype F] {w : Trial F D C}
    (h : w.Regular) (hf : w.monitor.Fiber w.ε U) (hm : w.margin ≤ w.gain*w.ε) (hs : 0 < w.s) :
    w.Exact entry p 0 ↔ (Fintype.card F).choose w.k * finrank ℝ U ≤ p := by
  rw [exact_iff h hf hm,entry_law hs (hidden h hf hm)]
  rw [show Fintype.card w.Branch = (Fintype.card F).choose w.k from pattern_count]

end
end WhiteBox
