import WhiteBox.Thresholds

/-! Bounded steering and worst-case vector answer errors. Errors can depend on the
seed and the entire interaction. No continuity or measurability of a branch is required. -/
namespace WhiteBox.Robust
noncomputable section

abbrev Mask (B : Type) := {a : Vec B // ∀ i, |a i| ≤ 1}

inductive Plan (B D : Type) : ℕ → Type where
  | done {p} (clean : Bool) : Plan B D p
  | ask {p} (a : Mask B) (next : Vec D → Plan B D p) : Plan B D (p+1)

variable {B D C : Type} [Fintype B] [Fintype D] {p L f b R s : ℕ} {η ρ : ℝ}

def Plan.possible (η : ℝ) (X : B → Vec D) (v : Bool) : {p : ℕ} → Plan B D p → Prop
  | _, .done w => w = v
  | _, .ask a k => ∃ y, ‖y - mixPatch D a.val X‖ ≤ η ∧ (k y).possible η X v

def Plan.frozen : {p : ℕ} → Plan B D p → Fin p → Mask B
  | _, .done _ => fun _ => ⟨0,by simp⟩
  | _, .ask a k => Fin.cons a (k 0).frozen

theorem Plan.zeroPath (d : Plan B D p) (he : 0 ≤ η) (hc : ¬ d.possible η 0 false)
    (X : B → Vec D) (hx : ∀ j, ‖mixPatch D (d.frozen j).val X‖ ≤ η) :
    d.possible η X true := by
  induction d with
  | done w => cases w <;> simp_all [possible]
  | ask a k ih =>
    rw [Fin.forall_fin_succ] at hx
    simp only [frozen,Fin.cons_zero,Fin.cons_succ] at hx
    refine ⟨0,by simpa using hx.1,ih 0 (fun h => hc ⟨0,by simpa using he,h⟩) hx.2⟩

theorem Plan.midpoint (d : Plan B D p) (hc : ¬ d.possible η 0 false)
    (X : B → Vec D) (hx : ∀ a : Mask B, ‖mixPatch D a.val X‖ ≤ 2*η) :
    d.possible η X true := by
  induction d with
  | done w => cases w <;> simp_all [possible]
  | ask a k ih =>
    let z := mixPatch D a.val X
    let y := (1/2 : ℝ) • z
    have hy : ‖y‖ ≤ η := by
      rw [show y = (1/2 : ℝ) • z from rfl, norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
      change (1/2:ℝ) * ‖mixPatch D a.val X‖ ≤ η
      linarith [hx a]
    have hsub : y - z = -y := by
      ext i; simp [y]; ring
    refine ⟨y,?_,ih y (fun h => hc ⟨y,by simpa using hy,h⟩)⟩
    change ‖y-z‖ ≤ η
    rwa [hsub,norm_neg]

/-- Reference-accepting seeds, after dropping the permitted false alarms. -/
def Can (obs : (B → Vec D) → C) (bad : (B → Vec D) → Prop) (L f p : ℕ) (η : ℝ) : Prop :=
  ∃ d : Fin L → Plan B D p, (∀ i, ¬ (d i).possible η 0 false) ∧
    ∀ X, bad X → obs X = obs 0 → ∀ J : Finset (Fin L), J.card = f+1 →
      ¬ ∀ i ∈ J, (d i).possible η X true

open scoped Classical in
def errors (d : Fin R → C → Plan B D p) (obs : (B → Vec D) → C) (X : B → Vec D)
    (η : ℝ) (v : Bool) := Finset.univ.filter fun i => (d i (obs X)).possible η X v

variable {obs : (B → Vec D) → C} {bad : (B → Vec D) → Prop}

/-- This normal form discards seeds, not adaptive branches. The model X is fixed
before the seed; each seed may have a different witness to its error. -/
theorem seed_reduction : (∃ d : Fin R → C → Plan B D p,
    (errors d obs 0 η false).card ≤ b ∧ ∀ X, bad X → (errors d obs X η true).card ≤ f) ↔
    Can obs bad (R-b) f p η := by
  classical
  constructor
  · rintro ⟨d,hc,hb⟩
    let A := (errors d obs 0 η false)ᶜ
    have ha : R-b ≤ A.card := by simp [A,Finset.card_compl]; omega
    obtain ⟨S,hs,he⟩ := Finset.exists_subset_card_eq ha
    let e := S.equivFinOfCardEq he
    let u : Fin (R-b) ↪ Fin R := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
    refine ⟨fun i => d (u i) (obs 0),fun i hi => ?_,fun X hx ho J hj hz => ?_⟩
    · have hi' : u i ∈ A := hs (e.symm i).property
      exact Finset.mem_compl.mp hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    · have hsub : J.map u ⊆ errors d obs X η true := by
        intro j hj'
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [ho]; exact hz i hi⟩
      have := (Finset.card_le_card hsub).trans (hb X hx)
      rw [Finset.card_map,hj] at this; omega
  · rintro ⟨d,hc,hb⟩
    let u : Fin (R-b) ↪ Fin R := Fin.castLEEmb (Nat.sub_le _ _)
    let D' (j : Fin R) (c : C) : Plan B D p :=
      if hj : j.val < R-b ∧ c = obs 0 then d ⟨j.val,hj.1⟩ else .done false
    have du (i : Fin (R-b)) : D' (u i) (obs 0) = d i := dif_pos ⟨i.isLt,rfl⟩
    refine ⟨D',?_,fun X hx => ?_⟩
    · have hsub : Finset.univ.map u ⊆ (errors D' obs 0 η false)ᶜ := by
        intro j hj
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
        exact Finset.mem_compl.mpr fun hi => hc i (by rw [← du]; exact (Finset.mem_filter.mp hi).2)
      have := Finset.card_le_card hsub
      rw [Finset.card_map,Finset.card_univ,Fintype.card_fin,Finset.card_compl,Fintype.card_fin] at this
      have := (errors D' obs 0 η false).card_le_univ
      simp only [Fintype.card_fin] at this
      omega
    · let A := Finset.univ.filter fun i => obs X = obs 0 ∧ (d i).possible η X true
      have hsub : errors D' obs X η true ⊆ A.map u := by
        intro j hj
        have hp := (Finset.mem_filter.mp hj).2
        unfold D' at hp
        split at hp
        · next h => exact Finset.mem_map.mpr ⟨⟨j.val,h.1⟩,Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,h.2,hp⟩,rfl⟩
        · simp [Plan.possible] at hp
      apply (Finset.card_le_card hsub).trans
      rw [Finset.card_map]
      by_contra! h
      obtain ⟨J,hj,he⟩ := Finset.exists_subset_card_eq h
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt h)
      exact hb X hx (Finset.mem_filter.mp hi).2.1 J he
        (fun j hj' => (Finset.mem_filter.mp (hj hj')).2.2)

def Plan.uses (allowed : Mask B → Prop) : {n : ℕ} → Plan B D n → Prop
  | _, .done _ => True
  | _, .ask a k => allowed a ∧ ∀ y, (k y).uses allowed

theorem threshold (allowed : Mask B → Prop) {n : ℕ} (r : Fin n → Mask B)
    (ok : ∀ j, allowed (r j)) : ∃ d : Plan B D n, d.uses allowed ∧ ¬ d.possible η 0 false ∧
      ∀ X, d.possible η X true → ∀ j, ‖mixPatch D (r j).val X‖ ≤ 2*η := by
    classical
    induction n with
    | zero => exact ⟨.done true, trivial, by simp [Plan.possible], fun _ _ i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨d,hd,hc,hb⟩ := ih (fun i => r i.succ) (fun i => ok i.succ)
      refine ⟨.ask (r 0) (fun y => if ‖y‖ ≤ η then d else .done false),⟨ok 0,?_⟩,?_,?_⟩
      · intro y; dsimp only; split; exact hd; trivial
      · rintro ⟨y,hy,h⟩
        simp only [map_zero,sub_zero] at hy
        simp only [if_pos hy] at h
        exact hc h
      · rintro X ⟨y,hy,h⟩
        dsimp only at h
        split at h
        · next he =>
            rw [Fin.forall_fin_succ]
            refine ⟨?_,hb X h⟩
            rw [norm_sub_rev] at hy
            linarith [norm_le_norm_sub_add (mixPatch D (r 0).val X) y]
        · simp [Plan.possible] at h

/-- A fixed family with a strict 2η separation compiles to threshold tests. -/
theorem compile (a : Fin L → Fin p → Mask B) (sep : ∀ X, bad X → obs X = obs 0 →
    ∀ J : Finset (Fin L), J.card = f+1 → ∃ i ∈ J, ∃ j, 2*η < ‖mixPatch D (a i j).val X‖) :
    Can obs bad L f p η := by
  classical
  choose d _ hc hb using fun i => threshold (D := D) (η := η) (fun _ => True) (a i) (fun _ => trivial)
  refine ⟨d,hc,fun X hx ho J hj hz => ?_⟩
  obtain ⟨i,hi,j,hj'⟩ := sep X hx ho J hj
  exact hj'.not_ge (hb i X (hz i hi) j)

end
end WhiteBox.Robust
