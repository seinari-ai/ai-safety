import WhiteBox.Triple

/-! Sign-optimal three-sparse testing, including adaptive lower bounds. -/
namespace WhiteBox.Robust
noncomputable section
variable {B D C : Type} {n p : ℕ} {r ρ η : ℝ}

def Sign (a : Mask B) : Prop := ∀ i, (a.val i = 1 ∨ a.val i = -1)

/-- Deterministic, reference-safe, with the alphabet constraint on every branch.
As in `Can`, a changed free report is rejected outright. -/
def Signed [Fintype B] [Fintype D] (obs : (B → Vec D) → C) (bad : (B → Vec D) → Prop)
    (p : ℕ) (η : ℝ) : Prop := ∃ d : Plan B D p, d.uses Sign ∧ ¬ d.possible η 0 false ∧
      ∀ X, bad X → obs X = obs 0 → ¬ d.possible η X true

private def bit (b : Bool) : ℝ := if b then 1 else -1

private theorem align {a b c y z : ℝ} (ha : a = 1 ∨ a = -1) (hc : c = 1 ∨ c = -1)
    (hb : (0 ≤ y ∧ b = a) ∨ (y ≤ 0 ∧ b = -a)) (hy : |z| ≤ |y|) : 1 ≤ |a+y*b+z*c| := by
  have he : |a+y*b| = 1+|y| := by
    rcases hb with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases ha with rfl|rfl <;>
      simp [abs_of_nonneg,abs_of_nonpos,h] <;>
      first | linarith | rw [abs_of_nonpos (by linarith)]; ring
  have hz : |z*c| = |z| := by rcases hc with rfl|rfl <;> simp
  have h := abs_sub (a+y*b+z*c) (z*c)
  rw [add_sub_cancel_right,he,hz] at h
  linarith

/-- A common +1 prefix and any injective binary labelling work simultaneously
at every subcritical precision. -/
theorem sign_design (label : B ↪ (Fin n → Bool)) :
    ∃ a : Fin (n+1) → Mask B, (∀ l, Sign (a l)) ∧ ∀ r : ℝ, r < 1 → Tests a r := by
  let a : Fin (n+1) → Mask B := Fin.cons ⟨fun _ => 1,by simp⟩
    (fun k => ⟨fun i => bit (label i k),by intro i; dsimp only [bit]; split <;> norm_num⟩)
  have sg (l) : Sign (a l) := by
    intro i
    cases l using Fin.cases with
    | zero => left; rfl
    | succ k => change bit (label i k) = 1 ∨ bit (label i k) = -1; unfold bit; split <;> simp
  have pair (i j k : B) (hij : i ≠ j) (y z : ℝ) (hy : |z| ≤ |y|) :
      ∃ l, 1 ≤ |(a l).val i + y*(a l).val j + z*(a l).val k| := by
    rcases le_total 0 y with h|h
    · exact ⟨0,align (sg _ _) (sg _ _) (.inl ⟨h,rfl⟩) hy⟩
    obtain ⟨l,hl⟩ := Function.ne_iff.mp (label.injective.ne hij)
    refine ⟨l.succ,align (sg _ _) (sg _ _) (.inr ⟨h,?_⟩) hy⟩
    change bit (label j l) = -bit (label i l)
    cases hi : label i l <;> cases hj : label j l <;> simp_all only [bit,ne_eq,not_true_eq_false,
      Bool.false_eq_true,if_false,if_true,neg_neg]
  refine ⟨a,sg,fun r hr i j k hij hik _ y z _ _ => ?_⟩
  rcases le_total |z| |y| with h|h
  · obtain ⟨l,hl⟩ := pair i j k hij y z h; exact ⟨l,hr.trans_le hl⟩
  · obtain ⟨l,hl⟩ := pair i k j hik z y h; exact ⟨l,by rw [add_right_comm]; exact hr.trans_le hl⟩

variable [Fintype B] [Fintype D] {obs : (B → Vec D) → C} {bad : (B → Vec D) → Prop}

theorem Signed.can (h : Signed obs bad p η) : Can obs bad 1 0 p η := by
  obtain ⟨d,_,hc,hb⟩ := h
  refine ⟨fun _ => d,fun _ => hc,fun X hx ho J hj hz => ?_⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  exact hb X hx ho (hz i hi)

omit [Fintype B] [Fintype D] in
private theorem frozen_sign (d : Plan B D p) (hd : d.uses Sign) (l : Fin p) :
    Sign (d.frozen l) ∨ (d.frozen l).val = 0 := by
  induction d with
  | done => right; rfl
  | ask a k ih =>
    cases l using Fin.cases with
    | zero => left; exact hd.1
    | succ l => exact ih 0 (hd.2 0) l

/-- Count both orientations of each column. Early exits get common +1 rows
for counting; those rows vanish in the actual frozen transcript. -/
theorem sign_lower (hn : 2 ≤ Fintype.card B) (H : Shell obs bad 3 ρ) (he : 0 ≤ η) (hc : Signed obs bad p η) :
    Fintype.card B * 2 ≤ 2^p := by
  classical
  obtain ⟨d,hd,hc,hb⟩ := hc
  let a l := (d.frozen l).val
  let code (x : B × Bool) (l : Fin p) : Bool := decide (0 < bit x.2 * (if a l x.1 = -1 then -1 else 1))
  have inj : Function.Injective code := by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    by_cases hij : i = j
    · subst j
      by_cases hp : p = 0
      · have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp hn
        obtain ⟨j,hj⟩ := exists_ne i
        obtain ⟨X,hx,ho,_⟩ := H.pair j i hj 0 (by norm_num)
        exact (hb X hx ho (d.zeroPath he hc X (fun l => by have := l.isLt; omega))).elim
      have e := congrFun eq ⟨0,by omega⟩
      cases b <;> cases c <;> simp [code,bit] at e ⊢ <;> split at e <;> norm_num at e
    · let k := bit b * bit c
      obtain ⟨X,hx,ho,hm⟩ := H.pair i j hij k (by cases b <;> cases c <;> norm_num [k,bit])
      exfalso
      apply hb X hx ho (d.zeroPath he hc X ?_)
      intro l
      have e := congrFun eq l
      have ha : a l i = k*a l j := by
        rcases frozen_sign d hd l with h|h
        · change Sign (d.frozen l) at h
          have hi : a l i = 1 ∨ a l i = -1 := h i
          have hj : a l j = 1 ∨ a l j = -1 := h j
          rcases hi with hi|hi <;> rcases hj with hj|hj <;> cases b <;> cases c <;>
            simp [code,k,bit,hi,hj,show (1:ℝ) ≠ -1 by norm_num] at e ⊢ <;> norm_num at e
        · simp [a,h]
      rw [hm,show (d.frozen l).val i = k*(d.frozen l).val j from ha,sub_self,abs_zero,zero_mul]
      exact he
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj

theorem sign_upper (hn : 3 ≤ Fintype.card B) (H : Shell obs bad 3 ρ) (he : 0 ≤ η)
    (hs : 2*η < ρ) (hc : Fintype.card B ≤ 2^n) : Signed obs bad (n+1) η := by
  obtain ⟨label⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card B ≤ Fintype.card (Fin n → Bool) by simpa [Fintype.card_fun])
  obtain ⟨a,sg,ht⟩ := sign_design label
  obtain ⟨d,hd,hc,hb⟩ := threshold (η := η) (D := D) Sign a sg
  refine ⟨d,hd,hc,fun X hx ho h => ?_⟩
  have hr : 2*η/ρ < 1 := (div_lt_one H.positive).mpr hs
  obtain ⟨l,hl⟩ := (ht _ hr).detect hn H.positive (div_mul_cancel₀ _ H.positive.ne').symm.le
    (div_nonneg (by positivity) H.positive.le) X (H.large X hx ho).1 (H.large X hx ho).2
  exact hl.not_ge (hb X h l)

end
end WhiteBox.Robust

namespace WhiteBox.Example
open Robust

theorem sign_optimal {η : ℝ} (he : 0 ≤ η) (hs : η < 1/32) :
    Signed demo.report demo.Bad 17 η ∧ ∀ p, Signed demo.report demo.Bad p η → 17 ≤ p := by
  have hn : Fintype.card demo.Branch = 58653 := shape.2.2.2
  refine ⟨sign_upper (n := 16) (by rw [hn]; decide) demo_shell he (by linarith)
    (by rw [hn]; decide),fun p h => ?_⟩
  have h' := sign_lower (by rw [hn]; decide) demo_shell he h
  rw [hn] at h'
  by_contra! hp
  have : (58653:ℕ) * 2 ≤ 2^16 := h'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  norm_num at this

theorem finite_bracket : Can demo.report demo.Bad 1 0 17 (1/1112) ∧
    ∀ p, Can demo.report demo.Bad 1 0 p (1/1112) → 4 ≤ p := by
  refine ⟨(sign_optimal (by norm_num) (by norm_num : (1:ℝ)/1112 < 1/32)).1.can,fun p h => ?_⟩
  by_contra! hp
  exact three_mask_failure (by norm_num) (by omega) h

end WhiteBox.Example
