import Pure.ObjectivePacking
import Pure.ObjectiveDensity

/-! Four consecutive packed parameters control the middle gap. Summing the
weighted inequality gives the local density 3/(8M) where M=max(t,1−t). -/
namespace ObjectiveTransport.Envelope
open Margin
noncomputable section
variable {X : Type} (f : X → Row) {a b c d e m : ℝ}

theorem four (he : 0 < e) (lo : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (hi : d ≤ 1)
    (h : Peaks f b c e) (p : apart f a b) (q : apart f b c) (r : apart f c d)
    (hm : ∀ x ∈ Set.Icc b c, m ≤ M x) : 32*e*m ≤ d-a+9*(c-b) := by
  have test (x : ℝ) (hx : x ∈ Set.Icc b c) :
      (16*e*m ≤ 8*x + d - 9*b ∧ b < x) ∨ (16*e*m ≤ 9*c - 8*x - a ∧ x < c) := by
    obtain ⟨i,hp⟩ := h x hx
    have e' := mul_le_mul_of_nonneg_left (hm x hx) (mul_pos (by norm_num : (0:ℝ)<16) he).le
    have miss : ¬ (f i).hit b ∧ ¬ (f i).hit d ∨ ¬ (f i).hit a ∧ ¬ (f i).hit c := by
      by_cases hb : (f i).hit b
      · exact .inr ⟨fun ha => p i ⟨ha,hb⟩,fun hc => q i ⟨hb,hc⟩⟩
      by_cases hd : (f i).hit d
      · by_cases ha : (f i).hit a
        · have hn := hb; unfold Row.hit at hn; push Not at hn
          obtain ⟨k,bad⟩ := hn
          have l := ha k; have u := hd k; unfold pred at bad l u
          rcases le_total ((f i).ends k).1 ((f i).ends k).2 with s|s <;> exfalso <;> nlinarith
        exact .inr ⟨ha,fun hc => r i ⟨hc,hd⟩⟩
      exact .inl ⟨hb,hd⟩
    rcases miss with ⟨hb,hd⟩|⟨ha,hc⟩
    · have g := necessary (lo.trans ab) hx.1 (hx.2.trans cd) hi hp hb hd
      exact .inl ⟨by linarith [(tangent he g).1],by linarith [g.1]⟩
    · have g := necessary lo (ab.trans hx.1) hx.2 (cd.trans hi) hp ha hc
      exact .inr ⟨by linarith [(tangent he g).2],by linarith [g.2.1]⟩
  let x := (9*c+9*b-d-a)/16
  rcases lt_or_ge x b with l|l
  · rcases test b ⟨le_rfl,bc⟩ with t|t <;> unfold x at l <;> linarith
  rcases lt_or_ge c x with u|u
  · rcases test c ⟨bc,le_rfl⟩ with t|t <;> unfold x at u <;> linarith
  rcases test x ⟨l,u⟩ with t|t <;> unfold x at t <;> linarith

theorem potential [Fintype X] (he : 0 < e) (ab : a ≤ b) (h : Peaks f a b e)
    (P : ℝ → ℝ) (mono : Monotone P)
    (step : ∀ w x y z, a ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ b → apart f w x → apart f x y →
      apart f y z → 12*e ≤ P z-P w + 9*(P y-P x)) :
    Covered f a b (⌊(P b-P a)/e⌋₊+3) := by
  let n := ⌊(P b-P a)/e⌋₊+1
  by_contra no
  obtain ⟨p,p0,pn,pstep⟩ := packing f he (n+2) ab h no
  have lower (i : ℕ) (i' : i ≤ n+2) : a ≤ p i := by
    induction i with
    | zero => exact p0.ge
    | succ i ih => exact (ih (by omega)).trans (pstep i (by omega)).1.le
  have upper (i : ℕ) (i' : i ≤ n+2) : p i ≤ b := by
    induction i' using Nat.decreasingInduction with
    | self => exact pn
    | of_succ i hi ih => exact (pstep i hi).1.le.trans ih
  let V i := P (p i) + 10*P (p (i+1)) + P (p (i+2))
  have growth (i : ℕ) (i' : i ≤ n) : i*(12*e) ≤ V i - V 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨s,t⟩ := pstep i (by omega)
      obtain ⟨u,v⟩ := pstep (i+1) (by omega)
      obtain ⟨w,z⟩ := pstep (i+2) (by omega)
      have g := step _ _ _ _ (lower i (by omega)) s.le u.le w.le (upper (i+3) (by omega)) t v z
      rw [Nat.cast_succ]; specialize ih (by omega); unfold V at *; linarith
  have hn : (P b-P a)/e < n := by unfold n; push_cast; exact Nat.lt_floor_add_one _
  rw [div_lt_iff₀ he] at hn
  have le := growth n le_rfl
  unfold V at le
  linarith [mono (upper n (by omega)),mono (upper (n+1) (by omega)),mono pn,
    mono (lower 1 (by omega)),mono (lower 2 (by omega)),mono (lower 0 (by omega))]

theorem pair (ab : a ≤ b) (h : Peaks f a b e) (p : apart f a b) : 2*e ≤ b-a := by
  obtain ⟨i,peak⟩ := h ((a+b)/2) ⟨by linarith,by linarith⟩
  by_contra! bad
  apply p i
  have good (x : ℝ) (hx : |(a+b)/2-x| < e) : (f i).hit x := by
    intro j
    obtain ⟨⟨u,v⟩,l,r⟩ := (f i).valid j
    have s : |((f i).ends j).1-((f i).ends j).2| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
    have le := (abs_sub_le_iff.mp (show |pred ((f i).ends j) ((a+b)/2)-pred ((f i).ends j) x| ≤ _ from
      le_of_eq (congrArg abs (show _ = ((a+b)/2-x)*(((f i).ends j).1-((f i).ends j).2) by unfold pred; ring)))).1
    rw [abs_mul] at le
    linarith [le.trans (mul_le_of_le_one_right (abs_nonneg _) s),peak j]
  exact ⟨good _ (abs_lt.mpr ⟨by linarith,by linarith⟩),good _ (abs_lt.mpr ⟨by linarith,by linarith⟩)⟩

theorem upper [Fintype X] (he : 0 < e) (h : Peaks f 0 1 e) :
    Covered f 0 1 (⌊(coefficient + 32*e)/e⌋₊+3) := by
  let P (x) := F x + 32*e*x
  have mono : Monotone P := fun _ _ le => add_le_add (F_mono le) (mul_le_mul_of_nonneg_left le (by positivity))
  rw [show coefficient + 32*e = P 1-P 0 by simp [P,F_one]]
  apply potential f he zero_le_one h P mono
  intro a b c d lo ab bc cd hi p q r
  have sub {x y} (l : 0 ≤ x) (u : y ≤ 1) : Peaks f x y e := fun t ht => h t ⟨l.trans ht.1,ht.2.trans u⟩
  have central := sub (lo.trans ab) (cd.trans hi)
  let D := d-a
  let m := K a+D
  have ad := ab.trans (bc.trans cd)
  have mpos : 3/4 ≤ m := le_add_of_le_of_nonneg (K_low a) (sub_nonneg.mpr ad)
  have cap (x) (hx : x ∈ Set.Icc a d) : K x ≤ m := by
    unfold m D; linarith [hx.2,(abs_sub_le_iff.mp (K_lip x a)).1,abs_of_nonneg (sub_nonneg.mpr hx.1)]
  have w : 32*e*(K a-D) ≤ d-a+9*(c-b) := by
    rcases le_or_gt (K a-D) (3/4) with small|big
    · have s := pair f ab (sub lo (bc.trans (cd.trans hi))) p
      have t := pair f bc central q
      have u := pair f cd (sub (lo.trans (ab.trans bc)) hi) r
      linarith [mul_le_mul_of_nonneg_left small he.le]
    apply four f he lo ab bc cd hi central p q r
    intro x hx
    have l : K a-D ≤ K x := by
      unfold D; linarith [(abs_sub_le_iff.mp (K_lip x a)).2,abs_of_nonneg (sub_nonneg.mpr (ab.trans hx.1)),hx.2,cd]
    exact le_of_not_gt fun gt => (max_lt big gt).not_ge l
  have B := F_lower bc (fun x hx => cap x ⟨ab.trans hx.1,hx.2.trans cd⟩)
  have A := F_lower ad cap
  have extra : 24*e*D ≤ 32*e*(d-a+9*(c-b))*m := by
    have larger : D ≤ d-a+9*(c-b) := by unfold D; linarith
    nlinarith [mul_le_mul_of_nonneg_left mpos (show 0 ≤ e*(d-a+9*(c-b)) from mul_nonneg he.le
      ((sub_nonneg.mpr ad).trans larger)),mul_le_mul_of_nonneg_left larger he.le]
  apply le_of_mul_le_mul_right _ (show 0 < m by linarith)
  unfold P; rw [show 12*e*m = 12*e*(K a-D)+24*e*D by unfold m; ring]; linarith

#print axioms four
#print axioms upper
end
end ObjectiveTransport.Envelope
