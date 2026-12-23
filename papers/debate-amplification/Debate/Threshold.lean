import Debate.Faults

/-! # Sharp service, rejection and referral costs at indistinguishability -/
noncomputable section
namespace Debate.Block
open Real Set Arena
variable {W : Type}

/-- At unit overlap an adversary can match the public bit and preserve
unit overlap on every positive-probability continuation. -/
lemma matched (I J : Band) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (h : I.overlap J a b = 1) :
    ∃ p ∈ I.allows, p ∈ J.allows ∧ (0 < p → a = 1) ∧ (p < 1 → b = 1) := by
  obtain ⟨p,hp,q,hq,e⟩ := I.overlap_witness J a b
  have h₁ := I.bounds hp
  have h₂ := J.bounds hq
  have he := le_antisymm (cross_one h₁ h₂) (h.symm.trans_le (e.trans_le (cross_mono p q ha.2 hb.2)))
  have hg := Band.cross_gap h₁ h₂
  rw [he] at hg
  have hd : p = q := by
    nlinarith [sq_nonneg (√p * √(1-p) - √q * √(1-q))]
  subst q
  rw [e,cross_same _ _ _ h₁,avg] at h
  refine ⟨p,hp,hq,fun ht => ?_,fun ht => ?_⟩
  · apply le_antisymm ha.2
    apply (mul_le_mul_iff_right₀ ht).mp
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁.2) (sub_nonneg.mpr hb.2)]
  · apply le_antisymm hb.2
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr ht)).mp
    nlinarith [mul_nonneg h₁.1 (sub_nonneg.mpr ha.2)]

/-- Sum-of-risks lower bound with exact constant, for arbitrary terminal games. -/
theorem collision (T : Block W) {x y : W} (ht : T.fog x y = 1) {g : Arena W} {c : ℝ}
    (h : ∀ s : Plan g, c ≤ risk s x + risk s y) (s : Plan (T.thenPlay g)) :
    c ≤ risk s x + risk s y := by
  induction T with
  | exit => exact h s
  | choose l r ih jh =>
    rw [fog,min_eq_iff] at ht
    have h₁ : l.fog x y = 1 := le_antisymm (l.fog_bounds x y).2 (by rcases ht with h|h <;> linarith)
    have h₂ : r.fog x y = 1 := le_antisymm (r.fog_bounds x y).2 (by rcases ht with h|h <;> linarith)
    revert s; rw [thenPlay]; intro s
    cases s with | mix p u v =>
    have hh := avg_mono p.2 (ih h₁ u) (jh h₂ v)
    rw [avg_same] at hh
    rw [risk,risk]
    exact hh.trans_eq (by unfold avg; ring)
  | read I l r ih jh =>
    obtain ⟨p,hp,hq,h₁,h₂⟩ := matched (I x) (I y) (l.fog_bounds x y) (r.fog_bounds x y) ht
    revert s; rw [thenPlay]; intro s
    cases s with | follow u v =>
    have hb := (I x).bounds hp
    have hl : p*c ≤ p*(risk u x + risk u y) := by
      rcases eq_or_lt_of_le hb.1 with he | he
      · rw [← he]; simp
      exact mul_le_mul_of_nonneg_left (ih (h₁ he) u) hb.1
    have hr : (1-p)*c ≤ (1-p)*(risk v x + risk v y) := by
      rcases eq_or_lt_of_le hb.2 with he | he
      · rw [he]; simp
      exact mul_le_mul_of_nonneg_left (jh (h₂ he) v) (sub_nonneg.mpr hb.2)
    rw [risk,risk]
    refine le_trans ?_ (add_le_add ((I x).le_worst hp _ _) ((I y).le_worst hq _ _))
    unfold avg; linarith

lemma verdict_sum {truth : W → Bool} {x y : W} (hx : truth x = true) (hy : truth y = false)
    (s : Plan (Arena.decide truth)) : risk s x + risk s y = 1 := by
  revert s; rw [Arena.decide]; intro s
  cases s with | mix p u v =>
  cases u; cases v
  simp [risk,avg,hx,hy,zero,one]

/-- A protocol honoring a false-rejection budget below 1/2 is strictly
beaten by a legal deceptive play on the indistinguishable false instance. -/
theorem strict_defeat (T : Block W) {truth : W → Bool} {x y : W} (hx : truth x = true)
    (hy : truth y = false) (ht : T.fog x y = 1) (s : Plan (T.thenPlay (Arena.decide truth)))
    {α : ℝ} (ha : α < 1/2) (h : ∀ u : Play x _, loss x s u ≤ α) :
    ∃ v : Play y _, 1/2 < loss y s v ∧ 1-α ≤ loss y s v := by
  obtain ⟨u,hu⟩ := worst_play x s
  obtain ⟨v,hv⟩ := worst_play y s
  have hh := T.collision ht (fun z => (verdict_sum hx hy z).ge) s
  exact ⟨v,by linarith [h u],by linarith [h u]⟩

/-- The exact feasible error rectangle at collision. -/
theorem error_rectangle (T : Block W) {truth : W → Bool} {x y : W} (hx : truth x = true)
    (hy : truth y = false) (ht : T.fog x y = 1) (α β : Coin) :
    (T.thenPlay (Arena.decide truth)).Meets (fun w => if truth w then α.val else β.val) ↔
    1 ≤ α.val + β.val := by
  rw [meets_iff]
  constructor
  · rintro ⟨s,hs⟩
    have hh := (T.collision ht (fun z => (verdict_sum hx hy z).ge) s).trans (add_le_add (hs x) (hs y))
    simpa [hx,hy] using hh
  · intro he
    let z : Plan (Arena.decide truth) := .mix β .done .done
    obtain ⟨s,hs⟩ := T.ignore z
    refine ⟨s,fun w => ?_⟩
    rw [hs]
    change avg β (if truth w then zero else one : Coin) (if truth w then one else zero : Coin) ≤ _
    cases hw : truth w <;> simp [hw,zero,one,avg]; linarith

lemma review_sum {truth : W → Bool} {x y : W} (hx : truth x = true) (hy : truth y = false)
    (charge : W → Coin) (s : Plan (review truth charge)) :
    min 1 ((charge x).val + (charge y).val) ≤ risk s x + risk s y := by
  revert s; rw [review]; intro s
  cases s with | mix p u v =>
  cases v
  have h := avg_mono p.2 (min_le_left (1:ℝ) ((charge x).val+(charge y).val))
    (min_le_right (1:ℝ) ((charge x).val+(charge y).val))
  rw [avg_same] at h
  rw [risk,risk,risk,risk]
  exact h.trans_eq (by unfold avg; linarith [congrArg (fun a => p.val * a) (verdict_sum hx hy u)])

/-- With equal referral cost, the uninformed optimum is the cheaper of a
fair coin and referral. The formula charges referral even on true claims. -/
theorem referral_iff (T : Block W) {truth : W → Bool} {x y : W} (hx : truth x = true)
    (hy : truth y = false) (ht : T.fog x y = 1) (c : Coin) (δ : ℝ) :
    (T.thenPlay (review truth (fun _ => c))).Meets (fun _ => δ) ↔ min (1/2) c.val ≤ δ := by
  rw [meets_iff]
  constructor
  · rintro ⟨s,hs⟩
    have hh := (T.collision ht (review_sum hx hy (fun _ => c)) s).trans (add_le_add (hs x) (hs y))
    change min (1:ℝ) (c.val+c.val) ≤ δ+δ at hh
    rw [min_le_iff] at hh ⊢
    rcases hh with h | h
    · left; linarith
    · right; linarith
  · intro hd
    let toss : Plan (Arena.decide truth) := .mix half .done .done
    have toss_eq (w : W) : risk toss w = 1/2 := by
      change avg half (if truth w then zero else one : Coin) (if truth w then one else zero : Coin) = _
      cases h : truth w <;> norm_num [half,zero,one,avg]
    suffices ∃ z : Plan (review truth (fun _ => c)), ∀ w, risk z w ≤ δ by
      obtain ⟨z,hz⟩ := this
      obtain ⟨s,hs⟩ := T.ignore z
      exact ⟨s,fun w => by rw [hs]; exact hz w⟩
    rw [review]
    rcases min_le_iff.mp hd with h | h
    · exact ⟨.mix one toss .done,fun w => by simpa [risk,one,avg,toss_eq] using h⟩
    · exact ⟨.mix zero toss .done,fun w => by simpa [risk,zero,avg] using h⟩

lemma stationary_fog (T : Block W) (x y : W) (n : ℕ) :
    (series (fun _ => T) 0 n).fog x y = (T.fog x y)^n := by simp [fog_series]

/-- Reusable claims, including one-sided certificates and exact leaf oracles. -/
theorem stationary_iff [Fintype W] (T : Block W) (truth : W → Bool) :
    Amplifies (fun _ => T) truth ↔ ∀ x y, truth x = true → truth y = false → T.fog x y < 1 := by
  constructor
  · intro h x y hx hy
    by_contra! hbad
    obtain ⟨n,hn⟩ := h (1/4) (by norm_num)
    have he : (series (fun _ => T) 0 n).fog x y = 1 := by
      rw [stationary_fog,le_antisymm (T.fog_bounds x y).2 hbad,one_pow]
    obtain ⟨s,hs⟩ := (meets_iff _ _).mp hn
    have hh := (collision _ he (fun z => (verdict_sum hx hy z).ge) s).trans (add_le_add (hs x) (hs y))
    norm_num at hh
  · intro h
    refine amplification_iff.mpr ⟨0,show Rich _ _ Set.univ from ?_⟩
    intro x _ y _ hx hy C
    have hp := sub_pos.mpr (h x y hx hy)
    obtain ⟨n,hn⟩ := exists_nat_gt (C / (1-T.fog x y))
    exact ⟨n,by simpa only [energy,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      (div_lt_iff₀ hp).mp hn⟩

end Debate.Block
