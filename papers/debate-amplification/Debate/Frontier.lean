import Debate.Energy

/-!
# The amplification boundary, including one-time perfect tests

Positive pairwise overlap gives a series test. When some experiments can
eliminate hypotheses exactly, different pairs can compete for a single
opportunity. A finite public support game resolves precisely that conflict.
-/
noncomputable section
namespace Debate.Block
open Real Filter Arena
variable {W : Type}

def yesSet (A : Set W) (I : W → Band) : Set W := {w | w ∈ A ∧ 0 < (I w).hi}
def noSet (A : Set W) (I : W → Band) : Set W := {w | w ∈ A ∧ (I w).lo < 1}

/-- A finite AND/OR search using possible replies, ignoring their probability. -/
def Cut (P : Set W → Prop) : Block W → Set W → Prop
  | .exit, A => P A
  | .choose l r, A => Cut P l A ∨ Cut P r A
  | .read I l r, A => Cut P l (yesSet A I) ∧ Cut P r (noSet A I)

lemma cut_mono {P Q : Set W → Prop} (h : ∀ A, P A → Q A) (T : Block W) (A : Set W) :
    T.Cut P A → T.Cut Q A := by
  induction T generalizing A with
  | exit => exact h A
  | choose _ _ ih jh => exact Or.imp (ih A) (jh A)
  | read _ _ _ ih jh => exact And.imp (ih _) (jh _)

lemma on_mono {A : Set W} {g : Arena W} {a b : ℝ} (h : On A g a) (he : a ≤ b) : On A g b := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,fun w hw u => (hs w hw u).trans he⟩

lemma on_choose {A : Set W} {l r : Arena W} {δ : ℝ} (h : On A l δ ∨ On A r δ) :
    On A (.pick l r) δ := by
  simp only [on_iff] at *
  rcases h with ⟨s,hs⟩ | ⟨s,hs⟩
  · exact ⟨.mix one s r.defaultPlan,fun w hw => by simpa [risk,one,avg] using hs w hw⟩
  · exact ⟨.mix zero l.defaultPlan s,fun w hw => by simpa [risk,zero,avg] using hs w hw⟩

lemma on_read {A : Set W} {l r : Arena W} {I : W → Band} {b : Vec W}
    (h : OnBudget (yesSet A I) l b) (k : OnBudget (noSet A I) r b) : OnBudget A (.hear I l r) b := by
  rw [on_budget] at *
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  refine ⟨.follow s t,fun w hw => ?_⟩
  obtain ⟨p,hp,e⟩ := (I w).attains (risk s w) (risk t w)
  have hb := (I w).bounds hp
  rw [risk, ← e]
  have h₁ : p * risk s w ≤ p * b w := by
    rcases eq_or_lt_of_le hb.1 with he | he
    · rw [← he]; simp
    exact mul_le_mul_of_nonneg_left (hs w ⟨hw,he.trans_le hp.2⟩) hb.1
  have h₂ : (1-p) * risk t w ≤ (1-p) * b w := by
    rcases eq_or_lt_of_le hb.2 with he | he
    · rw [he]; simp
    exact mul_le_mul_of_nonneg_left (ht w ⟨hw,hp.1.trans_lt he⟩) (sub_nonneg.mpr hb.2)
  exact (add_le_add h₁ h₂).trans_eq (avg_same p (b w))

lemma cut_upper {P : Set W → Prop} {T : Block W} {A : Set W} (h : T.Cut P A)
    (g : ℕ → Arena W) (δ : ℝ) (hp : ∀ D, P D → ∀ᶠ n in atTop, On D (g n) δ) :
    ∀ᶠ n in atTop, On A (T.thenPlay (g n)) δ := by
  induction T generalizing A with
  | exit => exact hp A h
  | choose l r ih jh =>
    rcases h with hl | hr
    · exact (ih hl).mono fun _ hs => on_choose (Or.inl hs)
    · exact (jh hr).mono fun _ hs => on_choose (Or.inr hs)
  | read I l r ih jh =>
    filter_upwards [ih h.1,jh h.2] with _ hl hr
    exact on_read hl hr

/-- More available interactions cannot hurt: the verifier can ignore them. -/
lemma ignore (T : Block W) {g : Arena W} (s : Plan g) :
    ∃ u : Plan (T.thenPlay g), risk u = risk s := by
  induction T with
  | exit => exact ⟨s,rfl⟩
  | choose _ _ ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    rw [thenPlay]
    exact ⟨.mix half u v,by funext w; rw [risk,hu,hv,avg_same]⟩
  | read I _ _ ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    rw [thenPlay]
    exact ⟨.follow u v, by funext w; simp [risk,hu,hv,Band.worst]⟩

lemma replace (T : Block W) {g k : Arena W} (h : ∀ s : Plan g, ∃ u : Plan k, risk u = risk s)
    (s : Plan (T.thenPlay g)) : ∃ u : Plan (T.thenPlay k), risk u = risk s := by
  induction T with
  | exit => exact h s
  | choose _ _ ih jh =>
    revert s
    rw [thenPlay,thenPlay]
    intro s
    cases s with | mix p x y =>
    obtain ⟨u,hu⟩ := ih x
    obtain ⟨v,hv⟩ := jh y
    refine ⟨.mix p u v,?_⟩
    funext w
    exact congrArg₂ (avg p) (congrFun hu w) (congrFun hv w)
  | read I _ _ ih jh =>
    revert s
    rw [thenPlay,thenPlay]
    intro s
    cases s with | follow x y =>
    obtain ⟨u,hu⟩ := ih x
    obtain ⟨v,hv⟩ := jh y
    refine ⟨.follow u v,?_⟩
    funext w
    exact congrArg₂ (I w).worst (congrFun hu w) (congrFun hv w)

/-- Amplification concerns one common finite-horizon plan per target error. -/
def Amplifies (B : ℕ → Block W) (truth : W → Bool) : Prop := ∀ δ : ℝ, 0 < δ →
  ∃ n : ℕ, ((series B 0 n).thenPlay (Arena.decide truth)).Meets (fun _ => δ)

def Rich (B : ℕ → Block W) (truth : W → Bool) (A : Set W) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, truth x = true → truth y = false → Infinite B x y

variable {B : ℕ → Block W} {truth : W → Bool}

lemma pad (h : Amplifies B truth) (t : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, On Set.univ ((series B 0 t).thenPlay
      ((series B t n).thenPlay (Arena.decide truth))) δ := by
  obtain ⟨n,hn⟩ := h δ hd
  obtain ⟨s,hs⟩ := (meets_iff _ _).mp hn
  obtain ⟨u,hu⟩ := (series B 0 n).replace (ignore (series B (0+n) t)) s
  have he : On Set.univ ((series B 0 (n+t)).thenPlay (Arena.decide truth)) δ := by
    rw [series_add,on_iff]
    exact ⟨u,fun w _ => by rw [hu]; exact hs w⟩
  rw [add_comm n t,series_add,zero_add] at he
  exact ⟨n,he⟩

variable [Fintype W]

private lemma floor_pos (f : W → ℝ) : ∃ b : ℝ, 0 < b ∧ ∀ w, 0 < f w → b ≤ f w := by
  classical
  suffices ∀ S : Finset W, ∃ b : ℝ, 0 < b ∧ ∀ w ∈ S, 0 < f w → b ≤ f w by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨b,hb,h⟩ := ih
    by_cases hx : 0 < f x
    · refine ⟨min b (f x), lt_min hb hx, fun w hw hp => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h w hw hp)
    · refine ⟨b,hb,fun w hw hp => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact (hx hp).elim
      · exact h w hw hp

/-- An error small enough on a finite prefix forces a deterministic support
strategy there. Public randomization cannot hide every continuation. -/
theorem cut_lower (T : Block W) (A : Set W) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : Arena W, On A (T.thenPlay g) ε → T.Cut (fun D => On D g δ) A := by
  induction T generalizing A with
  | exit => exact ⟨δ,hd,fun _ h => h⟩
  | choose l r ih jh =>
    obtain ⟨a,ha,hl⟩ := ih A
    obtain ⟨b,hb,hr⟩ := jh A
    refine ⟨min a b / 2,by positivity,fun g h => ?_⟩
    rw [thenPlay,on_iff] at h
    obtain ⟨s,hs⟩ := h
    rw [Cut]
    cases s with | mix p u v =>
    rcases le_total (1/2:ℝ) p.val with he | he
    · refine Or.inl (hl g ((on_iff _ _ _).mpr ⟨u,fun w hw => ?_⟩))
      have hw' := hs w hw
      rw [risk,avg] at hw'
      nlinarith [min_le_left a b, mul_nonneg (sub_nonneg.mpr p.2.2) (risk_bounds v w).1,
        mul_nonneg (sub_nonneg.mpr he) (risk_bounds u w).1]
    · refine Or.inr (hr g ((on_iff _ _ _).mpr ⟨v,fun w hw => ?_⟩))
      have hw' := hs w hw
      rw [risk,avg] at hw'
      nlinarith [min_le_right a b, mul_nonneg p.2.1 (risk_bounds u w).1,
        mul_nonneg (sub_nonneg.mpr he) (risk_bounds v w).1]
  | read I l r ih jh =>
    obtain ⟨a,ha,hl⟩ := ih (yesSet A I)
    obtain ⟨b,hb,hr⟩ := jh (noSet A I)
    obtain ⟨p,hp,hp'⟩ := floor_pos (fun w => (I w).hi)
    obtain ⟨q,hq,hq'⟩ := floor_pos (fun w => 1-(I w).lo)
    refine ⟨min (p*a) (q*b),by positivity,fun g h => ?_⟩
    rw [thenPlay,on_iff] at h
    obtain ⟨s,hs⟩ := h
    rw [Cut]
    cases s with | follow u v =>
    constructor
    · refine hl g ((on_iff _ _ _).mpr ⟨u,fun w hw => ?_⟩)
      have hw' := ((I w).le_worst (I w).high (risk u w) (risk v w)).trans (hs w hw.1)
      apply (mul_le_mul_iff_right₀ hp).mp
      exact (mul_le_mul_of_nonneg_right (hp' w hw.2) (risk_bounds u w).1).trans
        ((le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (I w).right) (risk_bounds v w).1)).trans
          (hw'.trans (min_le_left _ _)))
    · refine hr g ((on_iff _ _ _).mpr ⟨v,fun w hw => ?_⟩)
      have hw' := ((I w).le_worst (I w).low (risk u w) (risk v w)).trans (hs w hw.1)
      apply (mul_le_mul_iff_right₀ hq).mp
      exact (mul_le_mul_of_nonneg_right (hq' w (sub_pos.mpr hw.2)) (risk_bounds v w).1).trans
        ((le_add_of_nonneg_left (mul_nonneg (I w).left (risk_bounds u w).1)).trans
          (hw'.trans (min_le_right _ _)))

/-- Sharp unrestricted criterion, including perfect tests and conflicts
between different pairs' unique opportunities to get one. -/
theorem amplification_iff : Amplifies B truth ↔
    ∃ t : ℕ, (series B 0 t).Cut (Rich B truth) Set.univ := by
  constructor
  · intro h
    have ht : ∀ᶠ t in atTop, ∀ x y : W, ¬ Infinite B x y →
        ∀ n, 1/2 ≤ (series B t n).fog x y := by
      apply eventually_all.mpr; intro x
      apply eventually_all.mpr; intro y
      by_cases he : Infinite B x y
      · exact Eventually.of_forall fun _ h' => (h' he).elim
      · exact (finite_tail B he).mono fun _ hh _ => hh
    obtain ⟨t,ht⟩ := ht.exists
    obtain ⟨ε,he,hcut⟩ := cut_lower (series B 0 t) Set.univ (show (0:ℝ) < 1/64 by norm_num)
    obtain ⟨n,hn⟩ := pad h t he
    refine ⟨t,cut_mono ?_ _ _ (hcut _ hn)⟩
    intro A ha x hx y hy h₁ h₂
    by_contra hbad
    obtain ⟨s,hs⟩ := (on_iff _ _ _).mp ha
    have hl := (series B t n).propagate zero_le_one (verdict_pair h₁ h₂) s
    rw [mul_one] at hl
    have hh := (ht x y hbad n).trans (hl.trans (add_le_add
      (sqrt_le_sqrt (hs x hx)) (sqrt_le_sqrt (hs y hy))))
    have hsq : √((1:ℝ)/64) ≤ 1/8 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  · rintro ⟨t,ht⟩ δ hd
    obtain ⟨n,hn⟩ := (cut_upper ht (fun n => (series B t n).thenPlay (Arena.decide truth))
      δ (fun D hr => growing B truth D t hr hd)).exists
    refine ⟨t+n,?_⟩
    rw [series_add,zero_add,← on_all]
    exact hn

/-- With positive overlap in every interaction, the exact criterion is
pairwise divergence; no restriction to identical rounds or stationary play. -/
theorem fallible_iff (hp : ∀ t x y, truth x = true → truth y = false → 0 < (B t).fog x y) :
    Amplifies B truth ↔ ∀ x y, truth x = true → truth y = false → Infinite B x y := by
  constructor
  · intro h x y hx hy
    by_contra hbad
    obtain ⟨t,ht⟩ := (finite_tail B hbad).exists
    let p := (series B 0 t).fog x y
    have hpos : 0 < p := by
      unfold p; rw [fog_series]
      exact Finset.prod_pos fun _ _ => hp _ _ _ hx hy
    obtain ⟨n,hn⟩ := pad h t (show 0 < p^2/64 by positivity)
    have hh : ((series B 0 (t+n)).thenPlay (Arena.decide truth)).Meets (fun _ => p^2/64) := by
      rw [series_add,zero_add,← on_all]; exact hn
    have hl := converse B truth hx hy hh
    rw [Finset.prod_range_add,← fog_series] at hl
    simp only [zero_add] at hl
    rw [← fog_series] at hl
    have hu : p/2 ≤ p * (series B t n).fog x y := by nlinarith [ht n]
    change (p * (series B t n).fog x y)^2 ≤ _ at hl
    nlinarith [pow_le_pow_left₀ (by positivity) hu 2]
  · intro h
    exact amplification_iff.mpr ⟨0, show Rich B truth Set.univ from fun x _ y _ => h x y⟩

end Debate.Block
