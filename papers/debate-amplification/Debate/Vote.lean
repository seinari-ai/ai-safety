import Debate.Threshold

/-!
# Finite noisy adjudication: the exact comparison experiment

An admissible experiment may choose its observation adaptively and spend
fewer than n calls. Free moves must allow a common law in the opposing
worlds; a charged move must allow some postprocessing of the reference bit.
These are local, independently checkable membership conditions on laws.
-/
noncomputable section
namespace Debate
open Arena Set Real

/-- Error conditional on the first hypothesis, with likelihood masses a,b.
The verdict at a tie is a fair coin. -/
def tie (a b : ℝ) : Coin := if a < b then one else if b < a then zero else half

def err (p : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a,b => (tie a b).val
  | n+1,a,b => avg p (err p n (a*p) (b*(1-p))) (err p n (a*(1-p)) (b*p))

def opt (p : ℝ) (n : ℕ) := err p n 1 1

def bayes (p : ℝ) (n : ℕ) (a b : ℝ) := a * err p n a b + b * err p n b a

lemma tie_flip (a b : ℝ) : 1 - (tie a b).val = (tie b a).val := by
  rcases lt_trichotomy a b with h | h | h
  · simp [tie,h,not_lt.mpr h.le,one,zero]
  · subst b; norm_num [tie,half]
  · simp [tie,h,not_lt.mpr h.le,one,zero]

lemma err_bounds {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (n : ℕ) (a b : ℝ) :
    err p n a b ∈ Icc (0:ℝ) 1 := by
  induction n generalizing a b with
  | zero => exact (tie a b).2
  | succ n ih => exact avg_bounds hp (ih _ _) (ih _ _)

lemma err_mono {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (n : ℕ) {a b c d : ℝ}
    (ha : a ≤ c) (hb : d ≤ b) : err p n c d ≤ err p n a b := by
  induction n generalizing a b c d with
  | zero =>
    simp only [err,tie]
    split_ifs <;> simp [zero,one,half] <;> linarith
  | succ n ih =>
    have hq := sub_nonneg.mpr hp.2
    rw [err,err]
    exact avg_mono hp (ih (mul_le_mul_of_nonneg_right ha hp.1) (mul_le_mul_of_nonneg_right hb hq))
      (ih (mul_le_mul_of_nonneg_right ha hq) (mul_le_mul_of_nonneg_right hb hp.1))

lemma bayes_zero (p a b : ℝ) : bayes p 0 a b = min a b := by
  rcases lt_trichotomy a b with h | h | h
  · simp [bayes,err,tie,h,not_lt.mpr h.le,one,zero,min_eq_left h.le]
  · subst b; simp [bayes,err,tie,half]; ring
  · simp [bayes,err,tie,h,not_lt.mpr h.le,one,zero,min_eq_right h.le]

lemma bayes_step (p a b : ℝ) (n : ℕ) : bayes p (n+1) a b =
    bayes p n (a*p) (b*(1-p)) + bayes p n (a*(1-p)) (b*p) := by
  simp only [bayes,err,avg]; ring

lemma bayes_le_min {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (n : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : bayes p n a b ≤ min a b := by
  induction n generalizing a b with
  | zero => rw [bayes_zero]
  | succ n ih =>
    have hq := sub_nonneg.mpr hp.2
    have h₁ := ih (mul_nonneg ha hp.1) (mul_nonneg hb hq)
    have h₂ := ih (mul_nonneg ha hq) (mul_nonneg hb hp.1)
    rw [bayes_step]
    exact le_min (by linarith [h₁.trans (min_le_left _ _), h₂.trans (min_le_left _ _)])
      (by linarith [h₁.trans (min_le_right _ _), h₂.trans (min_le_right _ _)])

/-- The lower-bound adversary is allowed to select the two conditional
laws independently. The postprocessing coins u,v are common to both worlds. -/
def Simulates (p : ℝ) (I J : Band) := ∃ u v : Coin,
  avg p u v ∈ I.allows ∧ avg (1-p) u v ∈ J.allows

def Common (I J : Band) := ∃ q ∈ I.allows, q ∈ J.allows

/-- At most n charged checks on every adaptive branch. `pay` is a
possibly randomized verdict with a two-sided cost of at least one. -/
inductive Limited {W : Type} (x y : W) (p : ℝ) : ℕ → Arena W → Prop where
  | verdict {n f} (h : 1 ≤ (f x : Coin).val + (f y : Coin).val) : Limited x y p n (.pay f)
  | coin {n l r} : Limited x y p n l → Limited x y p n r → Limited x y p n (.pick l r)
  | publicBit {n I l r} (h : Common (I x) (I y)) :
      Limited x y p n l → Limited x y p n r → Limited x y p n (.hear I l r)
  | check {n I l r} (h : Simulates p (I x) (I y)) :
      Limited x y p n l → Limited x y p n r → Limited x y p (n+1) (.hear I l r)

variable {W : Type} {x y : W} {p : ℝ} {n : ℕ} {g l r : Arena W}

/-- Honest speech and arbitrary counter-speech consume no noisy checks. -/
lemma Limited.speech {truth : W → Bool} (hx : truth x = true) (hy : truth y = false)
    (side : Bool) (honest : W → Bool) (hl : Limited x y p n l) (hr : Limited x y p n r) :
    Limited x y p n (statement truth side honest l r) := by
  apply Limited.publicBit _ hl hr
  cases side <;> simp only [hx,hy,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
  · exact ⟨_,(if honest y then one else zero).2,(Band.fixed _).low⟩
  · exact ⟨_,(Band.fixed _).low,(if honest x then one else zero).2⟩

lemma Limited.decision {truth : W → Bool} (hx : truth x = true) (hy : truth y = false) :
    Limited x y p n (Arena.decide truth) := by
  apply Limited.coin <;> apply Limited.verdict <;> simp [hx,hy,one,zero]

private lemma lower_average {a b L R L' R' c q : ℝ} (hq : q ∈ Icc (0:ℝ) 1)
    (hl : c ≤ a*L + b*L') (hr : c ≤ a*R + b*R') :
    c ≤ a * avg q L R + b * avg q L' R' := by
  have h := avg_mono hq hl hr
  rw [avg_same] at h
  exact h.trans_eq (by unfold avg; ring)

/-- Exact Bayes lower bound against arbitrary adaptive controllers, proved
without assuming that the adversary follows a fixed transcript. -/
theorem Limited.lower (h : Limited x y p n g) (hp : p ∈ Icc (0:ℝ) 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : Plan g) :
    bayes p n a b ≤ a * risk s x + b * risk s y := by
  induction h generalizing a b with
  | @verdict k f hf =>
    cases s
    have hm := le_min ha hb
    apply (bayes_le_min hp k ha hb).trans
    rw [risk,risk]
    calc
      _ ≤ min a b * ((f x).val+(f y).val) := by simpa using mul_le_mul_of_nonneg_left hf hm
      _ ≤ _ := by
        rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (f x).2.1)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (f y).2.1)
  | coin _ _ ih jh =>
    cases s with | mix q u v => exact lower_average q.2 (ih ha hb u) (jh ha hb v)
  | @publicBit _ I _ _ hc _ _ ih jh =>
    obtain ⟨q,hq,hq'⟩ := hc
    cases s with | follow u v =>
    exact (lower_average ((I x).bounds hq) (ih ha hb u) (jh ha hb v)).trans (add_le_add
      (mul_le_mul_of_nonneg_left ((I x).le_worst hq _ _) ha)
      (mul_le_mul_of_nonneg_left ((I y).le_worst hq' _ _) hb))
  | @check k I _ _ hc _ _ ih jh =>
    obtain ⟨u,v,hu,hv⟩ := hc
    cases s with | follow e f =>
    have hq := sub_nonneg.mpr hp.2
    have h₁ := lower_average u.2 (ih (mul_nonneg ha hp.1) (mul_nonneg hb hq) e)
      (jh (mul_nonneg ha hp.1) (mul_nonneg hb hq) f)
    have h₂ := lower_average v.2 (ih (mul_nonneg ha hq) (mul_nonneg hb hp.1) e)
      (jh (mul_nonneg ha hq) (mul_nonneg hb hp.1) f)
    rw [bayes_step]
    refine (add_le_add h₁ h₂).trans ?_
    refine le_trans (le_of_eq ?_) (add_le_add
      (mul_le_mul_of_nonneg_left ((I x).le_worst hu (risk e x) (risk f x)) ha)
      (mul_le_mul_of_nonneg_left ((I y).le_worst hv (risk e y) (risk f y)) hb))
    unfold avg; ring

theorem Limited.minimax (h : Limited x y p n g) (hp : p ∈ Icc (0:ℝ) 1)
    {δ : ℝ} (hs : g.Meets (fun _ => δ)) : opt p n ≤ δ := by
  obtain ⟨s,hs⟩ := (meets_iff _ _).mp hs
  have ht := h.lower hp zero_le_one zero_le_one s
  unfold bayes at ht
  unfold opt
  linarith [show risk s x ≤ δ from hs x,show risk s y ≤ δ from hs y]

/-- Closed exponential upper bound and the exact channel endpoints. -/
theorem opt_rate (hp : p ∈ Icc (0:ℝ) 1) (n : ℕ) :
    opt p n ≤ (2 * √p * √(1-p))^n / 2 := by
  have hq := sub_nonneg.mpr hp.2
  have gen (k : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      bayes p k a b ≤ (2 * √p * √(1-p))^k * (√a * √b) := by
    induction k generalizing a b with
    | zero =>
      rw [pow_zero,one_mul,bayes_zero,← sqrt_mul ha,le_sqrt (le_min ha hb) (mul_nonneg ha hb),pow_two]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ha hb) ha
    | succ k ih =>
      rw [bayes_step,pow_succ]
      refine (add_le_add (ih _ _ (mul_nonneg ha hp.1) (mul_nonneg hb hq))
        (ih _ _ (mul_nonneg ha hq) (mul_nonneg hb hp.1))).trans_eq ?_
      simp only [sqrt_mul ha,sqrt_mul hb]; ring
  have h := gen n 1 1 zero_le_one zero_le_one
  simp only [bayes,one_mul,sqrt_one,mul_one] at h
  unfold opt; linarith

lemma opt_small (p : Coin) (hp : 1/2 < p.val) {δ : ℝ} (hd : 0 < δ) : ∃ n, opt p n ≤ δ := by
  have hq := sub_nonneg.mpr p.2.2
  have hg : (2 * √p.val * √(1-p.val))^2 = 1 - (2*p.val-1)^2 := by
    rw [mul_pow,mul_pow,sq_sqrt p.2.1,sq_sqrt hq]; ring
  have hl : 2 * √p.val * √(1-p.val) < 1 := by nlinarith [sq_pos_of_pos (show 0 < 2*p.val-1 by linarith)]
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hl).eventually_lt_const hd).exists
  exact ⟨n,(opt_rate p.2 n).trans (by linarith)⟩

lemma opt_half (n : ℕ) : opt (1/2) n = 1/2 := by
  suffices ∀ a, err (1/2) n a a = 1/2 from this 1
  induction n with
  | zero => intro; norm_num [err,tie,half]
  | succ n ih =>
    intro a; rw [err,show (1:ℝ)-1/2 = 1/2 by norm_num,ih,avg_same]

end Debate
