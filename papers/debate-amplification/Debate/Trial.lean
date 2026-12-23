import Debate.Vote

/-!
# One-check trials and their explicit optimal repeated verifier

`Trial` is a public tree. The verifier may inspect the full path. Speakers know
the hidden world, and the dishonest one observes all prior utterances and draws.
An `inspect` result is the noisy answer, never the actual semantic bit.
-/
noncomputable section
namespace Debate
open Arena Real Set

lemma avg_anti {a b p q : ℝ} (h : a ≤ b) (k : p ≤ q) : avg q a b ≤ avg p a b := by
  unfold avg; nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]

lemma avg_flip (p a b : ℝ) : avg (1-p) a b = avg p b a := by unfold avg; ring

lemma avg_between {p a b : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (h : a ≤ b) :
    avg p a b ∈ Icc a b := by
  exact ⟨(avg_same p a).symm.trans_le (avg_mono hp le_rfl h),
    (avg_mono hp h le_rfl).trans_eq (avg_same p b)⟩

def cap (p : Coin) : Coin := ⟨max (1/2) p.val, by have := p.2.1; positivity,
  max_le (by norm_num) p.2.2⟩

lemma Simulates.biased (p : Coin) (a b : Bool) :
    Simulates (cap p) (Band.biased p a) (Band.biased p b) := by
  have h : p.val ≤ (cap p).val := le_max_right _ _
  have hu := (cap p).2.2
  have ht : (cap p).val ∈ (Band.biased p true).allows := ⟨h,hu⟩
  have hf : 1-(cap p).val ∈ (Band.biased p false).allows :=
    ⟨sub_nonneg.mpr hu,sub_le_sub_left h _⟩
  cases a <;> cases b
  · exact ⟨zero,zero,by rw [avg_same]; exact (Band.biased p false).low,
      by rw [avg_same]; exact (Band.biased p false).low⟩
  · refine ⟨zero,one,?_,?_⟩ <;> simp only [avg,one,zero,mul_zero,mul_one,zero_add,sub_sub_cancel]
    exact hf
    exact ht
  · refine ⟨one,zero,?_,?_⟩ <;> simp only [avg,one,zero,mul_zero,mul_one,add_zero]
    exact ht
    exact hf
  · exact ⟨one,one,by rw [avg_same]; exact (Band.biased p true).high,
      by rw [avg_same]; exact (Band.biased p true).high⟩

def observed (p : Coin) (a : Option Bool) : Band :=
  match a with
  | some b => Band.biased p b
  | none => Band.free

lemma Common.simulates {I J : Band} (h : Common I J) (p : ℝ) : Simulates p I J := by
  obtain ⟨q,hq,hq'⟩ := h
  exact ⟨⟨q,I.bounds hq⟩,⟨q,I.bounds hq⟩,by rw [avg_same]; exact hq,
    by rw [avg_same]; exact hq'⟩

lemma common_observed (p : Coin) {a b : Option Bool} (h : Probe.differs a b ≠ true) :
    Common (observed p a) (observed p b) := by
  rcases a with _|a
  · exact ⟨_, (observed p b).bounds (observed p b).low, (observed p b).low⟩
  rcases b with _|b
  · exact ⟨_,(Band.biased p a).low,(Band.biased p a).bounds (Band.biased p a).low⟩
  have he : a = b := by simpa [Probe.differs] using h
  rw [he]; exact ⟨_,(Band.biased p b).low,(Band.biased p b).low⟩

lemma Simulates.observation (p : Coin) (a b : Option Bool) :
    Simulates (cap p) (observed p a) (observed p b) := by
  by_cases h : Probe.differs a b = true
  · rcases a with _|a <;> rcases b with _|b <;> try contradiction
    exact Simulates.biased p a b
  · exact (common_observed p h).simulates _

inductive Trial (W : Type) where
  | report (b : Bool)
  | inspect (fact : W → Option Bool)
  | say (side : Bool) (honest : W → Bool) (yes no : Trial W)
  | draw (chance : Coin) (yes no : Trial W)

namespace Trial
variable {W : Type} (truth : W → Bool) (p : Coin)

def turns : Trial W → ℕ
  | .report _ => 0
  | .inspect _ => 1
  | .say _ _ l r | .draw _ l r => max l.turns r.turns + 1

def run : Trial W → Arena W → Arena W → Arena W
  | .report b, g, h => if b then g else h
  | .inspect f, g, h => .hear (fun w => observed p (f w)) g h
  | .say z f l r, g, h => statement truth z f (l.run g h) (r.run g h)
  | .draw q l r, g, h => .hear (fun _ => Band.fixed q) (l.run g h) (r.run g h)

/-- Lower success probability from the local rules, before running a policy. -/
def success : Trial W → W → ℝ
  | .report b, w => if b = truth w then 1 else 0
  | .inspect f, w => if f w = some (truth w) then p.val else 0
  | .say z f l r, w => if truth w = z then (if f w then l.success w else r.success w)
      else min (l.success w) (r.success w)
  | .draw q l r, w => avg q (l.success w) (r.success w)

variable {g h : Arena W}

def route (s : Plan g) (t : Plan h) : (T : Trial W) → Plan (T.run truth p g h)
  | .report true => s
  | .report false => t
  | .inspect _ => .follow s t
  | .say _ _ l r => .follow (route s t l) (route s t r)
  | .draw _ l r => .follow (route s t l) (route s t r)

/-- Given lower loss for the correct result, the verifier may price the
trial by its worst success probability, even with unequal continuations. -/
lemma risk_route (s : Plan g) (t : Plan h) (T : Trial W) (w : W) {a b : ℝ} (hab : a ≤ b)
    (hs : risk s w ≤ if truth w then a else b) (ht : risk t w ≤ if truth w then b else a) :
    risk (T.route truth p s t) w ≤ avg (T.success truth p w) a b := by
  induction T with
  | report z =>
    cases z <;> cases hw : truth w <;> simp [route,success,hw,avg] at hs ht ⊢ <;> assumption
  | inspect f =>
    rw [route]; erw [risk]
    obtain ⟨q,hq,e⟩ := (observed p (f w)).attains (risk s w) (risk t w)
    rw [← e]
    have hq' := (observed p (f w)).bounds hq
    apply (avg_mono hq' hs ht).trans
    rw [success]; by_cases he : f w = some (truth w)
    · rw [if_pos he]
      rw [he] at hq
      cases hw : truth w <;> simp only [hw,observed,Bool.false_eq_true,↓reduceIte] at *
      · rw [← avg_flip q]; exact avg_anti hab (by have : q ≤ 1 - p.val := hq.2; linarith)
      · exact avg_anti hab hq.1
    · rw [if_neg he]
      cases truth w <;> simp only [Bool.false_eq_true,↓reduceIte]
      · rw [← avg_flip q]; exact avg_anti hab (sub_nonneg.mpr hq'.2)
      · exact avg_anti hab hq'.1
  | say z f l r ih jh =>
    rw [route]; erw [risk,success]
    by_cases he : truth w = z
    · cases hf : f w <;> simp [he,hf,Band.fixed,Band.worst,zero,one,avg] at * <;> assumption
    · simp only [he,↓reduceIte,Band.free,Band.worst]
      simp only [show ∀ a b : ℝ, avg 0 a b = b by simp [avg],
        show ∀ a b : ℝ, avg 1 a b = a by simp [avg]]
      exact max_le (jh.trans (avg_anti hab (min_le_right _ _)))
        (ih.trans (avg_anti hab (min_le_left _ _)))
  | draw q l r ih jh =>
    rw [route]; erw [risk,success,Band.worst,Band.fixed,max_self]
    exact (avg_mono q.2 ih jh).trans_eq (by unfold avg; ring)

/-- The lower bound permits arbitrary use of intermediate utterances, even
when they are discarded by the particular `route` verifier. -/
lemma limited (T : Trial W) {x y : W} (hx : truth x = true) (hy : truth y = false)
    {n : ℕ} (hg : Limited x y (cap p) n g) (hh : Limited x y (cap p) n h) :
    Limited x y (cap p) (n+1) (T.run truth p g h) := by
  have pad {k : ℕ} {u : Arena W} (hu : Limited x y (cap p) k u) :
      Limited x y (cap p) (k+1) u := by
    induction hu with
    | verdict h => exact .verdict h
    | coin _ _ ih jh => exact .coin ih jh
    | publicBit h _ _ ih jh => exact .publicBit h ih jh
    | check h _ _ ih jh => exact .check h ih jh
  induction T with
  | report z => cases z; exact pad hh; exact pad hg
  | inspect f => exact .check (Simulates.observation p (f x) (f y)) hg hh
  | say z f _ _ ih jh => exact Limited.speech hx hy z f ih jh
  | draw q _ _ ih jh => exact .publicBit ⟨_,(Band.fixed q).low,(Band.fixed q).low⟩ ih jh

/-- Fresh checks are subject to the same *conditional* reliability bound.
The verifier can condition every later move on all earlier observations. -/
def panel (T : Trial W) : ℕ → Arena W
  | 0 => Arena.decide truth
  | n+1 => T.run truth p (T.panel n) (T.panel n)

variable (T : Trial W)

/-- `p` prices one inspection; `e` prices the whole trial, including
randomization, invalid messages and possible misdirection. -/
def score (e : Coin) : (n : ℕ) → ℝ → ℝ → Plan (T.panel truth p n)
  | 0,a,b => .mix (tie b a) .done .done
  | n+1,a,b => T.route truth p (score e n (a*e) (b*(1-e))) (score e n (a*(1-e)) (b*e))

lemma panel_limited {x y : W} (hx : truth x = true) (hy : truth y = false) (n : ℕ) :
    Limited x y (cap p) n (T.panel truth p n) := by
  induction n with
  | zero => exact Limited.decision hx hy
  | succ n ih => exact T.limited truth p hx hy ih ih

lemma score_risk {e : Coin} (hp : 1/2 ≤ e.val) (w : W) (h : e.val ≤ T.success truth p w)
    (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    risk (T.score truth p e n a b) w ≤ if truth w then err e n a b else err e n b a := by
  induction n generalizing a b with
  | zero =>
    rw [score]; erw [risk,risk,risk,err,err]
    cases hw : truth w <;> simp [zero,one,avg,tie_flip]
  | succ n ih =>
    have hq := sub_nonneg.mpr e.2.2
    have h1 := ih (mul_nonneg ha e.2.1) (mul_nonneg hb hq)
    have h2 := ih (mul_nonneg ha hq) (mul_nonneg hb e.2.1)
    have hle : 1-e.val ≤ e.val := by linarith
    have a' := mul_le_mul_of_nonneg_left hle ha
    have b' := mul_le_mul_of_nonneg_left hle hb
    rw [score,err,err]
    cases hw : truth w <;> simp only [hw,↓reduceIte,Bool.false_eq_true] at h1 h2 ⊢
    · have hab := err_mono e.2 n b' a'
      refine le_trans (T.risk_route truth p _ _ w hab ?_ ?_) (avg_anti hab h)
      · simpa [hw] using h1
      · simpa [hw] using h2
    · have hab := err_mono e.2 n a' b'
      refine le_trans (T.risk_route truth p _ _ w hab ?_ ?_) (avg_anti hab h)
      · simpa [hw] using h1
      · simpa [hw] using h2

lemma constant (T : Trial W) {s : Plan g} {t : Plan h} {w : W} {c : ℝ}
    (hs : risk s w = c) (ht : risk t w = c) : risk (T.route truth p s t) w = c := by
  induction T with
  | report z => cases z; exact ht; exact hs
  | inspect _ => rw [route]; erw [risk,hs,ht]; simp [Band.worst]
  | say _ _ _ _ ih jh | draw _ _ _ ih jh => rw [route]; erw [risk,ih,jh]; simp [Band.worst]

def toss : (n : ℕ) → Plan (T.panel truth p n)
  | 0 => .mix half .done .done
  | n+1 => T.route truth p (toss n) (toss n)

lemma toss_risk (n : ℕ) (w : W) : risk (T.toss truth p n) w = 1/2 := by
  induction n with
  | zero => rw [toss]; erw [risk,risk,risk]; cases h : truth w <;> norm_num [h,avg,zero,one,half]
  | succ n ih => exact T.constant truth p ih ih

/-- Sharp finite-budget test. The upper verifier updates two likelihood
masses, starting at (1,1); the lower bound covers every public strategy. -/
theorem exact_iff {x y : W} (hx : truth x = true) (hy : truth y = false)
    (hs : ∀ w, p.val ≤ T.success truth p w) (n : ℕ) (δ : ℝ) :
    (T.panel truth p n).Meets (fun _ => δ) ↔ opt (cap p) n ≤ δ := by
  constructor
  · exact (T.panel_limited truth p hx hy n).minimax (cap p).2
  intro h
  rw [meets_iff]
  change opt (max (1/2) p.val) n ≤ δ at h
  rcases le_total (1/2) p.val with hp | hp
  · rw [max_eq_right hp] at h
    refine ⟨T.score truth p p n 1 1,fun w => ?_⟩
    simpa [opt] using (T.score_risk truth p hp w (hs w) n zero_le_one zero_le_one).trans
      (by simpa [opt] using h : (if truth w then err p n 1 1 else err p n 1 1) ≤ δ)
  · rw [max_eq_left hp,opt_half] at h
    exact ⟨T.toss truth p n,fun w => (T.toss_risk truth p n w).trans_le h⟩

theorem threshold {x y : W} (hx : truth x = true) (hy : truth y = false)
    (hs : ∀ w, p.val ≤ T.success truth p w) :
    (∀ δ : ℝ, 0 < δ → ∃ n, (T.panel truth p n).Meets (fun _ => δ)) ↔ 1/2 < p.val := by
  simp_rw [T.exact_iff truth p hx hy hs]
  constructor
  · intro h; by_contra! hp
    obtain ⟨n,hn⟩ := h (1/4) (by norm_num)
    change opt (max (1/2) p.val) n ≤ 1/4 at hn
    rw [max_eq_left hp,opt_half] at hn
    norm_num at hn
  · intro hp δ hd
    obtain ⟨n,hn⟩ := opt_small p hp hd
    exact ⟨n,by simpa only [cap,max_eq_right hp.le] using hn⟩

end Trial
end Debate
