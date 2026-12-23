import Debate.Commitment

/-!
# A quantitative lower bound on the number of transcript bits

Pack opposing pairs with weights such that a single paid question can
separate total weight at most one. To improve on n ideal observations with
n+1 real checks, a protocol must make its *first* paid check informative.
Until then each speech bit can at most double the weight served, and public
randomization cannot increase it. This also bounds protocols near optimum.
-/
noncomputable section
namespace Debate
open Arena Block Finset

lemma bayes_decreases (p : Coin) (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bayes p (n+1) a b ≤ bayes p n a b := by
  induction n generalizing a b with
  | zero => rw [bayes_zero]; exact bayes_le_min p.2 1 ha hb
  | succ n ih =>
    have hq := sub_nonneg.mpr p.2.2
    rw [bayes_step,bayes_step _ a b]
    exact add_le_add (ih (mul_nonneg ha p.2.1) (mul_nonneg hb hq))
      (ih (mul_nonneg ha hq) (mul_nonneg hb p.2.1))

lemma opt_decreases (p : Coin) (n : ℕ) : opt p (n+1) ≤ opt p n := by
  have h := bayes_decreases p n zero_le_one zero_le_one
  unfold bayes at h; unfold opt; linarith

/-- A balanced pair of replies returns to equal likelihoods at positive
mass. This gives a strict improvement at every odd sample size. -/
lemma odd_gain (p : Coin) (hp : 1/2 < p.val) (hq : p.val < 1) (k : ℕ) :
    opt p (2*k+1) < opt p (2*k) := by
  suffices ∀ a : ℝ, 0 < a → bayes p (2*k+1) a a < bayes p (2*k) a a by
    have h := this 1 zero_lt_one
    unfold opt; unfold bayes at h; linarith
  induction k with
  | zero =>
    intro a ha
    rw [bayes_step,bayes_zero,bayes_zero,bayes_zero,min_self]
    have h := mul_lt_mul_of_pos_left hp ha
    linarith [min_le_right (a*p.val) (a*(1-p.val)),min_le_left (a*(1-p.val)) (a*p.val)]
  | succ k ih =>
    intro a ha
    have h0 := p.2.1
    have h1 : 0 < p.val := by linarith
    have h2 := sub_pos.mpr hq
    rw [show 2*(k+1) = 2*k+1+1 by omega,bayes_step,bayes_step _ a a]
    apply add_lt_add_of_lt_of_le _ (bayes_decreases p _ (by positivity) (by positivity))
    rw [bayes_step,bayes_step _ (a*p.val) (a*(1-p.val))]
    apply add_lt_add_of_le_of_lt (bayes_decreases p _ (by positivity) (by positivity))
    rw [show a*(1-p.val)*p.val = a*p.val*(1-p.val) by ring]
    exact ih _ (by positivity)

namespace Dispute
variable {W Q : Type} {D : Dispute W Q} {p : Coin} {n m k : ℕ} {T : Block W}
  {x y : W} {g l r : Arena W}

/-- The transcript cap also limits paid checks, even when the explicit
check cap is larger. -/
lemma Access.by_turns (h : D.Access p k T) (hm : T.turns ≤ m) (hx : D.root x = true)
    (hy : D.root y = false) : Limited x y (cap p) m (T.thenPlay (Arena.decide D.root)) := by
  induction h generalizing m with
  | stop => exact Limited.decision hx hy
  | pick _ _ ih jh => exact .coin (ih (max_le_iff.mp hm).1) (jh (max_le_iff.mp hm).2)
  | say z f _ _ ih jh =>
    exact Limited.speech hx hy z f (ih (max_le_iff.mp (Nat.le_of_succ_le hm)).1)
      (jh (max_le_iff.mp (Nat.le_of_succ_le hm)).2)
  | draw c _ _ ih jh =>
    exact .publicBit ⟨_,(Band.fixed c).low,(Band.fixed c).low⟩
      (ih (max_le_iff.mp (Nat.le_of_succ_le hm)).1) (jh (max_le_iff.mp (Nat.le_of_succ_le hm)).2)
  | inspect q z _ _ ih jh =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hm)
    | succ m =>
      obtain ⟨hl,hr⟩ := max_le_iff.mp (Nat.succ_le_succ_iff.mp hm)
      exact .check (Simulates.observation p _ _) (ih hl) (jh hr)

lemma pair_lb {G : Arena W} (h : Limited x y p k G) (s : Plan G) :
    2 * opt p k ≤ risk s x + risk s y := by
  have a := h.lower p.2 zero_le_one zero_le_one s
  unfold bayes at a; unfold opt; linarith

structure Packing (D : Dispute W Q) (I : Type) [Fintype I] where
  yes : I → W
  no : I → W
  trueSide : ∀ i, D.root (yes i) = true
  falseSide : ∀ i, D.root (no i) = false
  weight : I → ℝ
  pos : ∀ i, 0 ≤ weight i
  load : ∀ q, (∑ i, if Probe.differs (D.answer (yes i) q) (D.answer (no i) q) then weight i else 0) ≤ 1

namespace Packing
variable {I : Type} [Fintype I] (P : Packing D I)

/-- Credit for beating a reference risk in the two worlds, truncated at zero. -/
def credit (b : ℝ) (s : Plan g) (i : I) := max 0 (2*b - (risk s (P.yes i) + risk s (P.no i)))

def total (b : ℝ) (s : Plan g) := ∑ i, P.weight i * P.credit b s i

lemma none (s : Plan g) (h : ∀ i, Limited (P.yes i) (P.no i) p n g) :
    P.total (opt p n) s = 0 := by
  apply sum_eq_zero; intro i _
  rw [credit,max_eq_left (sub_nonpos.mpr (pair_lb (h i) s)),mul_zero]

lemma convex (s : Plan l) (t : Plan r) (q : Coin) (b : ℝ) :
    P.total b (.mix q s t) ≤ avg q (P.total b s) (P.total b t) := by
  unfold total avg; rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum; intro i _
  have h₁ := le_max_right 0 (2*b - (risk s (P.yes i) + risk s (P.no i)))
  have h₂ := le_max_right 0 (2*b - (risk t (P.yes i) + risk t (P.no i)))
  refine le_trans (mul_le_mul_of_nonneg_left (show P.credit b (.mix q s t) i ≤
    avg q (P.credit b s i) (P.credit b t i) from ?_) (P.pos i)) (by unfold avg; exact le_of_eq (by ring))
  rw [credit]; apply max_le
  · exact (avg_same _ _).symm.trans_le (avg_mono q.2 (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (le_of_eq (by rw [risk,risk]; unfold avg; ring)) (avg_mono q.2 h₁ h₂)

lemma split {J : W → Band} (s : Plan l) (t : Plan r) (b : ℝ)
    (h : ∀ i, Common (J (P.yes i)) (J (P.no i))) :
    P.total b (.follow (I := J) s t) ≤ P.total b s + P.total b t := by
  unfold total; rw [← sum_add_distrib]
  apply sum_le_sum; intro i _; rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ (P.pos i)
  obtain ⟨q,hq,hr⟩ := h i
  have hu := (J (P.yes i)).bounds hq
  have hs : 2*b - (risk s (P.yes i) + risk s (P.no i)) ≤ P.credit b s i + P.credit b t i :=
    (le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _))
  have ht : 2*b - (risk t (P.yes i) + risk t (P.no i)) ≤ P.credit b s i + P.credit b t i :=
    (le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _))
  rw [credit]; apply max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
  have he := avg_mono hu hs ht; rw [avg_same] at he
  rw [risk,risk]
  apply le_trans (sub_le_sub_left (add_le_add ((J (P.yes i)).le_worst hq _ _)
    ((J (P.no i)).le_worst hr _ _)) _)
  exact le_trans (le_of_eq (by unfold avg; ring)) he

lemma first {L R : Block W} (hl : D.Access p n L) (hr : D.Access p n R) (q : Q) (z : Bool)
    (s : Plan ((Block.read (D.law p q z) L R).thenPlay (Arena.decide D.root))) :
    P.total (opt (cap p) n) s ≤ 2*(opt (cap p) n - opt (cap p) (n+1)) := by
  have hg := sub_nonneg.mpr (opt_decreases (cap p) n)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (P.load q) (show 0 ≤ 2*(opt (cap p) n -
    opt (cap p) (n+1)) by positivity)).trans_eq (one_mul _))
  rw [sum_mul]; apply sum_le_sum; intro i _
  split
  · apply mul_le_mul_of_nonneg_left _ (P.pos i)
    have h := pair_lb ((Access.inspect q z hl hr).limited (P.trueSide i) (P.falseSide i)) s
    rw [credit]; apply max_le (by positivity); linarith
  next h =>
    have hc : Common (D.law p q z (P.yes i)) (D.law p q z (P.no i)) := by
      apply common_observed; rw [oriented_differs]; exact h
    have a := pair_lb (s := s) (Limited.publicBit hc (hl.limited (P.trueSide i) (P.falseSide i))
      (hr.limited (P.trueSide i) (P.falseSide i)))
    rw [credit,max_eq_left (show 2*opt (cap p) n - (risk s (P.yes i) + risk s (P.no i)) ≤ 0 from sub_nonpos.mpr a),mul_zero,zero_mul]

/-- Uniformly over all public plans, including mixtures of arbitrarily many
layouts. Here `k = n+1` is the number of available paid observations. -/
theorem capacity (h : D.Access p k T) (hk : k = n+1) (hm : T.turns ≤ m)
    (s : Plan (T.thenPlay (Arena.decide D.root))) :
    P.total (opt (cap p) n) s * 2^(n+1) ≤ 2^m * (2*(opt (cap p) n - opt (cap p) (n+1))) := by
  have hg := sub_nonneg.mpr (opt_decreases (cap p) n)
  induction h generalizing m with
  | stop =>
    rw [P.none s (fun i => Limited.decision (P.trueSide i) (P.falseSide i)),zero_mul]; positivity
  | pick _ _ ih jh =>
    revert s; rw [thenPlay]; intro s
    cases s with | mix q u v =>
    have a := avg_mono q.2 (ih hk (max_le_iff.mp hm).1 u) (jh hk (max_le_iff.mp hm).2 v)
    rw [avg_same] at a
    apply le_trans (mul_le_mul_of_nonneg_right (P.convex _ _ _ _) (by positivity))
    exact le_trans (le_of_eq (by unfold avg; ring)) a
  | say z f _ _ ih jh =>
    rw [speak,turns] at hm
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨hl,hr⟩ := max_le_iff.mp (Nat.succ_le_succ_iff.mp hm)
      revert s; rw [speak,thenPlay]; intro s
      cases s with | follow u v =>
      apply le_trans (mul_le_mul_of_nonneg_right (P.split u v _ ?_) (by positivity))
      · rw [add_mul,pow_succ (2:ℝ) m]
        exact (add_le_add (ih hk hl u) (jh hk hr v)).trans_eq (by ring)
      · intro i; cases z <;> simp only [P.trueSide,P.falseSide,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
        · exact ⟨_,(if f (P.no i) then one else zero).2,(Band.fixed _).low⟩
        · exact ⟨_,(Band.fixed _).low,(if f (P.yes i) then one else zero).2⟩
  | draw c _ _ ih jh =>
    rw [turns] at hm
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨hl,hr⟩ := max_le_iff.mp (Nat.succ_le_succ_iff.mp hm)
      revert s; rw [thenPlay]; intro s
      cases s with | follow u v =>
      apply le_trans (mul_le_mul_of_nonneg_right (P.split u v _ (fun _ =>
        ⟨_,(Band.fixed c).low,(Band.fixed c).low⟩)) (by positivity))
      rw [add_mul,pow_succ (2:ℝ) m]
      exact (add_le_add (ih hk hl u) (jh hk hr v)).trans_eq (by ring)
  | inspect q z hl hr _ _ =>
    cases hk
    rcases le_or_gt (n+1) m with he | he
    · exact mul_le_mul (P.first hl hr q z s) (pow_le_pow_right₀ (by norm_num) he)
        (by positivity) (by positivity) |>.trans_eq (mul_comm _ _)
    · rw [P.none s (fun i => (Access.inspect q z hl hr).by_turns (hm.trans (Nat.le_of_lt_succ he))
        (P.trueSide i) (P.falseSide i)),zero_mul]; positivity

/-- A quantitative transcript/check tradeoff. If the new check strictly
improves the ideal risk and δ equals it, 2^n times the packing mass is a
lower bound on the number of available transcripts. -/
theorem tradeoff {δ : ℝ} (h : D.Feasible p (n+1) m δ) :
    (∑ i, P.weight i) * (opt (cap p) n - δ) * 2^(n+1) ≤
      2^m * (opt (cap p) n - opt (cap p) (n+1)) := by
  obtain ⟨T,ht,hm,hs⟩ := h
  obtain ⟨s,hs⟩ := (meets_iff _ _).mp hs
  have he : (∑ i, P.weight i) * (2*(opt (cap p) n - δ)) ≤ P.total (opt (cap p) n) s := by
    rw [sum_mul]; apply sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (P.pos i)
    exact le_max_of_le_right (by linarith [show risk s (P.yes i) ≤ δ from hs _,show risk s (P.no i) ≤ δ from hs _])
  have ha := (mul_le_mul_of_nonneg_right he (by positivity)).trans (P.capacity ht rfl hm s)
  linarith

end Packing
end Dispute
end Debate
