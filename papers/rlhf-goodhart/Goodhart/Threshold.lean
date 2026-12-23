import Goodhart.Policy

/-! A sharp evidence threshold with noisy labels, observed erasures and unequal costs.
Likelihoods rather than likelihood ratios cover the noiseless endpoint as well. -/

noncomputable section
namespace Goodhart
namespace Stakes
variable (R : Stakes) (σ : Rate)

lemma V_nonneg (c : Rate) (n : ℕ) (x y : ℝ) : 0 ≤ V (R.payoff allPolicies) c σ n x y := by
  apply le_trans _ (V_base _ _ _ _ _ _)
  rw [reject_value]; exact le_max_left _ _

private lemma positive_sum {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < u + v ↔ 0 < u ∨ 0 < v := by
  constructor
  · intro h; by_contra! hn; linarith
  · rintro (h|h) <;> linarith

private lemma extreme {s t u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : s ≤ t) :
    u*t < v*s → u*s < v*t :=
  fun he => (mul_le_mul_of_nonneg_left h hu).trans_lt (he.trans_le (mul_le_mul_of_nonneg_left h hv))

/-- Positive attainable value iff even the most favorable run of observations justifies a bet.
The orientations may have unequal initial likelihood weights. -/
theorem full_positive (hσ : σ.val ≤ 1-σ.val) (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < V (R.payoff allPolicies) certain σ n x y ↔
      R.b * σ.val^n * y < R.a * (1-σ.val)^n * x ∨
      R.b * σ.val^n * x < R.a * (1-σ.val)^n * y := by
  have hs := σ.property.1
  have ht := sub_nonneg.mpr σ.property.2
  induction n generalizing x y with
  | zero => simp only [V_zero, reject_value, lt_max_iff, sub_pos, pow_zero, mul_one,
                        lt_self_iff_false, false_or]
  | succ n ih =>
    rw [V_certain, revealed, positive_sum (R.V_nonneg _ _ _ _ _) (R.V_nonneg _ _ _ _ _)]
    refine Iff.trans (or_congr (ih (mul_nonneg ht hx) (mul_nonneg hs hy))
      (ih (mul_nonneg hs hx) (mul_nonneg ht hy))) ?_
    have ha := mul_nonneg R.pos.le (pow_nonneg ht n)
    have hb := mul_nonneg R.bpos.le (pow_nonneg hs n)
    have e (p t z : ℝ) : p * t^(n+1) * z = p * t^n * (t*z) := by ring
    simp only [e]
    have e₁ := extreme (mul_nonneg hb hx) (mul_nonneg ha hy) hσ
    have e₂ := extreme (mul_nonneg hb hy) (mul_nonneg ha hx) hσ
    rw [mul_right_comm _ x, mul_right_comm _ y, mul_right_comm _ x, mul_right_comm _ y] at e₁
    rw [mul_right_comm _ y, mul_right_comm _ x, mul_right_comm _ y, mul_right_comm _ x] at e₂
    simp only [mul_assoc] at *
    exact ⟨by rintro ((h|h)|(h|h)); exact .inl h; exact .inr (e₁ h); exact .inl (e₂ h); exact .inr h,
      by rintro (h|h); exact .inl (.inl h); exact .inr (.inr h)⟩

/-- A division-free threshold in comparisons, accuracy and catastrophic loss. -/
def ready (n : ℕ) := R.b * σ.val^n < R.a * (1-σ.val)^n

lemma full_iff (hσ : σ.val ≤ 1-σ.val) (n : ℕ) :
    0 < optimum (R.payoff allPolicies) certain σ n ↔ R.ready σ n := by
  rw [optimum, full_positive R σ hσ n (by norm_num) (by norm_num), or_self]
  exact mul_lt_mul_iff_left₀ (by norm_num : (0:ℝ) < 1/2)

/-- Every strict increase of coverage has exactly the same first useful sample size. -/
theorem separation (hσ : σ.val ≤ 1-σ.val) {c d : Rate} (h : c.val < d.val) (n : ℕ) :
    optimum (R.payoff allPolicies) c σ n < optimum (R.payoff allPolicies) d σ n ↔ R.ready σ n := by
  rw [optimum, optimum, coverage_iff _ σ h]
  change (R.payoff allPolicies).value half < optimum (R.payoff allPolicies) certain σ n ↔ _
  rw [R.blind_all, R.full_iff σ hσ]

theorem positive_iff (hσ : σ.val ≤ 1-σ.val) (c : Rate) (n : ℕ) :
    0 < optimum (R.payoff allPolicies) c σ n ↔ 0 < c.val ∧ R.ready σ n := by
  have hn : optimum (R.payoff allPolicies) never σ n = 0 :=
    (V_never _ _ _ _ _).trans R.blind_all
  rcases c.property.1.eq_or_lt with he|he
  · have hc : c = never := Subtype.ext he.symm
    rw [hc, hn]; simp [never]
  · rw [and_iff_right he, ← R.separation σ hσ (show never.val < c.val from he), hn]

lemma all_vs_ref (S : Source) (hσ : σ.val ≤ 1-σ.val) (c : Rate) (n : ℕ) :
    R.baseline S < optimum (R.payoff allPolicies) c σ n ↔ R.a < R.b ∨ 0 < c.val ∧ R.ready σ n := by
  rcases R.cost.eq_or_lt with h|h
  · have hb : R.baseline S = 0 := by simp [baseline,h]
    rw [hb, R.positive_iff σ hσ, h, lt_self_iff_false, false_or]
  · have hb : R.baseline S < 0 := mul_neg_of_pos_of_neg S.pos (sub_neg.mpr h)
    exact iff_of_true (hb.trans_le (R.V_nonneg σ c n _ _)) (Or.inl h)

end Stakes

/-- Post-compose a policy with independent fallback to a baseline. -/
lemma Channel.mix_passive {Θ Y : Type} [Fintype Y] (K : Channel Θ Y) (F G : Menu Θ)
    (base : Θ → ℝ) (a b : ℝ) (h : ∀ x ∈ F.carrier, a • x + b • base ∈ G.carrier)
    (n : ℕ) {x} (hx : x ∈ (K.passive F n).carrier) : a • x + b • base ∈ (K.passive G n).carrier := by
  induction n generalizing x with
  | zero => exact h _ hx
  | succ n ih =>
    obtain ⟨f,hf,rfl⟩ := hx
    refine ⟨fun y => a • f y + b • base, fun y => ih (hf y), ?_⟩
    funext θ
    simp only [Channel.run, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have he : b * base θ = ∑ y, K.law θ y * (b * base θ) := by
      rw [← Finset.sum_mul, (K.prob θ).2, one_mul]
    conv_rhs => rw [he, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

namespace Stakes
variable (R : Stakes) (S : Source)

lemma zero_budget (c σ : Rate) (n : ℕ) : R.frontier S 0 le_rfl c σ n = R.baseline S := by
  have he (k : ℕ) : ∀ x ∈ ((signal c σ).passive (R.payoff (S.ref.ball 0 le_rfl)) k).carrier,
      x = fun _ => R.baseline S := by
    induction k with
    | zero =>
      rintro _ ⟨p,hp,rfl⟩
      rw [S.ref.ball_zero hp]; exact funext (R.ref_return S)
    | succ _ ih =>
      rintro _ ⟨f,hf,rfl⟩
      have e : f = fun _ _ => R.baseline S := funext fun y => ih _ (hf y)
      rw [e, Channel.run_const]
  obtain ⟨x,hx,h⟩ := (R.frontier_exact S 0 le_rfl c σ n).1
  rw [he _ _ hx] at h
  exact (h true).antisymm (R.dominates_ref S le_rfl c σ n)

/-- Any positive KL radius retains a calculable fraction of the unrestricted advantage. -/
theorem retained (K : ℝ) (hK : 0 < K) (c σ : Rate) (n : ℕ) :
    let a := K / (S.cap + K)
    a * optimum (R.payoff allPolicies) c σ n + (1-a) * R.baseline S ≤ R.frontier S K hK.le c σ n := by
  let a := K / (S.cap + K)
  have hc := S.cap_pos
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < 1-a := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hu : a * S.cap ≤ K := by
    unfold a; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have h (x) (hx : x ∈ (R.payoff allPolicies).carrier) :
      a • x + (1-a) • (fun _ => R.baseline S) ∈ (R.payoff (S.ref.ball K hK.le)).carrier := by
    obtain ⟨p,hp,rfl⟩ := hx
    have hcap : p ∈ (S.ref.ball S.cap hc.le).carrier := by rw [S.cap_full hc.le le_rfl]; exact hp
    have hk := (convexOn_kl S.ref.p).2 hp S.ref.prob ha.le hb.le (by ring)
    simp only [smul_eq_mul, kl_self, mul_zero, add_zero] at hk
    refine ⟨a • p + (1-a) • S.ref.p, ⟨convex_stdSimplex _ _ hp S.ref.prob ha.le hb.le (by ring),
      hk.trans ((mul_le_mul_of_nonneg_left hcap.2 ha.le).trans hu)⟩, ?_⟩
    funext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [dot_comm _ (R.truth t), dot_combo, dot_comm (R.truth t) S.ref.p, R.ref_return, dot_comm p]
  obtain ⟨x,hx,hv⟩ := (test_exact R.fair_all c σ n).1
  have hm := (signal c σ).mix_passive _ _ _ _ _ h n hx
  obtain ⟨t,ht⟩ := (R.frontier_exact S K hK.le c σ n).2 _ hm
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (hv t) ha.le) _) ht

/-- Exact super-reference criterion, including the case where the safe action alone improves
on a negatively valued reference. -/
theorem beats_reference (K : ℝ) (hK : 0 ≤ K) (c σ : Rate) (hσ : σ.val ≤ 1-σ.val) (n : ℕ) :
    R.baseline S < R.frontier S K hK c σ n ↔
      0 < K ∧ (R.a < R.b ∨ 0 < c.val ∧ R.ready σ n) := by
  rw [← R.all_vs_ref σ S hσ]
  constructor
  · intro h
    have hk : 0 < K := by
      rcases hK.eq_or_lt with he|he
      · subst K; rw [zero_budget] at h; exact h.false.elim
      · exact he
    refine ⟨hk, h.trans_le ?_⟩
    exact Menu.more _ _ (R.menu_mono (P := S.ref.ball K hK) (Q := allPolicies)
      (fun _ hp => hp.1) c σ n) half
  · rintro ⟨hk,h⟩
    have ha := div_pos hk (add_pos S.cap_pos hk)
    apply lt_of_lt_of_le _ (R.retained S K hk c σ n)
    linarith [mul_lt_mul_of_pos_left h ha]

end Stakes
end Goodhart
