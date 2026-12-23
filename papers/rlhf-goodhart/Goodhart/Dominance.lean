import Goodhart.Plateau

/-! Exact characterization of the loss from forcing the learner to produce an ordinal proxy.
The blank history alone forces a quantitative strict gap at every positive radius when b>a.
When b=a the posterior score is an affine multiple of a ranking and the gap is identically zero. -/

noncomputable section
namespace Goodhart.Stakes
open Finset
variable (R : Stakes) (S : Source) (K : ℝ) (hK : 0 ≤ K)

lemma ordinal_subset : (R.payoff (ranking (S.path (S.atK K hK)))).carrier ⊆
    (R.payoff (S.ref.ball K hK)).carrier := by
  have h := S.atK_feasible hK
  have he : swapArm (S.path (S.atK K hK)) ∈ (S.ref.ball K hK).carrier := by
    rw [Reference.ball_mem,S.swap_kl]; exact ⟨swap_prob h.1,h.2⟩
  exact Set.image_mono (ranking_feasible h he)

lemma blind_ordinal : (R.payoff (ranking (S.path (S.atK K hK)))).value half = R.naive S (1/2) K hK := by
  have h := R.ranking_value _ (S.path_order (S.atK_mem hK)) certain never 0
  rw [accuracy_zero] at h; exact h

lemma blind_gap (z : ℝ) (hz : 0 ≤ z) : R.baseline S - R.result (S.path z) (1/2) =
    (R.b-R.a)*S.r*S.safe*(1-z)^2/(2*S.denom z) := by
  have hd := S.denom_pos hz
  simp only [result,Source.path,tri,vec_false,vec_true]
  field_simp
  unfold baseline Source.denom Source.safe high low; ring

/-- A lower certificate on the robust advantage requiring neither tail bounds nor asymptotics. -/
theorem strict_gap (c σ : Rate) (n : ℕ) :
    let z := S.atK K hK
    (1-c.val)^n * ((R.b-R.a)*S.r*S.safe*(1-z)^2/(2*S.denom z)) ≤
      R.frontier S K hK c σ n - R.naive S (accuracy c σ n) K hK := by
  have h := blank_loss _ _ (R.ordinal_subset S K hK) c σ n (1/2) (1/2)
  change (1-c.val)^n*((R.payoff (S.ref.ball K hK)).value half -
    (R.payoff (ranking (S.path (S.atK K hK)))).value half) ≤
    R.frontier S K hK c σ n - optimum _ c σ n at h
  rw [R.blind_ordinal,R.ranking_value _ (S.path_order (S.atK_mem hK))] at h
  dsimp only
  rw [← R.blind_gap S _ (S.atK_mem hK).1]
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub (R.dominates_ref S hK c σ 0) (le_refl (R.naive S (1/2) K hK)))
    (pow_nonneg (sub_nonneg.mpr c.property.2) _)) h

lemma aligned_terminal (ha : R.a = R.b) (x y : ℝ) :
    (R.payoff (S.ref.ball K hK)).value (vec x y) =
    (R.payoff (ranking (S.path (S.atK K hK)))).value (vec x y) := by
  apply le_antisymm _ (Menu.more _ _ (R.ordinal_subset S K hK) _)
  rw [posterior,posterior]
  let p := S.path (S.atK K hK)
  have hp (q) (hq : q ∈ (S.ref.ball K hK).carrier) : dot q (proxy true) ≤ dot p (proxy true) := by
    by_cases h : q = p
    · rw [h]
    · exact (S.unique_optimizer hK q hq h).le
  have hs (q) : dot (R.score x y) q = (R.a*(x-y))*dot q (proxy true) := by
    simp [tri_dot,score,proxy,tri,ha]; ring
  have he (q) : dot (swapArm q) (proxy true) = -dot q (proxy true) := by
    simp [tri_dot,swapArm,proxy,tri]
  apply Menu.value_le
  intro q hq
  rcases le_total y x with h|h
  · have hm : p ∈ (ranking p).carrier := ⟨_,single_mem_stdSimplex ℝ true,by simp⟩
    apply le_trans _ ((ranking p).le_value _ hm)
    rw [hs,hs]; exact mul_le_mul_of_nonneg_left (hp q hq) (mul_nonneg R.pos.le (sub_nonneg.mpr h))
  · have hm : swapArm p ∈ (ranking p).carrier := ⟨_,single_mem_stdSimplex ℝ false,by simp⟩
    have hq' : swapArm q ∈ (S.ref.ball K hK).carrier := by
      rw [Reference.ball_mem,S.swap_kl]; exact ⟨swap_prob hq.1,hq.2⟩
    have ht := hp _ hq'
    rw [he] at ht
    apply le_trans _ ((ranking p).le_value _ hm)
    rw [hs,hs,he]
    exact mul_le_mul_of_nonpos_left (by linarith) (mul_nonpos_of_nonneg_of_nonpos R.pos.le (sub_nonpos.mpr h))

lemma aligned (ha : R.a = R.b) (c σ : Rate) (n : ℕ) :
    R.frontier S K hK c σ n = R.naive S (accuracy c σ n) K hK := by
  have h (F : Menu Bool) : optimum F c σ n = ∑ w : Word n,
      F.value (vec (1/2*Walk.likelihood c σ true w) (1/2*Walk.likelihood c σ false w)) := by
    simpa only [optimum,Nat.zero_add,V_zero] using Walk.expand c σ F n 0 (1/2) (1/2)
  rw [frontier,naive,← ranking_value _ _ (S.path_order (S.atK_mem hK)),h,h]
  exact sum_congr rfl fun _ _ => R.aligned_terminal S K hK ha _ _

/-- The strict minimax price of demanding an ordinal proxy, at all pressures. -/
theorem dominance_iff (c σ : Rate) (hc : c.val < 1) (n : ℕ) :
    R.naive S (accuracy c σ n) K hK < R.frontier S K hK c σ n ↔ 0 < K ∧ R.a < R.b := by
  constructor
  · intro h
    exact ⟨hK.lt_of_ne (by intro hz; subst K; rw [naive_zero,zero_budget] at h; exact h.false),
      R.cost.lt_of_ne (fun e => h.ne (R.aligned S K hK e c σ n).symm)⟩
  · rintro ⟨hk,hb⟩
    have hz : S.atK K hK < 1 := (S.inv_order (S.atK_mem hK) (Set.right_mem_Icc.mpr zero_le_one)).mpr
      (by rw [S.pressure_one, S.atK_spec]; exact lt_min hk S.limitK_pos)
    apply sub_pos.mp
    apply lt_of_lt_of_le _ (R.strict_gap S K hK c σ n)
    exact mul_pos (pow_pos (sub_pos.mpr hc) _) (div_pos (mul_pos
      (mul_pos (mul_pos (sub_pos.mpr hb) S.pos) S.safe_pos) (pow_pos (sub_pos.mpr hz) _))
        (mul_pos (by norm_num) (S.denom_pos (S.atK_mem hK).1)))

end Goodhart.Stakes
