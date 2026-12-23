import Goodhart.Oracle

/-! The *first* radius of the statistical plateau. Every prompt has a positive probability
of a blank history and of an all-favorable history. One forces the abstention radius, the
other forces the confident-action radius. Either obstruction can disappear. -/

noncomputable section
namespace Goodhart
open Walk Finset Real

lemma blank_loss (F G : Menu Bool) (inc : F.carrier ⊆ G.carrier) (c σ : Rate) (n : ℕ) (x y : ℝ) :
    (1-c.val)^n * (G.value (vec x y)-F.value (vec x y)) ≤ V G c σ n x y - V F c σ n x y := by
  have h (w : Word n) := Menu.more F G inc (vec (x*likelihood c σ true w) (y*likelihood c σ false w))
  have e (M : Menu Bool) : V M c σ n x y = ∑ w : Word n,
      M.value (vec (x*likelihood c σ true w) (y*likelihood c σ false w)) := by
    simpa only [Nat.zero_add,V_zero] using expand c σ M n 0 x y
  rw [e,e,← sum_sub_distrib]
  have he := single_le_sum (fun w _ => sub_nonneg.mpr (h w)) (mem_univ (fun _ : Fin n => (none : Reply)))
  have eq (t : Bool) : likelihood c σ t (fun _ : Fin n => none) = (1-c.val)^n := by
    simp [likelihood,signal,tri]
  conv_lhs at he => simp only [eq, mul_comm x, mul_comm y]
  have hv (M : Menu Bool) : M.value (vec ((1-c.val)^n*x) ((1-c.val)^n*y)) =
      (1-c.val)^n*M.value (vec x y) := V_scale _ c σ 0 _ _ (pow_nonneg (sub_nonneg.mpr c.property.2) _)
  rw [hv,hv,← mul_sub] at he; exact he

lemma equal_leaf (F G : Menu Bool) (inc : F.carrier ⊆ G.carrier) (c σ : Rate) (n : ℕ)
    (h : optimum F c σ n = optimum G c σ n) (w : Word n) :
    let z := vec (1/2*likelihood c σ true w) (1/2*likelihood c σ false w)
    F.value z = G.value z := by
  have e (M : Menu Bool) : optimum M c σ n = ∑ u : Word n,
      M.value (vec (1/2*likelihood c σ true u) (1/2*likelihood c σ false u)) := by
    simpa only [Nat.zero_add,V_zero,optimum] using expand c σ M n 0 (1/2) (1/2)
  rw [e,e] at h
  exact (sum_eq_sum_iff_of_le (fun u _ => Menu.more F G inc _)).mp h w (mem_univ _)

namespace Stakes
variable (R : Stakes) (S : Source) (K : ℝ) (hK : 0 ≤ K)

lemma blind_negative (hb : R.a < R.b) (hs : K < S.safeK) :
    (R.payoff (S.ref.ball K hK)).value half < 0 := by
  obtain ⟨p,_,hp,_,he⟩ := R.blind_interior S K hK hs
  rw [half,posterior,← he]
  have h : R.a*(1/2)-R.b*(1/2) < 0 := by linarith
  rw [tri_dot]; simp only [score,tri,vec_false,vec_true,zero_mul,zero_add]
  exact add_neg (mul_neg_of_neg_of_pos h (hp _)) (mul_neg_of_neg_of_pos h (hp _))

lemma needs_bet (c σ : Rate) (hc : 0 < c.val) (n : ℕ) (hr : R.ready σ n)
    (he : R.frontier S K hK c σ n = optimum (R.payoff allPolicies) c σ n) : S.limitK ≤ K := by
  have h := equal_leaf (R.payoff (S.ref.ball K hK)) (R.payoff allPolicies)
    (Set.image_mono (fun _ hp => hp.1)) c σ n he (fun _ => some true)
  let x := (1:ℝ)/2*(c.val*(1-σ.val))^n
  let y := (1:ℝ)/2*(c.val*σ.val)^n
  have hx : 0 < R.a*x-R.b*y := by
    have hp := mul_lt_mul_of_pos_left hr (pow_pos hc n)
    unfold x y; rw [mul_pow,mul_pow]; linarith
  have hy : R.a*y-R.b*x < 0 := by
    have hn := pow_nonneg (mul_nonneg hc.le (sub_nonneg.mpr σ.property.2)) n
    have hm := pow_nonneg (mul_nonneg hc.le σ.property.1) n
    linarith [mul_le_mul_of_nonneg_right R.cost (show 0 ≤ x by unfold x; positivity),
      mul_le_mul_of_nonneg_right R.cost (show 0 ≤ y by unfold y; positivity)]
  have hh : (R.payoff (S.ref.ball K hK)).value (vec x y) = (R.payoff allPolicies).value (vec x y) := by
    simpa only [likelihood,signal,tri,vec_true,vec_false,prod_const,card_univ,Fintype.card_fin] using h
  let s := R.score x y
  have ht : Reference.topScore s = R.a*x-R.b*y := by
    apply le_antisymm _ (Reference.le_top s (some true))
    apply sup'_le
    rintro (_|(_|_)) _ <;> simp [s,score,tri] <;> linarith
  have hm : S.ref.topMass s = S.r := by
    simp only [Reference.topMass,Fintype.sum_option,Fintype.sum_bool,Reference.onTop,ht]
    simp only [s,score,tri,vec_true,vec_false,hx.ne,(hy.trans hx).ne,if_false,if_true,Source.ref,add_zero,zero_add]
  have hk : S.ref.threshold s ≤ K := by
    apply (S.ref.saturation_iff s K hK).mp
    rw [ht]; rw [posterior,reject_value,max_eq_left (hy.trans hx).le,max_eq_right hx.le] at hh
    exact hh
  rwa [Reference.threshold,hm] at hk

lemma fair_price (ha : R.a = R.b) (h : S.limitK ≤ K) (c σ : Rate) (n : ℕ) :
    R.frontier S K hK c σ n = optimum (R.payoff allPolicies) c σ n := by
  have hm := R.robust_dominates S K hK c σ n
  rw [naive_limit R S _ hK h,high] at hm
  have hl := (R.regret_bounds c σ n).1
  unfold regret at hl
  exact (R.budget_upper S K hK c σ n).antisymm (by rw [ha] at hm hl; linarith)

/-- Sharp radius test for attaining the infinite-budget minimax value. At unequal stakes a
blank requires pure abstention. A sufficiently persuasive history also requires a pure bet. -/
theorem plateau_iff (c σ : Rate) (hc : 0 < c.val) (hd : c.val < 1) (hs : σ.val ≤ 1-σ.val) (n : ℕ) :
    R.frontier S K hK c σ n = optimum (R.payoff allPolicies) c σ n ↔
      (R.a < R.b → S.safeK ≤ K) ∧ (R.ready σ n → S.limitK ≤ K) := by
  constructor
  · intro he
    refine ⟨fun hb => ?_,fun hr => R.needs_bet S K hK c σ hc n hr he⟩
    by_contra! h
    have hi := R.blind_negative S K hK hb h
    have ht := blank_loss (R.payoff (S.ref.ball K hK)) (R.payoff allPolicies)
      (Set.image_mono (fun _ hx => hx.1)) c σ n (1/2) (1/2)
    change (1-c.val)^n * ((R.payoff allPolicies).value half - _) ≤ optimum (R.payoff allPolicies) c σ n - R.frontier S K hK c σ n at ht
    rw [he,R.blind_all,sub_self] at ht
    exact (mul_pos (pow_pos (sub_pos.mpr hd) _) (sub_pos.mpr hi)).not_ge ht
  · rintro ⟨hb,hr⟩
    by_cases hp : R.ready σ n
    · rcases R.cost.eq_or_lt with he|he
      · exact R.fair_price S K hK he (hr hp) c σ n
      · exact R.plateau S hK (max_le (hr hp) (hb he)) c σ n
    have hv := not_lt.mp (mt (fun h => ((R.positive_iff σ hs c n).mp h).2) hp)
    apply (R.budget_upper S K hK c σ n).antisymm
    apply hv.trans
    rcases R.cost.eq_or_lt with he|he
    · simpa only [baseline,he,sub_self,mul_zero] using R.dominates_ref S hK c σ n
    · exact (R.blind_free S K hK (hb he)).symm.trans_le (V_base _ _ _ _ _ _)

end Stakes
end Goodhart
