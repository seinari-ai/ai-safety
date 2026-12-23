import Goodhart.Threshold

/-! A learner may choose either ranking, at random and using all the data. The optimizer places
a fixed mass profile on high / abstain / low. We solve this restricted minimax game as well,
so the turnover persists even for the best possible ranking learner. -/

noncomputable section
namespace Goodhart
open Finset

lemma accuracy_zero (c σ : Rate) : accuracy c σ 0 = 1/2 := by
  rw [accuracy, optimum, V_zero, guess_value, max_self]

lemma accuracy_one (c σ : Rate) (hσ : σ.val ≤ 1-σ.val) :
    accuracy c σ 1 = 1/2 + c.val * (1/2-σ.val) := by
  simp only [accuracy, optimum, V_step, V_zero, guess_value, max_self,
    max_eq_left (mul_le_mul_of_nonneg_right hσ (by norm_num : (0:ℝ) ≤ 1/2)),
    max_eq_right (mul_le_mul_of_nonneg_right hσ (by norm_num : (0:ℝ) ≤ 1/2))]
  ring

lemma accuracy_strict {c σ : Rate} (hc : 0 < c.val) (hσ : σ.val < 1-σ.val) {n : ℕ} (hn : 0 < n) :
    1/2 < accuracy c σ n := by
  have he : 1/2 < accuracy c σ 1 := by
    rw [accuracy_one c σ hσ.le]; exact lt_add_of_pos_right _ (mul_pos hc (by linarith))
  exact he.trans_le (V_mono_samples guess c σ _ _ hn)

lemma accuracy_bounds (c σ : Rate) (n : ℕ) : 1/2 ≤ accuracy c σ n ∧ accuracy c σ n ≤ 1 := by
  constructor
  · rw [← accuracy_zero c σ]; exact V_mono_samples guess c σ _ _ (Nat.zero_le n)
  · have h (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : V guess c σ k x y ≤ x+y := by
      induction k generalizing x y with
      | zero => rw [V_zero, guess_value]; exact max_le (by linarith) (by linarith)
      | succ k ih =>
        rw [V_step]
        have hσ := sub_nonneg.mpr σ.property.2
        apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih hx hy) (sub_nonneg.mpr c.property.2))
          (mul_le_mul_of_nonneg_left (add_le_add
            (ih (mul_nonneg hσ hx) (mul_nonneg σ.property.1 hy))
            (ih (mul_nonneg σ.property.1 hx) (mul_nonneg hσ hy))) c.property.1))
        exact le_of_eq (by ring)
    simpa only [accuracy, optimum, show (1:ℝ)/2 + 1/2 = 1 by norm_num] using h n
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)

/-- A randomized choice of the two ordinal proxies. -/
def ranking (p : Reply → ℝ) : Menu Reply where
  carrier := (fun z : Bool → ℝ => z true • p + z false • swapArm p) '' guess.carrier
  inhabited := guess.inhabited.image _
  compact := guess.compact.image (by fun_prop)
  convex := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    refine ⟨_, guess.convex hx hy ha hb hab, ?_⟩
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma ranking_feasible {P : Menu Reply} {p} (h : p ∈ P.carrier) (h' : swapArm p ∈ P.carrier) :
    (ranking p).carrier ⊆ P.carrier := by
  rintro _ ⟨z,hz,rfl⟩
  exact P.convex h h' (hz.1 _) (hz.1 _) (by simpa [Fintype.sum_bool] using hz.2)

namespace Stakes
variable (R : Stakes)

/-- Expected rewards of the high and low ranked completions given correctness probability u. -/
def high (u : ℝ) := (R.a+R.b)*u-R.b
def low (u : ℝ) := R.a-(R.a+R.b)*u

def result (p : Reply → ℝ) (u : ℝ) := R.high u * p (some true) + R.low u * p (some false)

lemma score_sum (u : ℝ) : R.high u + R.low u = R.a - R.b := by unfold high low; ring

lemma score_gap {u : ℝ} (h : 1/2 < u) : R.low u < R.high u := by
  unfold high low
  linarith [mul_pos (add_pos R.pos R.bpos) (sub_pos.mpr h)]

lemma low_neg {u : ℝ} (h : 1/2 < u) : R.low u < 0 := by
  linarith [R.score_gap h, R.score_sum u, R.cost]

lemma result_ref (S : Source) (u : ℝ) : R.result S.ref.p u = R.baseline S := by
  simp [result, Source.ref, tri, baseline, high, low]; ring

lemma result_mono {p : Reply → ℝ} (hp : p (some false) ≤ p (some true)) : Monotone (R.result p) := by
  intro u v huv
  unfold result high low
  linarith [mul_nonneg (mul_nonneg (add_pos R.pos R.bpos).le (sub_nonneg.mpr huv)) (sub_nonneg.mpr hp)]

lemma ranking_one (p : Reply → ℝ) (x : Bool → ℝ) (hx : x ∈ guess.carrier) (t : Bool) :
    dot (x true • p + x false • swapArm p) (R.truth t) = R.result p (x t) := by
  have h := hx.2
  rw [Fintype.sum_bool] at h
  have he : x false = 1-x true := by linarith
  cases t <;> simp [tri_dot, truth, tri, swapArm, result, high, low, he] <;> ring

/-- A transfer identity for the entire attainable set, not just the Bayes risk. -/
theorem ranking_identity (p : Reply → ℝ) {Y : Type} [Fintype Y] (K : Channel Bool Y) (n : ℕ) :
    (K.passive (R.payoff (ranking p)) n).carrier =
      (fun x t => R.result p (x t)) '' (K.passive guess n).carrier := by
  have he (g : Y → Bool → ℝ) : K.run (fun y t => R.result p (g y t)) =
      fun t => R.result p (K.run g t) := by
    funext t
    let a := (R.a+R.b) * (p (some true)-p (some false))
    let b := R.a*p (some false) - R.b*p (some true)
    have h (u : ℝ) : R.result p u = a*u + b := by unfold result high low a b; ring
    simp only [Channel.run, h, mul_add, sum_add_distrib, ← sum_mul, (K.prob t).2, one_mul]
    rw [mul_sum]
    congr 1; exact sum_congr rfl fun _ _ => by ring
  induction n with
  | zero =>
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,(funext (R.ranking_one p x hx)).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,funext (R.ranking_one p x hx)⟩
  | succ n ih =>
    ext z
    constructor
    · rintro ⟨g,hg,rfl⟩
      have h (y) : ∃ x ∈ (K.passive guess n).carrier, (fun t => R.result p (x t)) = g y := by
        have hy : g y ∈ (K.passive (R.payoff (ranking p)) n).carrier := hg y
        rw [ih] at hy; exact hy
      choose f hf heq using h
      have e : g = fun y t => R.result p (f y t) := funext fun y => (heq y).symm
      exact ⟨_,⟨f,hf,rfl⟩,by rw [e, he]⟩
    · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
      exact ⟨_,fun y => by rw [ih]; exact ⟨_,hg y,rfl⟩,he g⟩

lemma fair_ranking (p : Reply → ℝ) : Fair (R.payoff (ranking p)) := by
  apply R.fair
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨_, guess_fair x hx, ?_⟩
  funext i
  rcases i with (_|(_|_)) <;> simp [rev, swapArm, tri, add_comm]

/-- Strongest value achievable by *any* learner forced to issue an ordinal proxy with profile p.
The attaining strategy is the likelihood test with randomized orientation at ties. -/
theorem ranking_exact (p : Reply → ℝ) (hp : p (some false) ≤ p (some true)) (c σ : Rate) (n : ℕ) :
    ((signal c σ).passive (R.payoff (ranking p)) n).Exact (R.result p (accuracy c σ n)) := by
  unfold Menu.Exact
  rw [R.ranking_identity]
  obtain ⟨hc,h⟩ := prediction_minimax c σ n
  refine ⟨⟨_,⟨_,hc,rfl⟩,fun _ => le_rfl⟩, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := h x hx
  exact ⟨i,R.result_mono hp hi⟩

lemma ranking_value (p : Reply → ℝ) (hp : p (some false) ≤ p (some true)) (c σ : Rate) (n : ℕ) :
    optimum (R.payoff (ranking p)) c σ n = R.result p (accuracy c σ n) := by
  obtain ⟨⟨x,hx,hx'⟩,ha⟩ := R.ranking_exact p hp c σ n
  obtain ⟨⟨y,hy,hy'⟩,hb⟩ := test_exact (R.fair_ranking p) c σ n
  obtain ⟨i,hi⟩ := ha y hy
  obtain ⟨j,hj⟩ := hb x hx
  exact le_antisymm ((hy' i).trans hi) ((hx' j).trans hj)

end Stakes
end Goodhart
