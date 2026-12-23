import Pure.TransportConfidentRate
import Pure.TransportPriceBound

/-! One universal coefficient for all confidence levels through δ=1/4,
including the transition from constant-risk to exponentially small errors. -/
namespace TransportGame.Pool
open Real Controlled Categorical
noncomputable section

private theorem first_price {d ε : ℝ} (hd : 1 ≤ d) : priceL 1 d ε = scale d ε := by
  have dp : 0 ≤ d := by linarith
  have r : (d^2)^(1/3:ℝ) = d^(2/3:ℝ) := by
    rw [← rpow_natCast_mul dp]; norm_num
  unfold priceL goalScale scale
  rw [one_mul,one_mul,r,max_eq_right]
  exact le_trans (div_le_div_of_nonneg_right (by rw [one_le_sqrt]; exact hd) (sq_nonneg ε)) (le_max_right ..)

theorem all_confidence_lower : ∃ c : ℝ, 0 < c ∧ ∀ {X G D : Type} [Fintype X] [Nonempty X] [Fintype G]
    [Nonempty G] [Fintype D] [Nontrivial D] {e : Audit (X × Option G) D} {ε L B : ℝ},
    Categorical.Solves e ε (exp (-L)) B → 0 < ε → ε ≤ 1/4 → log 4 ≤ L →
    c * (Fintype.card X * priceL L (Fintype.card D) ε + priceL (Fintype.card G*L) (Fintype.card D) ε) ≤ B := by
  obtain ⟨a,pa,small⟩ := joint_lower
  obtain ⟨b,pb,big⟩ := confident_lower
  refine ⟨min (a/8) b,by positivity,?_⟩
  intro X G D _ _ _ _ _ _ e ε L B sol he le hl
  have p : 0 < L := (log_pos (by norm_num : (1:ℝ)<4)).trans_le hl
  have d : 1 ≤ (Fintype.card D:ℝ) := by exact_mod_cast Fintype.card_pos (α:=D)
  have k : 0 ≤ (Fintype.card G:ℝ) := by positivity
  have u : 0 ≤ Fintype.card X * priceL L (Fintype.card D) ε + priceL (Fintype.card G*L) (Fintype.card D) ε := by
    unfold priceL goalScale; positivity
  rcases le_total 8 L with l|l
  · exact (mul_le_mul_of_nonneg_right (min_le_right ..) u).trans (big sol he le l)
  have delta : exp (-L) ≤ 1/4 := by
    rw [exp_neg,← one_div]; apply one_div_le_one_div_of_le (by norm_num); exact (log_le_iff_le_exp (by norm_num)).mp hl
  have v := small sol he le delta
  have r := OneRow.price_scale p.le zero_le_one (by norm_num : (1:ℝ) ≤ 8) (zero_le_one.trans d) he (by linarith)
  rw [first_price d] at r
  have g := OneRow.price_scale (mul_nonneg k p.le) k (by norm_num : (1:ℝ) ≤ 8) (zero_le_one.trans d) he
    (by nlinarith only [mul_le_mul_of_nonneg_left l k])
  refine (mul_le_mul_of_nonneg_right (min_le_left ..) u).trans (le_trans ?_ v)
  unfold priceL at g ⊢
  unfold priceL at r
  linarith only [mul_le_mul_of_nonneg_left r (mul_nonneg pa.le (Nat.cast_nonneg (Fintype.card X))),mul_le_mul_of_nonneg_left g pa.le]

#print axioms all_confidence_lower
end
end TransportGame.Pool
