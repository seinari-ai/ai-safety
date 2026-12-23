import Pure.TransportOneRowRate

/-! The literal price in the stopped lower bound also bounds the fixed depth. -/
namespace TransportGame.Pool.OneRow
open Real Controlled
noncomputable section

theorem price_scale {a b c d ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) (hd : 0 ≤ d)
    (he : 0 < ε) (h : a ≤ c*b) : priceL a d ε ≤ c*priceL b d ε := by
  have cp : 0 ≤ c := by linarith
  unfold priceL goalScale
  rw [mul_max_of_nonneg _ _ cp,mul_max_of_nonneg _ _ cp]
  refine max_le_max ?_ (max_le_max ?_ ?_) <;> rw [← mul_div_assoc] <;> apply div_le_div_of_nonneg_right _ (by positivity)
  · exact h
  · have b := mul_le_mul_of_nonneg_right h (sq_nonneg d)
    rw [mul_assoc] at b
    apply (rpow_le_rpow (by positivity) b (by norm_num : (0:ℝ) ≤ 1/3)).trans
    rw [mul_rpow cp (by positivity)]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le hc (by norm_num)) (by positivity)
  · have v := mul_le_mul_of_nonneg_right h hd
    rw [mul_assoc] at v
    apply (sqrt_le_sqrt v).trans
    rw [sqrt_mul cp]
    exact mul_le_mul_of_nonneg_right (by rw [sqrt_le_iff]; constructor <;> nlinarith) (by positivity)

variable {X G D : Type} [Subsingleton X] [Fintype G] [Nonempty G] [Fintype D] [DecidableEq D]
    [Nonempty D] {ε L : ℝ}

theorem fixed_price (x : X) (he : 0 < ε) (le : ε ≤ 1/4) (hl : 1 ≤ L) (far : sound G D ε) :
    ∃ k : ℕ, (k:ℝ) ≤ 10^17*priceL (Fintype.card G*L) (Fintype.card D) ε ∧
      ∃ e : Experiment (X × Option G) D k, Categorical.Solves (Categorical.bounded e) ε (exp (-L))
        (10^17*priceL (Fintype.card G*L) (Fintype.card D) ε) := by
  let K : ℝ := Fintype.card G
  let d : ℝ := Fintype.card D
  let T := ⌈priceL ((load K (L+6))^2) d ε⌉₊
  have hk : 1 ≤ K := by unfold K; exact_mod_cast Fintype.card_pos (α:=G)
  have hd : 0 ≤ d := by unfold d; positivity
  have kp : 0 < K := by linarith
  have lp : 0 < L := by linarith
  have size : (load K (L+6))^2 ≤ (6*10^15:ℝ)*(K*L) := by
    have k := le_mul_of_one_le_right kp.le hl
    have l := le_mul_of_one_le_left lp.le hk
    have a : √(K+2) ≤ 2*√(K*L) := by
      apply le_of_sq_le_sq _ (by positivity); rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]; linarith
    have b : √(L+6) ≤ 3*√(K*L) := by
      apply le_of_sq_le_sq _ (by positivity); rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]; linarith
    have c : √(K*(L+6)) ≤ 3*√(K*L) := by
      apply le_of_sq_le_sq _ (by positivity); rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]; linarith
    have u : load K (L+6) ≤ 71000000*√(K*L) := by
      unfold load; linarith only [a,b,c,sqrt_le_sqrt k,sqrt_nonneg (K*L)]
    refine (pow_le_pow_left₀ (by unfold load; positivity) u 2).trans ?_
    rw [mul_pow,sq_sqrt (by positivity)]; linarith only [mul_pos kp lp]
  have scaled := price_scale (sq_nonneg _) (mul_pos kp lp).le (by norm_num) hd he size
  have base : 1 ≤ priceL (K*L) d ε := by
    refine le_trans ?_ (le_max_left ..)
    rw [le_div_iff₀ (by positivity)]; nlinarith [one_le_mul_of_one_le_of_one_le hk hl]
  have ceil : (T:ℝ) < priceL ((load K (L+6))^2) d ε+1 := Nat.ceil_lt_add_one (by unfold priceL goalScale; positivity)
  have cap : 12*(T:ℝ) ≤ 10^17*priceL (K*L) d ε := by linarith only [base,scaled,ceil]
  obtain ⟨e,h⟩ := upper x he le hl far
  refine ⟨12*T,by simpa using cap,e,?_,?_⟩
  · intro P y hw fit; obtain ⟨a,b,c⟩ := h.yes P y hw fit; exact ⟨a,b.trans cap,c⟩
  · intro P y hw sep; obtain ⟨a,b,c⟩ := h.no P y hw sep; exact ⟨a,b.trans cap,c⟩

#print axioms fixed_price
end
end TransportGame.Pool.OneRow
