import Pure.TransportOneRow
import Pure.TransportJointPrice

/-! Closing the finite-clock arithmetic. The microstep resolution M is private
and affects neither the supplied/live cap nor the confidence price. -/
namespace TransportGame.Pool.OneRow
open Real Controlled Categorical
open scoped Classical
noncomputable section

def load (K z : ℝ) := 2048*(16400*√(K+2)+1026*√K+120*√z+32*√(K*z))

def funded (K d ε T z : ℝ) := load K z ≤ √T ∧ load K z * √T ≤ signal d ε T

def sound (G D : Type) [Fintype G] [Nonempty G] [Fintype D] [DecidableEq D] (ε : ℝ) :=
  ∀ (M T : ℕ) (z : ℝ), 4 ≤ (M:ℝ) → 1 ≤ z → z ≤ T → (Fintype.card G:ℝ) ≤ T →
    funded (Fintype.card G) (Fintype.card D) ε T z → (Fintype.card D:ℝ) ≤ M →
    (Fintype.card D+T+1:ℝ)*T/M ≤ exp (-z) → (Fintype.card D:ℝ)/(M:ℝ)^2 ≤ T*ε →
    ∀ (feed : (Fin (M*T) → D) → ℕ → D), (∀ u (i : Fin (M*T)), feed u i.val = u i) →
    ∀ (P : G → D → ℝ) (y : D → ℝ), (∀ g, P g ∈ stdSimplex ℝ D) → y ∈ stdSimplex ℝ D →
      (∀ q ∈ stdSimplex ℝ G, ε ≤ tv (fun a => ∑ g, q g*P g a) y) → idealAccept M T z feed P y ≤ 64*exp (-z)

private theorem fee_le {M T d : ℕ} (hm : 4 ≤ (M:ℝ)) (ht : 1 ≤ (T:ℝ)) :
    Reserve.fee M (M*T) d ≤ (d+T+1:ℝ)*T/M := by
  have mp : 0 < (M:ℝ) := by linarith
  unfold Reserve.fee Reserve.intensity
  push_cast; field_simp
  have h := mul_le_mul_of_nonneg_right hm (show 0 ≤ ((d:ℝ)+T+1)*T by positivity)
  nlinarith only [h,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) T),Nat.cast_nonneg (α:=ℝ) T,Nat.cast_nonneg (α:=ℝ) d]

private theorem risk (L : ℝ) : 67*exp (-(L+6)) ≤ exp (-L) := by
  have e : 67 ≤ exp 6 := by
    have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) (show 5/2 ≤ exp 1 by linarith [exp_one_gt_d9]) 6
    rw [← exp_nat_mul] at a; norm_num at a; linarith
  apply (mul_le_mul_of_nonneg_right e (exp_pos (-(L+6))).le).trans_eq
  rw [← exp_add]; congr 1; ring

variable {X G D : Type} [Subsingleton X] [Fintype G] [Nonempty G] [Fintype D] [DecidableEq D]
    [Nonempty D] {ε L : ℝ}

theorem upper (x : X) (he : 0 < ε) (le : ε ≤ 1/4) (hl : 1 ≤ L) (far : sound G D ε) :
    let T := ⌈priceL ((load (Fintype.card G) (L+6))^2) (Fintype.card D) ε⌉₊
    ∃ e : Experiment (X × Option G) D (12*T), Categorical.Solves (Categorical.bounded e) ε (exp (-L)) (12*(T:ℝ)) := by
  let z := L+6
  let K : ℝ := Fintype.card G
  let d : ℝ := Fintype.card D
  let T := ⌈priceL ((load K z)^2) d ε⌉₊
  have pk : 1 ≤ K := by unfold K; exact_mod_cast Fintype.card_pos (α:=G)
  have hz : 1 ≤ z := by unfold z; linarith
  have a : 0 < K*z := mul_pos (by linarith) (by linarith)
  have cap : priceL ((load K z)^2) d ε ≤ T := Nat.le_ceil _
  have ap : 0 < load K z := by unfold load; positivity
  have e : (load K z)^2 ≤ T := by
    have low : (load K z)^2 ≤ (load K z)^2/ε^2 := (le_div_iff₀ (by positivity)).mpr
      (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith))
    exact (low.trans (le_max_left ..)).trans cap
  have big : K*z ≤ T := by
    have r : √(K*z) ≤ load K z := by unfold load; linarith only [sqrt_nonneg (K+2),sqrt_nonneg K,sqrt_nonneg z,sqrt_nonneg (K*z)]
    simpa only [sq_sqrt a.le] using (pow_le_pow_left₀ (sqrt_nonneg _) r 2).trans e
  have kt := (le_mul_of_one_le_right (by linarith : 0 ≤ K) hz).trans big
  have zt := (le_mul_of_one_le_left (by linarith : 0 ≤ z) pk).trans big
  have ut := hz.trans zt
  have tp := zero_lt_one.trans_le ut
  have pay : funded K d ε T z := by
    have dp : 0 < d := by unfold d; positivity
    have l := (price_iff_signal (by positivity) dp he tp).mp cap
    rw [sqrt_mul (sq_nonneg _),sqrt_sq ap.le] at l
    exact ⟨le_sqrt_of_sq_le e,l⟩
  obtain ⟨M,hi⟩ := exists_nat_gt (max (max 4 d) (max ((d+T+1)*T/exp (-z)) (d/(T*ε))))
  rw [max_lt_iff,max_lt_iff,max_lt_iff] at hi
  obtain ⟨⟨hm,hd⟩,hprice,hround⟩ := hi
  have mp : 0 < (M:ℝ) := by linarith
  have price : (d+T+1)*T/M ≤ exp (-z) := by rw [div_le_iff₀ mp,mul_comm (exp (-z))]; exact (div_lt_iff₀ (exp_pos _)).mp hprice |>.le
  have rounding : d/(M:ℝ)^2 ≤ T*ε := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < (T:ℝ)*ε)).mp hround).le.trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  let feed := fun (u : Fin (M*T) → D) j => if h : j < M*T then u ⟨j,h⟩ else Classical.choice (inferInstance : Nonempty D)
  have hf (u : Fin (M*T) → D) (i : Fin (M*T)) : feed u i.val = u i := by simp [feed,i.isLt]
  have fee := (fee_le (d:=Fintype.card D) hm.le ut).trans price
  have r : 67*exp (-z) ≤ exp (-L) := risk L
  exact solve x (by linarith : 1 ≤ (M:ℝ)) hz zt feed hf (far M T z hm.le hz zt kt pay hd.le price rounding feed hf)
    (by linarith only [r,fee,exp_pos (-z)]) (by linarith only [r,fee])

#print axioms upper
end
end TransportGame.Pool.OneRow
