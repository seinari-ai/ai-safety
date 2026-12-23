import Pure.TransportConfidentPrior
import Pure.TransportGoalClip
import Pure.TransportGoalLower

namespace TransportGame.Pool
open Real Categorical
noncomputable section

private theorem chargeL {K L d N ε B c m : ℝ} (pk : 1 ≤ K) (pl : 8 ≤ L)
    (pd : 0 < d) (dn : d ≤ 3*N) (he : 0 < ε) (le : ε ≤ 1/4) (pc : 0 < c) (pm : 0 < m)
    (bin : m*(K*L/ε^2)/16 ≤ B)
    (hard : ∀ T : ℕ, K*L ≤ N → (T:ℝ) ≤ c * goalScale (K*L) d ε → L ≤ T → m*(T+1)/16 ≤ B) :
    min c (1/2)/16 * (m*priceL (K*L) d ε) ≤ B := by
  have p := zero_lt_one.trans_le pk
  have q : 0 < L := by linarith
  have f := min_le_left c (1/2:ℝ)
  have g := min_le_right c (1/2:ℝ)
  have n : 0 ≤ goalScale (K*L) d ε := by unfold goalScale; positivity
  unfold priceL
  rw [mul_max_of_nonneg _ _ pm.le,mul_max_of_nonneg _ _ (by positivity)]
  refine max_le (le_trans ?_ bin) ?_
  · linarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ m*(K*L/ε^2) by positivity),show 0 ≤ m*(K*L/ε^2) by positivity]
  by_cases kn : K*L ≤ N
  · let T := ⌊c * goalScale (K*L) d ε⌋₊
    have u : c * goalScale (K*L) d ε < (T:ℝ)+1 := Nat.lt_floor_add_one _
    have a := mul_le_mul_of_nonneg_right f n
    apply le_trans (b := m*(T+1)/16)
    · linarith only [mul_le_mul_of_nonneg_left (a.trans u.le) pm.le]
    by_cases lt : L ≤ T
    · exact hard T kn (Nat.floor_le (by positivity)) lt
    have b : (T:ℝ)+1 ≤ K*L/ε^2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      have z : ε^2 ≤ 1/2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right pk q.le,mul_le_mul_of_nonneg_left z (show 0 ≤ (T:ℝ)+1 by positivity)]
    exact le_trans (by gcongr) bin
  · have a := high_K (mul_pos p q) pd (by linarith) he le
    have b := mul_le_mul g a n (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left b pm.le,bin]

theorem confident_lower : ∃ c : ℝ, 0 < c ∧ ∀ {X G D : Type} [Fintype X] [Nonempty X] [Fintype G]
    [Nonempty G] [Fintype D] [Nontrivial D] {e : Audit (X × Option G) D} {ε L B : ℝ},
    Categorical.Solves e ε (exp (-L)) B → 0 < ε → ε ≤ 1/4 → 8 ≤ L →
    c * (Fintype.card X * priceL L (Fintype.card D) ε + priceL (Fintype.card G*L) (Fintype.card D) ε) ≤ B := by
  obtain ⟨c,pc,prior⟩ := confident_prior
  refine ⟨min c (1/2)/16/2,by positivity,?_⟩
  intro X G D _ _ _ _ _ _ e ε L B sol he le hl
  let K := (Fintype.card G:ℝ)
  let m := (Fintype.card X:ℝ)
  have pk : 1 ≤ K := by unfold K; exact_mod_cast Fintype.card_pos (α:=G)
  have p := zero_lt_one.trans_le pk
  have pm : 0 < m := by unfold m; positivity
  have pd : (0:ℝ) < Fintype.card D := by positivity
  have dn : (Fintype.card D:ℝ) ≤ 3*↑(Fintype.card D / 2 : ℕ) := by
    have z := Fintype.one_lt_card (α:=D)
    exact_mod_cast (show Fintype.card D ≤ 3*(Fintype.card D / 2) by omega)
  have hd : exp (-L) ≤ 1/4 := by
    rw [exp_neg,← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp L])
  have bin := Categorical.sample_lower sol he le (exp_pos _) hd
  rw [exp_neg,one_div,inv_inv,log_exp] at bin
  change (m+K)*L/(16*ε^2) ≤ B at bin
  have pl : 0 < L := by linarith
  have r := chargeL (K:=1) (B:=B) (by norm_num) hl pd dn he le pc pm (by
    apply le_trans _ bin; field_simp; nlinarith [mul_pos p pl])
  have g := chargeL (B:=B) pk hl pd dn he le pc (m:=1) (by norm_num) (by
    apply le_trans _ bin; field_simp; nlinarith [mul_pos pm pl])
  have rr := r (by
    intro T kn cap lt
    obtain ⟨_,_,_,_,_,H⟩ := prior D 1 L ε T T le_rfl hl kn he le cap (by rw [div_one]; linarith) lt
    exact H.rows sol hl rfl)
  have gg := g (by
    intro T kn cap lt
    let h := ⌊16*(T:ℝ)/K⌋₊
    obtain ⟨_,_,_,_,_,H⟩ := prior D K L ε T h pk hl kn he le cap (Nat.floor_le (by positivity)) lt
    rw [one_mul]; apply H.lower sol hl rfl
    have t : 16*(T:ℝ)/K < (h:ℝ)+1 := Nat.lt_floor_add_one _
    change (T:ℝ) ≤ K*(h+1)/16
    linarith only [(div_lt_iff₀ p).mp t])
  simp only [one_mul] at rr gg
  unfold m at rr; unfold K at gg
  linarith only [rr,gg]

#print axioms confident_lower
end
end TransportGame.Pool
