import Pure.TransportPrice
import Pure.TransportOddsPrior
import Pure.TransportGoalRate
import Pure.TransportHardEmbed

/-! Sharp one-row two-sample hard prior and the resulting lower bound on
expected calls of arbitrary stopped common-mixture audits. -/
namespace TransportGame.Pool
open Real Categorical
open scoped Classical
noncomputable section

theorem unequal_prior : ∃ c : ℝ, 0 < c ∧ ∀ (D : Type) [Fintype D] [Nontrivial D]
    (K ε : ℝ) (T h : ℕ), 1 ≤ K → K ≤ (↑(Fintype.card D / 2 : ℕ):ℝ) → 0 < ε → ε ≤ 1/4 →
    (T:ℝ) ≤ c * goalScale K (Fintype.card D) ε → (h:ℝ) ≤ 16*T/K →
    ∃ (m : ℕ) (w : Fin m → ℝ) (p q : Fin m → D → ℝ) (flip : D → D),
      Unequal w p q flip T h ε (1/4) := by
  obtain ⟨c,hc,rate⟩ := Odds.rateK
  refine ⟨c,hc,?_⟩
  intro D d nt K ε T h hk kn he le cap thin
  let k := Fintype.card D / 2
  let N := (k:ℝ)
  have two := Fintype.one_lt_card (α := D)
  have a : 1 ≤ N := hk.trans kn
  have b : N ≤ Fintype.card D := by unfold N; exact_mod_cast (show k ≤ Fintype.card D by unfold k; omega)
  have l : (Fintype.card D:ℝ) ≤ 3*N := by unfold N; exact_mod_cast (show Fintype.card D ≤ 3*k by unfold k; omega)
  obtain ⟨t,st,tu,time,time',tiny,tr,small⟩ := rate _ N K ε T h a b l hk kn he le cap thin
  have size : Fintype.card (Fin k × Bool) ≤ Fintype.card D := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; unfold k; omega
  have z := Odds.unequal_bins (I := Fin k) a (by simp [N]) rfl st tu he le
    (n := 512*T) (r := 512*h) (by push_cast; exact time) (by push_cast; exact time')
    (by push_cast; exact tiny) (by push_cast; exact tr) (by push_cast; exact small) rfl
    (T := T) (h := h) le_rfl le_rfl
  exact z.embed size

theorem hard_prior : ∃ c : ℝ, 0 < c ∧ ∀ (D : Type) [Fintype D] [Nontrivial D] (ε : ℝ),
    0 < ε → ε ≤ 1/4 → ∃ (m : ℕ) (w : Fin m → ℝ) (p q r : Fin m → D → ℝ),
    TwoSample w p q r ⌊c * scale (Fintype.card D) ε⌋₊ ε (1/4) := by
  obtain ⟨c,hc,prior⟩ := unequal_prior
  refine ⟨c,hc,?_⟩
  intro D d nt ε he le
  let h := ⌊c * scale (Fintype.card D) ε⌋₊
  have two := Fintype.one_lt_card (α := D)
  have a : (1:ℝ) ≤ (↑(Fintype.card D / 2 : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card D / 2 by omega)
  have eq : goalScale 1 (Fintype.card D) ε = scale (Fintype.card D) ε := by
    unfold goalScale scale; rw [one_mul,one_mul,← Real.rpow_natCast_mul (by positivity : 0 ≤ (Fintype.card D:ℝ))]
    push_cast; ring_nf
  obtain ⟨i,w,p,q,g,H⟩ := prior D 1 ε h h le_rfl a he le (by rw [eq]; exact Nat.floor_le (by unfold scale; positivity))
    (by linarith [Nat.cast_nonneg (α := ℝ) h])
  exact ⟨i,w,p,p,q,H.equal⟩

#print axioms unequal_prior
theorem sample_lower : ∃ c : ℝ, 0 < c ∧ ∀ {X G D : Type} [Fintype X] [Fintype G] [Nonempty G]
    [Fintype D] [Nontrivial D] {e : Audit (X × Option G) D} {ε δ B : ℝ},
    Solves e ε δ B → 0 < ε → ε ≤ 1/4 → δ ≤ 1/4 →
    c * Fintype.card X * scale (Fintype.card D) ε ≤ B := by
  obtain ⟨c,hc,prior⟩ := hard_prior
  refine ⟨c/4,by positivity,?_⟩
  intro X G D _ _ _ _ _ e ε δ B sol he le hd
  obtain ⟨m,w,p,q,r,H⟩ := prior D ε he le
  have z := prior_lower sol H
  let v := c * scale (Fintype.card D) ε
  have lo : v ≤ (⌊v⌋₊:ℝ)+1 := (Nat.lt_floor_add_one v).le
  have hi : 1/4 ≤ 1-2*δ-1/4 := by linarith
  refine le_trans ?_ z
  have t := mul_le_mul (mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (α := ℝ) (Fintype.card X))) hi
    (by norm_num) (by positivity)
  unfold v at t; linarith only [t]

#print axioms hard_prior
#print axioms sample_lower
end
end TransportGame.Pool
