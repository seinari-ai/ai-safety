import Pure.StateMinimax

namespace Controlled.State
open Filter Topology Machine Coin Real
noncomputable section
variable {ε : ℝ}

private theorem slack {a b c : ℝ} (l : a < c) (r : c < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ a < c / (1+δ)^2 ∧ c / (1-δ)^2 < b := by
  have u : Tendsto (fun i : ℕ => 1 / ((i:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have f := (tendsto_const_nhds (x:=c)).div ((u.const_add 1).pow 2) (by norm_num)
  have g := (tendsto_const_nhds (x:=c)).div ((u.const_sub 1).pow 2) (by norm_num)
  simp only [add_zero,sub_zero,one_pow,div_one] at f g
  obtain ⟨i,h,p,q⟩ := ((u.eventually_lt_const (by norm_num : (0:ℝ)<1)).and
    ((f.eventually_const_lt l).and (g.eventually_lt_const r))).exists
  exact ⟨1/((i:ℝ)+1),by positivity,h,p,q⟩

/-- State spaces and warm-up policies can vary with the signal. A single
KL orientation suffices because the cost is the worse expected duration. -/
theorem observable_limit {A : Type} {S U : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (U i)]
    {P : ∀ i, Machine A Bool (S i)} {Q : ∀ i, Machine A Bool (U i)}
    {τ : ℕ → ℝ} (tends : Tendsto τ atTop (𝓝 0))
    (witness : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ (D : ℕ → ℕ) (b : ℕ → ℝ),
      Tendsto (fun i => (τ i)^2 * (D i : ℝ)) atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, Observable (P i) (Q i) (D i) (τ i) δ (b i))
    (he : 0 < ε) (hf : ε < 1/2) :
    Tendsto (fun i => (τ i)^2 * minimax (P i) (Q i) ε) atTop
      (𝓝 ((1-2*ε)*log ((1-ε)/ε)/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨δ,p,q,l,r⟩ := slack (show constant ε - η < constant ε by linarith)
    (show constant ε < constant ε + η by linarith)
  obtain ⟨D,B,dlim,blim,w⟩ := witness δ p q
  have a := (((blim.div_const 2).const_sub (constant ε)).mul
    ((tends.const_mul (1+δ)).const_sub 1)).div_const ((1+δ)^2)
  simp only [zero_div,mul_zero,sub_zero,mul_one] at a
  have c := tends.const_mul (1-δ)
  rw [mul_zero] at c
  have b := dlim.add ((envelope_limit he hf c).div_const ((1-δ)^2))
  rw [zero_add] at b
  filter_upwards [w,a.eventually_const_lt l,b.eventually_lt_const r] with i h u v
  have z := bounds h p q he hf
  rw [Real.dist_eq,abs_lt]
  change _ < _ - constant ε ∧ _ - constant ε < _
  constructor <;> linarith only [u.trans_le z.1,z.2.trans_lt v]

#print axioms observable_limit
end
end Controlled.State
