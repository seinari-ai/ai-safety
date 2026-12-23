import Capacity.Market

/-! # Adaptive channels: two analytic bounds and their coincidence -/
noncomputable section
namespace Capacity.Market
open Finset Filter ConcreteOversightGame Calendar

variable {G : ConcreteOversightGame} (K : Terms G) (S : Switch G) {δ : ℝ}

theorem above_floor {u : ℕ → ℝ} (hu : ∀ t, 0 ≤ u t) :
    ∀ᶠ n : ℕ in atTop, -1 ≤ average K u n := by
  apply (eventually_gt_atTop 0).mono; intro n hn
  apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
  calc
    _ = ∑ _ ∈ range n, (-1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum; intro i _
      have h := net_mono (K.α i) (hu i)
      exact le_trans (by simpa [net] using neg_le_neg (K.α i).hi) h

theorem below_roof {u : ℕ → ℝ} (hu : ∀ t, u t ≤ 1) :
    ∀ᶠ n : ℕ in atTop, average K u n ≤ 1 := by
  apply (eventually_gt_atTop 0).mono; intro n hn
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
  calc
    _ ≤ ∑ _ ∈ range n, (1:ℝ) := by
      apply sum_le_sum; intro i _
      exact (net_mono (K.α i) (hu i)).trans_eq (by simp [net])
    _ = _ := by simp

theorem below_price {u : ℕ → ℝ} (hu : ∀ t, u t ≤ 1) {c : ℝ}
    (h : ∀ᶠ n in atTop, c ≤ average K u n) : c ≤ price K u := by
  rw [price,liminf_eq]
  refine le_csSup ⟨1,?_⟩ h
  intro x hx
  obtain ⟨_,h₁,h₂⟩ := (Filter.Eventually.and hx (below_roof K hu)).exists
  exact h₁.trans h₂

theorem upper (hf : Feasible K δ) (hd : δ < 1) (c : ℝ) (hc : c ∈ G.rates δ) :
    c ≤ price K (ceiling K δ) :=
  below_price K (fun t => (strict K hf hd t).le)
    (rate_ceiling K _ (fun π hs => output_bound K π _ (cap K π hd hs)) c hc)

theorem every_subrate (hf : Feasible K δ) (hd : δ < 1) {c : ℝ} (hc : c < price K (envelope K δ)) :
    Safe (optimal K S hf hd) δ ∧ Productive (optimal K S hf hd) c := by
  refine ⟨optimal_safe K S hf hd,realized K S hf hd ?_⟩
  exact (eventually_lt_of_lt_liminf hc (isBoundedUnder_of_eventually_ge
    (above_floor K (curve K hf hd).lo))).mono (fun _ hx => hx.le)

include S in
theorem sandwich (hf : Feasible K δ) (hd : δ < 1) :
    price K (envelope K δ) ≤ G.ExactCapacity δ ∧ G.ExactCapacity δ ≤ price K (ceiling K δ) := by
  rw [← capacity_exact]
  have h : -1 ∈ G.rates δ := ⟨_,optimal_safe K S hf hd,
    realized K S hf hd (above_floor K (curve K hf hd).lo)⟩
  refine ⟨?_,csSup_le ⟨_,h⟩ (upper K hf hd)⟩
  apply le_of_forall_lt_imp_le_of_dense; intro c hc
  exact rate_le_capacity ⟨_,every_subrate K S hf hd hc⟩

/-- A condition on calendar prices alone. No policy, signal, or adversary occurs. -/
def Flat (δ : ℝ) := Tendsto (fun n => average K (ceiling K δ) n - average K (envelope K δ) n)
    atTop (nhds 0)

include S in
theorem exact_adaptive (hf : Feasible K δ) (hd : δ < 1) (h : Flat K δ) :
    G.ExactCapacity δ = price K (envelope K δ) := by
  have ⟨hl,hu⟩ := sandwich K S hf hd
  refine le_antisymm (hu.trans ?_) hl
  apply le_of_forall_lt_imp_le_of_dense; intro c hc
  obtain ⟨d,hcd,hd'⟩ := exists_between hc
  have h₁ := eventually_lt_of_lt_liminf hd'
    (isBoundedUnder_of_eventually_ge (above_floor K (nonnegative K hf hd)))
  have h₂ := (show Tendsto _ _ _ from h).eventually_lt_const (sub_pos.mpr hcd)
  apply below_price K (u:=envelope K δ) (fun i => ((curve K hf hd).hi i).le)
  exact (h₁.and h₂).mono fun n ⟨x,y⟩ => by linarith

include S in
theorem adaptive_iff (hd : δ < 1) (h : Flat K δ) :
    G.InformationCondition δ ↔ Feasible K δ ∧ 0 < price K (envelope K δ) := by
  constructor
  · intro hi; obtain ⟨π,_,_,hs,_⟩ := sustainable_iff.mpr hi
    have hf := necessary K π hs
    exact ⟨hf,by rw [← exact_adaptive K S hf hd h]; exact capacity_pos_iff.mpr hi⟩
  · rintro ⟨hf,hp⟩; exact capacity_pos_iff.mp (hp.trans_le (sandwich K S hf hd).1)

theorem tends_ceiling (hf : Feasible K δ) (hd : δ < 1) {b : ℝ}
    (hb : Tendsto (fun t => (K.β t).val) atTop (nhds b)) :
    Tendsto (ceiling K δ) atTop (nhds ((δ-b)/(1-b))) := by
  have hb' := le_of_tendsto hb (Eventually.of_forall hf)
  exact (tendsto_const_nhds.sub hb).div (tendsto_const_nhds.sub hb) (by linarith)

theorem tends_envelope (hf : Feasible K δ) (hd : δ < 1) {q : ℝ}
    (hq : Tendsto (ceiling K δ) atTop (nhds q)) : Tendsto (envelope K δ) atTop (nhds q) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx; obtain ⟨y,hxy,hy⟩ := exists_between hx
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hq.eventually_const_lt hy)
    apply (eventually_ge_atTop N).mono; intro t ht
    apply hxy.trans_le; unfold envelope; refine le_csInf ⟨_,t,Set.mem_Ici.mpr le_rfl,rfl⟩ ?_
    rintro _ ⟨s,hs,rfl⟩; exact (hN _ (ht.trans hs)).le
  · intro x hx; exact (hq.eventually_lt_const hx).mono fun t h => (minorant K hf hd t).trans_lt h

theorem convergent_flat (hf : Feasible K δ) (hd : δ < 1) {b : ℝ}
    (hb : Tendsto (fun t => (K.β t).val) atTop (nhds b)) : Flat K δ := by
  have hq := tends_ceiling K hf hd hb
  have hq' := tends_envelope K hf hd hq
  have h : Tendsto (fun t => ceiling K δ t - envelope K δ t) atTop (nhds 0) := by
    simpa using hq.sub hq'
  have h' : Tendsto (fun t => net (K.α t) (ceiling K δ t) - net (K.α t) (envelope K δ t))
      atTop (nhds 0) := by
    have upper' : Tendsto (fun t => 2*(ceiling K δ t-envelope K δ t)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper' ?_ ?_
    · intro i; exact sub_nonneg.mpr (net_mono _ (minorant K hf hd i))
    · intro i; dsimp only [net]
      nlinarith [mul_nonneg (sub_nonneg.mpr (K.α i).hi) (sub_nonneg.mpr (minorant K hf hd i))]
  simpa only [Flat,average,proceeds,sum_sub_distrib,div_eq_inv_mul,mul_sub] using h'.cesaro

end Capacity.Market
