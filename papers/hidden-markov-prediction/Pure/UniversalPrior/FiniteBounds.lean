import Pure.UniversalPrior.FinitePeriod

/-! For every aligned cylinder there are two positive continuations
through the stochastic row, with different bits there. At least one is
excluded by any single longer word. This includes periodic classes. -/
namespace UniversalPrior.FiniteState
open Filter Weak MeasureTheory
open scoped Topology
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

private theorem uniform_min : ∃ N : ℕ, ∀ t b, 0 < c.step t b → 1/(2:ℝ)^N ≤ c.step t b := by
  have hv : Tendsto (fun n : ℕ => 1/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply Eventually.exists (f := atTop)
  refine eventually_all.mpr fun t => eventually_all.mpr fun b => ?_
  by_cases h : 0 < c.step t b
  · exact (hv.eventually_lt_const h).mono fun _ hn _ => hn.le
  · exact Eventually.of_forall fun _ hp => (h hp).elim

theorem lower {L : ℕ} (hb : ∀ t b, 0 < c.step t b → 1/(2:ℝ)^L ≤ c.step t b)
    (y : Word) (hy : 0 < law c y) : 1/(2:ℝ)^(L*y.length) ≤ law c y := by
  induction y using List.reverseRecOn with
  | nil => simp
  | append_singleton y b ih =>
    rw [law_step] at hy ⊢
    have h := pos_of_mul_pos_left hy ((source c).nonneg _)
    have hp := pos_of_mul_pos_right hy (step_nonneg _ _ _)
    rw [List.length_append,List.length_singleton,Nat.mul_succ,add_comm,pow_add,← one_div_mul_one_div]
    exact mul_le_mul (hb _ _ h) (ih hp) (by positivity) h.le

theorem lower_append {L : ℕ} (hb : ∀ t b, 0 < c.step t b → 1/(2:ℝ)^L ≤ c.step t b)
    (y z : Word) (hp : 0 < law c (y++z)) : 1/(2:ℝ)^(L*z.length) * law c y ≤ law c (y++z) := by
  rw [law_append] at hp ⊢
  exact mul_le_mul_of_nonneg_right (lower (fromState c (state c y)) hb z (pos_of_mul_pos_left hp ((source c).nonneg y)))
    ((source c).nonneg y)

private theorem shrink {r : S} (hs : Recurrent (fromState c r)) {D B L : ℕ} (hB : BridgeTo c r D B)
    (hb : ∀ t b, 0 < c.step t b → 1/(2:ℝ)^L ≤ c.step t b)
    (x y : Word) (hxy : x <+: y) (hlen : x.length+B < y.length) (ha : D ∣ x.length+B) :
    law c y ≤ (1-1/(2:ℝ)^(L*(B+1))) * law c x := by
  have sub := sub_cyl hxy
  by_cases hp : 0 < law c x
  · obtain ⟨z,hz,hu,he⟩ := hB x hp ha
    let u := x++z
    have hu' : u.length < y.length := by simp [u,hz,hlen]
    let b := !y[u.length]
    have hpos : 0 < law c (x++(z++[b])) := by
      rw [← List.append_assoc,law_step,he]; exact mul_pos (hs.split _) hu
    have hq := lower_append c hb x (z++[b]) hpos
    rw [List.length_append,List.length_singleton,hz,← List.append_assoc] at hq
    have hd : Disjoint (Weak.cyl y) (Weak.cyl (u++[b])) := by
      refine Set.disjoint_left.mpr fun α hy ht => ?_
      have h := (cyl_iff.mp hy u.length hu').symm.trans (cyl_iff.mp ht u.length (by simp))
      simp [b] at h
    have m := measureReal_mono (μ := coin c) (Set.union_subset sub
      (sub_cyl (show x <+: u++[b] from (List.prefix_append x z).trans (List.prefix_append _ _))))
    rw [measureReal_union hd (cyl_clopen _).isOpen.measurableSet,cyl_mass,cyl_mass,cyl_mass] at m
    unfold u at m; linarith only [m,hq]
  · have h := measureReal_mono (μ := coin c) sub
    rw [cyl_mass,cyl_mass] at h
    rw [le_antisymm (le_of_not_gt hp) ((source c).nonneg _),mul_zero]
    exact h.trans (le_of_not_gt hp)

private theorem decay {r : S} (hs : Recurrent (fromState c r)) {D B L : ℕ} (hD : 0 < D) (hB : BridgeTo c r D B) (hDB : D ∣ B)
    (hb : ∀ t b, 0 < c.step t b → 1/(2:ℝ)^L ≤ c.step t b)
    (m : ℕ) (y : Word) (hy : y.length = (B+D)*m) :
    law c y ≤ (1-1/(2:ℝ)^(L*(B+1)))^m := by
  induction m generalizing y with
  | zero => simp at hy; simp [hy]
  | succ m ih =>
    rw [Nat.mul_succ] at hy
    let x := y.take ((B+D)*m)
    have len : x.length = (B+D)*m := by rw [List.length_take,min_eq_left (by omega)]
    have hl : D ∣ x.length+B := by
      rw [len]; exact dvd_add (dvd_mul_of_dvd_left (dvd_add hDB (dvd_refl _)) _) hDB
    rw [pow_succ']
    refine (shrink c hs hB hb x y (List.take_prefix _ _) (by omega) hl).trans ?_
    exact mul_le_mul_of_nonneg_left (ih _ len) (sub_nonneg.mpr (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))))

theorem bounds_to {r : S} (hs : Recurrent (fromState c r)) {D B : ℕ} (hD : 0 < D) (hd : D ∣ B) (hB : BridgeTo c r D B) : ∃ L : ℕ, 0 < L ∧
    (∀ t b, 0 < c.step t b → 1/(2:ℝ)^L ≤ c.step t b) ∧
    (∀ y, 0 < law c y → 1/(2:ℝ)^(L*y.length) ≤ law c y) ∧
    (∀ y d, y.length = L*d → law c y ≤ 1/(2:ℝ)^d) := by
  obtain ⟨N,h⟩ := uniform_min c
  let r := 1-1/(2:ℝ)^(N*(B+1))
  have hr : 0 ≤ r := sub_nonneg.mpr (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  have hlt : r < 1 := sub_lt_self _ (by positivity)
  obtain ⟨k,hk,hpow⟩ := ((eventually_ge_atTop (N+1)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hlt).eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))).exists
  have hl : N < (B+D)*k := lt_of_lt_of_le hk (Nat.le_mul_of_pos_left _ (by omega))
  have hL (t b) (hp : 0 < c.step t b) : 1/(2:ℝ)^((B+D)*k) ≤ c.step t b :=
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hl.le)).trans (h t b hp)
  refine ⟨(B+D)*k,by omega,hL,lower c hL,fun y d hy => ?_⟩
  rw [Nat.mul_assoc] at hy
  refine (decay c hs hD hB hd h (k*d) y hy).trans ?_
  rw [pow_mul,← one_div_pow (2:ℝ) d]
  exact pow_le_pow_left₀ (pow_nonneg hr _) hpow.le _

theorem bounds (hs : Recurrent c) : ∃ L : ℕ, 0 < L ∧
    (∀ t b, 0 < c.step t b → 1/(2:ℝ)^L ≤ c.step t b) ∧
    (∀ y, 0 < law c y → 1/(2:ℝ)^(L*y.length) ≤ law c y) ∧
    (∀ y d, y.length = L*d → law c y ≤ 1/(2:ℝ)^d) := by
  obtain ⟨D,B,hD,hd,hB⟩ := aligned c hs
  exact bounds_to c (r := c.initial) hs hD hd hB

#print axioms bounds
end UniversalPrior.FiniteState
