import Pure.UniversalPrior.MuRandom

/-! Pathwise convergence of normalized universal forecasts when the smaller
true probability vanishes. The test applies to either bit at any prefix,
including alternatives of source mass zero. -/
namespace UniversalPrior
open Filter
open scoped Topology
variable {μ M : Word → ℝ} {α : ℕ → Bool}

/-- A random path eventually avoids all substantial overpredictions at
some fixed small source threshold, for each desired precision. -/
theorem rare_eventually (hμ : Source μ) (hm : Semimeasure M) (hl : Lower M)
    (ha : MuTests μ α) {t : ℕ} (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ¬ Rare.Bad μ M δ (1/(t:ℝ)) (pref α n) := by
  obtain ⟨j,hj⟩ := ha (Rare.level μ M t) (Rare.re_level hμ hl ht) (Rare.level_bound hμ hm ht)
  have hp := Rare.size_pos ht j
  refine ⟨1/(Rare.size t j:ℝ),by positivity,?_⟩
  rw [eventually_atTop]
  by_contra! h
  obtain ⟨n,hn⟩ := Rare.visits_of_often h (Rare.size t j)
  exact hj n hn

noncomputable def minority (μ : Word → ℝ) (α : ℕ → Bool) (n : ℕ) :=
  min (μ (pref α n ++ [false]) / μ (pref α n)) (μ (pref α n ++ [true]) / μ (pref α n))

private theorem dist_complement {u v r s : ℝ} (h : u+v = 1) (k : r+s = 1) :
    |u-r| = |v-s| := by
  rw [show u-r = -(v-s) by linarith,abs_neg]

private theorem compare_bit (hμ : Source μ) (hm : Semimeasure M) {x : Word}
    (hp : 0 < μ x) {c : ℝ} (hc : 0 < c) (hd : c * μ x ≤ M (x++[false]) + M (x++[true]))
    {e δ : ℝ} {t : ℕ} (he : 0 < e) (ht : 1/(t:ℝ) < e*c)
    (hb : ¬ Rare.Bad μ M δ (1/(t:ℝ)) x)
    (h : min (μ (x++[false])/μ x) (μ (x++[true])/μ x) < min e δ) (a : Bool) :
    |M (x++[a]) / (M (x++[false]) + M (x++[true])) - μ (x++[a]) / μ x| < e := by
  let D := M (x++[false]) + M (x++[true])
  have hd' : c * μ x ≤ D := hd
  have hd0 := (mul_pos hc hp).trans_le hd'
  have tight (b : Bool) (hr : μ (x++[b]) / μ x < min e δ) :
      |M (x++[b]) / D - μ (x++[b])/μ x| < e := by
    obtain ⟨hr,hδ⟩ := lt_min_iff.mp hr
    have hM : M (x++[b]) ≤ 1/(t:ℝ) * μ x := le_of_not_gt fun hm =>
      hb ⟨b,(div_lt_iff₀ hp).mp hδ,hm⟩
    have he' : M (x++[b]) / D < e := by
      rw [div_lt_iff₀ hd0]
      exact hM.trans_lt ((mul_lt_mul_of_pos_right ht hp).trans_le
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd' he.le))
    exact abs_lt.mpr ⟨by linarith [div_nonneg (hm.nonneg (x++[b])) hd0.le],
      by linarith [div_nonneg (hμ.nonneg (x++[b])) hp.le]⟩
  have eq := dist_complement (u := M (x++[false])/D) (v := M (x++[true])/D)
    (r := μ (x++[false])/μ x) (s := μ (x++[true])/μ x)
    (by rw [← add_div]; exact div_self hd0.ne') (by rw [← add_div,hμ.step,div_self hp.ne'])
  rcases min_lt_iff.mp h with h|h <;> cases a
  · exact tight false h
  · exact eq ▸ tight false h
  · exact eq.symm ▸ tight true h
  · exact tight true h


/-- Pathwise form: M need not be universal. It suffices that the two
children together eventually cover a fixed fraction of the source mass.
The estimate applies on every subsequence where the minority tends to zero. -/
theorem normalized_control (hμ : Source μ) (hm : Semimeasure M) (hl : Lower M)
    (ha : MuTests μ α) {c : ℝ} (hc : 0 < c)
    (hd : ∀ᶠ n in atTop, c * μ (pref α n) ≤ M (pref α n++[false]) + M (pref α n++[true]))
    {e : ℝ} (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, minority μ α n < δ → |normalized M α n - raw μ α n| < e := by
  obtain ⟨t,ht⟩ := exists_nat_gt (1/(e*c))
  have ht' : 0 < t := by exact_mod_cast (show 0 < (t:ℝ) from lt_trans (by positivity) ht)
  have ht'' := (div_lt_iff₀ (by positivity : 0 < (t:ℝ))).mpr
    (by linarith [(div_lt_iff₀ (by positivity : 0 < e*c)).mp ht] : (1:ℝ) < e*c*t)
  obtain ⟨δ,hδ,hb⟩ := rare_eventually hμ hm hl ha ht'
  refine ⟨min e δ,lt_min he hδ,?_⟩
  filter_upwards [hb,hd] with n hn hd' hl'
  rw [normalized,raw,pref_succ]
  exact compare_bit hμ hm ((ha.random hμ).support n) hc hd' he ht'' hn hl' (α n)

theorem normalized_of_tests (hμ : Source μ) (hu : Universal M) (ha : MuTests μ α)
    (h : Tendsto (minority μ α) atTop (𝓝 0)) :
    Tendsto (fun n => normalized M α n - raw μ α n) atTop (𝓝 0) := by
  obtain ⟨hm,hl,hd⟩ := universal_iff.mp hu
  obtain ⟨c,hc,hdom⟩ := hd μ hμ.semi hμ.lower
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨δ,hδ,hb⟩ := normalized_control hμ hm hl ha hc (Eventually.of_forall fun n => by
    rw [← hμ.step (pref α n),mul_add]; exact add_le_add (hdom _) (hdom _)) he
  filter_upwards [hb,h.eventually (gt_mem_nhds hδ)] with n hn hl'
  rw [Real.dist_eq,sub_zero]
  exact hn hl'

/-- For a computable source the universal likelihood-ratio criterion
is equivalent to passing every uniformly enumerable open test. -/
theorem tests_iff_ratio (hμ : Source μ) (hu : Universal M) : MuTests μ α ↔
    ∃ c : ℝ, 0 < c ∧ ∀ n, c < μ (pref α n) / M (pref α n) := by
  rw [← muRandom_iff hu]
  exact ⟨fun h => h.random hμ,MuRandom.passesTests hμ⟩

/-- Normalized convergence under the likelihood-ratio criterion (3). -/
theorem normalized_convergence (hμ : Source μ) (hu : Universal M)
    (ha : ∃ c : ℝ, 0 < c ∧ ∀ n, c < μ (pref α n) / M (pref α n))
    (h : Tendsto (minority μ α) atTop (𝓝 0)) :
    Tendsto (fun n => normalized M α n - raw μ α n) atTop (𝓝 0) :=
  normalized_of_tests hμ hu ((tests_iff_ratio hμ hu).mpr ha) h

#print axioms normalized_of_tests
#print axioms normalized_convergence
end UniversalPrior
