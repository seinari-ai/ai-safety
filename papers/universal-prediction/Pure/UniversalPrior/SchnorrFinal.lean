import Pure.UniversalPrior.WeightedFinal

/-! Strengthened negative answer to the second prediction question.
A common witness passes the three families of tests; at a common subsequence
of positions, both predictions of the observed bit are below the threshold. -/
namespace UniversalPrior.Weak
open Filter
open scoped Topology
variable {M : Word → ℝ}

theorem joint_simultaneous (hu : Universal M) {δ : ℝ} (hd : 0 < δ) :
    ∃ α, WeakTwo α ∧ Schnorr α ∧ PassLimits α ∧
      ∀ N : ℕ, ∃ n ≥ N, raw M α n < δ ∧ normalized M α n < δ := by
  have hp : Lower (Bernoulli.chance (1/2)) := by
    refine ⟨fun _ => (1,1), Primrec.const _,fun b n => ?_,fun b q h => ⟨0,?_⟩⟩
    · cases b <;> norm_num [Bernoulli.chance,val]
    · cases b <;> norm_num [Bernoulli.chance,val] at h ⊢ <;> exact h
  obtain ⟨w,hw,h⟩ := Weighted.bernoulli_joint hp (by norm_num) (by norm_num)
  have he : Weighted.coin w = coin := by
    simp only [Weighted.coin,coin,Weighted.bit,bit,hw]
  obtain ⟨α,ha,hit⟩ := (h M hu).1 false δ hd
  unfold Weighted.Joint Weighted.WeakTwo Weighted.KSchnorr Weighted.PassLimits at ha
  rw [he] at ha
  refine ⟨α,ha.1,ha.2.1,ha.2.2,fun N => ?_⟩
  obtain ⟨n,hn,hr,hs,_⟩ := hit N
  exact ⟨n,hn,hr,hs⟩

/-- Bound both lower limits on the same history, retaining the common hits. -/
theorem small_liminf (hu : Universal M) {α : Path} {ε : ℝ}
    (hit : ∀ N : ℕ, ∃ n ≥ N, raw M α n < ε ∧ normalized M α n < ε) :
    liminf (raw M α) atTop ≤ ε ∧ liminf (normalized M α) atTop ≤ ε := by
  have h : ∃ᶠ n in atTop, raw M α n < ε ∧ normalized M α n < ε := frequently_atTop.mpr hit
  exact ⟨liminf_le_of_frequently_le (h.mono fun _ p => p.1.le)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ => div_nonneg (hu.pos _).le (hu.pos _).le)),
    liminf_le_of_frequently_le (h.mono fun _ p => p.2.le)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ =>
      div_nonneg (hu.pos _).le (add_nonneg (hu.pos _).le (hu.pos _).le)))⟩

/-- The same history has both lower limits in the open interval (0,δ). -/
theorem sharp_bounds (hu : Universal M) {α : Path} (hw : WeakTwo α) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ N : ℕ, ∃ n ≥ N, raw M α n < δ/2 ∧ normalized M α n < δ/2) :
    0 < liminf (raw M α) atTop ∧ liminf (raw M α) atTop < δ ∧
    0 < liminf (normalized M α) atTop ∧ liminf (normalized M α) atTop < δ := by
  obtain ⟨hr,hn⟩ := small_liminf hu h
  obtain ⟨b,hb,hlo⟩ := hw.floor hu
  have up (n) : normalized M α n ≤ 1 := by
    unfold normalized; rw [pref_succ]
    apply div_le_one_of_le₀ _ (add_nonneg (hu.1.nonneg _) (hu.1.nonneg _))
    cases α n
    · exact le_add_of_nonneg_right (hu.1.nonneg _)
    · exact le_add_of_nonneg_left (hu.1.nonneg _)
  refine ⟨hb.trans_le ?_,hr.trans_lt (half_lt_self hd),hb.trans_le ?_,hn.trans_lt (half_lt_self hd)⟩
  · exact le_liminf_of_le (isCoboundedUnder_ge_of_le _ fun n => (hlo n).2.trans (up n))
      (Eventually.of_forall fun n => (hlo n).1)
  · exact le_liminf_of_le (isCoboundedUnder_ge_of_le _ up)
      (Eventually.of_forall fun n => (hlo n).1.trans (hlo n).2)

theorem joint_sharp (hu : Universal M) {δ : ℝ} (hd : 0 < δ) :
    ∃ α, WeakTwo α ∧ Schnorr α ∧ PassLimits α ∧
      0 < liminf (raw M α) atTop ∧ liminf (raw M α) atTop < δ ∧
      0 < liminf (normalized M α) atTop ∧ liminf (normalized M α) atTop < δ := by
  obtain ⟨α,hw,hs,hl,h⟩ := joint_simultaneous hu (half_pos hd)
  exact ⟨α,hw,hs,hl,sharp_bounds hu hw hd h⟩

theorem joint_question_two : ¬ ∃ M, Universal M ∧ ∀ α, WeakTwo α → Schnorr α → PassLimits α →
    Tendsto (raw M α) atTop (𝓝 (1/2)) ∨ Tendsto (normalized M α) atTop (𝓝 (1/2)) := by
  rintro ⟨M,hu,h⟩
  obtain ⟨α,hw,hs,hl,_,hr,_,hn⟩ := joint_sharp hu (show (0:ℝ) < 1/2 by norm_num)
  exact (h α hw hs hl).elim (fun t => hr.ne t.liminf_eq) (fun t => hn.ne t.liminf_eq)

#print axioms joint_simultaneous
#print axioms joint_sharp
#print axioms joint_question_two
end UniversalPrior.Weak
