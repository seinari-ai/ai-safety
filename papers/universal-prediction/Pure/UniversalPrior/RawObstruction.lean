import Pure.UniversalPrior.Separation

/-! Sharp pathwise obstruction to reversing the threshold and history quantifiers.
A raw undershoot is the observed source probability times the fractional fall
in the likelihood ratio on the next step. -/
namespace UniversalPrior
open Filter
open scoped Topology
variable {μ M : Word → ℝ} {α : ℕ → Bool}

noncomputable def likelihood (μ M : Word → ℝ) (α : ℕ → Bool) (n : ℕ) : ℝ :=
  M (pref α n) / μ (pref α n)

theorem raw_le_one (h : Semimeasure M) (n : ℕ) : raw M α n ≤ 1 := by
  unfold raw
  refine div_le_one_of_le₀ ?_ (h.nonneg _)
  rw [pref_succ]
  apply le_trans _ (h.step _)
  cases α n
  · exact le_add_of_nonneg_right (h.nonneg _)
  · exact le_add_of_nonneg_left (h.nonneg _)

/-- Exact identity, including the shift by one in the numerator. -/
theorem raw_likelihood (hr : MuRandom μ α) (hu : Universal M) (n : ℕ) :
    raw M α n = likelihood μ M α (n+1) / likelihood μ M α n * raw μ α n := by
  have := hr.support n
  have := hr.support (n+1)
  have := hu.pos (pref α n)
  unfold raw likelihood
  field_simp

/-- An explicit lower bound for the raw forecast throughout one randomness class. -/
theorem raw_lower (hr : MuRandom μ α) (hu : Universal M) {c C : ℝ}
    (hd : ∀ x, c * μ x ≤ M x) (hb : ∀ n, M (pref α n) ≤ C * μ (pref α n))
    (n : ℕ) : c / C * raw μ α n ≤ raw M α n := by
  rw [raw_likelihood hr hu]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (hr.support _).le (hr.support _).le)
  have hp (i) : 0 < likelihood μ M α i := div_pos (hu.pos _) (hr.support _)
  exact div_le_div₀ (hp _).le ((le_div_iff₀ (hr.support _)).mpr (hd _)) (hp _)
    ((div_le_iff₀ (hr.support _)).mpr (hb _))

/-- On the fair coin, a common pathwise likelihood bound gives a common
strict gap from half. -/
theorem FairCoin.raw_lower (hr : MuRandom law α) (hu : Universal M) {c C : ℝ}
    (hd : ∀ x, c * law x ≤ M x) (hb : ∀ n, M (pref α n) ≤ C * law (pref α n))
    (n : ℕ) : c / (2*C) ≤ raw M α n := by
  simpa only [raw_eq, mul_one_div,div_div,mul_comm] using
    UniversalPrior.raw_lower hr hu hd hb n

/-- A single near-half hit already forces a large prefix ratio at that
very position. Thus the bound must diverge as the thresholds rise. -/
theorem FairCoin.deficiency_cost (hr : MuRandom law α) (hu : Universal M) {c ε : ℝ}
    (hd : ∀ x, c * law x ≤ M x) (n : ℕ)
    (hit : raw M α n + (1/2-ε) < raw law α n) : c/(2*ε) < likelihood law M α n := by
  have hp (k) : 0 < likelihood law M α k := div_pos (hu.pos _) (hr.support _)
  have hlo : c ≤ likelihood law M α (n+1) := (le_div_iff₀ (hr.support _)).mpr (hd _)
  rw [raw_likelihood hr hu,raw_eq] at hit
  have h : likelihood law M α (n+1) / likelihood law M α n < 2*ε := by linarith
  have hε := (div_pos (hp (n+1)) (hp n)).trans h
  rw [div_lt_iff₀ hε, mul_comm]
  exact hlo.trans_lt ((div_lt_iff₀ (hp n)).mp h)

private theorem gap_below (hu : Universal M) (hr : MuRandom μ α) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n => raw μ α n - raw M α n) :=
  isCoboundedUnder_le_of_le _ (x := -1) fun n => by
    have hn : 0 ≤ raw μ α n := div_nonneg (hr.support _).le (hr.support _).le
    linarith [raw_le_one (α := α) hu.1 n]

/-- The fair coin is a computable atomless counterexample to a single
random witness attaining limsup undershoot at least half. -/
theorem FairCoin.obstruction (hu : Universal M) :
    Source law ∧ Atomless law ∧ ∀ α, MuRandom law α →
      limsup (fun n => raw law α n - raw M α n) atTop < 1/2 := by
  refine ⟨source,atomless,fun α hr => ?_⟩
  obtain ⟨hm,hl,hdom⟩ := universal_iff.mp hu
  obtain ⟨c,hc,hd⟩ := hdom law source.semi source.lower
  obtain ⟨C,hC,hb⟩ := hr M hm hl
  refine lt_of_le_of_lt (b := 1/2-c/(2*C)) (limsup_le_of_le (gap_below hu hr) ?_)
    (sub_lt_self _ (by positivity))
  exact Eventually.of_forall fun n => sub_le_sub (raw_eq α n).le (raw_lower hr hu hd hb n)

/-- Use the actual asymptotic extrema instead of global domination and a
possibly loose randomness bound. -/
theorem undershoot_bound (hμ : Source μ) (hu : Universal M) (hr : MuRandom μ α) :
    let r := likelihood μ M α
    let L := liminf r atTop
    let B := limsup r atTop
    let P := limsup (raw μ α) atTop
    0 < L ∧ L ≤ B ∧ P ≤ 1 ∧
      limsup (fun n => raw μ α n - raw M α n) atTop ≤ (1-L/B)*P := by
  intro r L B P
  obtain ⟨hm,hl,hdom⟩ := universal_iff.mp hu
  obtain ⟨c,hc,hd⟩ := hdom μ hμ.semi hμ.lower
  obtain ⟨C,_,hb⟩ := hr M hm hl
  have lo (n) : c ≤ r n := (le_div_iff₀ (hr.support n)).mpr (hd _)
  have hi (n) : r n ≤ C := (div_le_iff₀ (hr.support n)).mpr (hb _)
  have lb := isBoundedUnder_of_eventually_ge (f := atTop) (Eventually.of_forall lo)
  have ub := isBoundedUnder_of_eventually_le (f := atTop) (Eventually.of_forall hi)
  have hL : 0 < L := hc.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_le _ hi) (Eventually.of_forall lo))
  have hLB : L ≤ B := liminf_le_limsup ub lb
  have hB := hL.trans_le hLB
  have hn (n) : 0 ≤ raw μ α n := div_nonneg (hr.support _).le (hr.support _).le
  have h1 := Eventually.of_forall (f := atTop) (raw_le_one (α := α) hμ.semi)
  refine ⟨hL,hLB,limsup_le_of_le (isCoboundedUnder_le_of_le _ hn) h1,?_⟩
  have ht : Tendsto (fun e : ℝ => (1-(L-e)/(B+e))*(P+e)) (𝓝[>] 0) (𝓝 ((1-L/B)*P)) := by
    have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (((he.const_sub L).div (he.const_add B) (by simpa using hB.ne')).const_sub 1).mul
      (he.const_add P)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  apply limsup_le_of_le (gap_below hu hr)
  have he₁ := eventually_lt_of_lt_liminf (sub_lt_self L he) lb
  have he₂ := eventually_lt_of_limsup_lt (lt_add_of_pos_right B he) ub
  have he₃ := eventually_lt_of_limsup_lt (lt_add_of_pos_right P he) (isBoundedUnder_of_eventually_le h1)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he₁,he₂,he₃] with n hl' hb' hp'
  have hratio : (L-e)/(B+e) ≤ r (n+1)/r n :=
    div_le_div₀ (hc.le.trans (lo _)) hl'.le (hc.trans_le (lo _)) hb'.le
  rw [raw_likelihood hr hu,← one_sub_mul]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hratio 1) (hn n)).trans
    (mul_le_mul_of_nonneg_left hp'.le (sub_nonneg.mpr ((div_le_one (by positivity : 0 < B+e)).mpr (by linarith))))

/-- Attaining half requires a persistent bias in the probabilities of the
actual bits and at least a factor-two oscillation in the likelihood ratio.
The middle inequality records the exact tradeoff. -/
theorem half_necessary (hμ : Source μ) (hu : Universal M) (hr : MuRandom μ α)
    (half : 1/2 ≤ limsup (fun n => raw μ α n - raw M α n) atTop) :
    let r := likelihood μ M α
    let L := liminf r atTop
    let B := limsup r atTop
    let P := limsup (raw μ α) atTop
    1/2 < P ∧ 2*P*L ≤ (2*P-1)*B ∧ 2*L ≤ B := by
  intro r L B P
  obtain ⟨hL,hLB,hP,hD⟩ := undershoot_bound hμ hu hr
  have hb : 0 < B := hL.trans_le hLB
  have h : 1/2 ≤ (1-L/B)*P := half.trans hD
  have ht : 0 ≤ 1-L/B := sub_nonneg.mpr ((div_le_one hb).mpr hLB)
  have he : 1/2 ≤ 1-L/B := h.trans (mul_le_of_le_one_right ht hP)
  have hp : 0 < P := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 1/2).trans_le h) ht
  refine ⟨h.trans_lt (mul_lt_of_lt_one_left hp (sub_lt_self _ (div_pos hL hb))),?_,?_⟩
  · field_simp at h
    linarith
  · field_simp at he
    linarith

/-- The actual-bit error limits attained on random histories. -/
def rawGaps (μ M : Word → ℝ) : Set ℝ := {d | ∃ α, MuRandom μ α ∧
    d = limsup (fun n => raw μ α n - raw M α n) atTop}

/-- Each random history falls strictly short of the limiting larger
conditional, because its likelihood ratio is bounded above and away from zero. -/
theorem below_majority (hμ : Source μ) (hu : Universal M) (hr : MuRandom μ α) {p : ℝ}
    (ht : Tendsto (fun n => 1 - minority μ α n) atTop (𝓝 p)) :
    limsup (fun n => raw μ α n - raw M α n) atTop < p := by
  obtain ⟨hL,hLB,_,hd⟩ := undershoot_bound hμ hu hr
  have hm (n) : 1 - minority μ α n = max (raw μ α n) (1 - raw μ α n) := by
    rw [minority_eq hμ hr n,← max_sub_sub_left,sub_sub_cancel,max_comm]
  have hp : 0 < p := by
    refine lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (ge_of_tendsto ht (Eventually.of_forall fun n => ?_))
    rw [hm,le_max_iff]
    rcases le_total (1/2) (raw μ α n) with h|h
    · exact .inl h
    · exact .inr (by linarith)
  have hc : limsup (raw μ α) atTop ≤ p := by
    refine (limsup_le_limsup (v := fun n => 1-minority μ α n) ?_ ?_ ?_).trans_eq ht.limsup_eq
    · exact Eventually.of_forall fun n => by dsimp; rw [hm]; exact le_max_left _ _
    · exact isCoboundedUnder_le_of_le _ (x := 0) fun n => div_nonneg (hr.support _).le (hr.support _).le
    · exact isBoundedUnder_of_eventually_le (ht.eventually (ge_mem_nhds (lt_add_one p)))
  have hb := hL.trans_le hLB
  exact hd.trans_lt ((mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ((div_le_one hb).mpr hLB))).trans_lt
    (mul_lt_of_lt_one_left hp (sub_lt_self _ (div_pos hL hb))))

/-- The common limit of the larger conditional is the exact unattained
supremum. Convergence is required on random histories, with no uniform rate. -/
theorem sharp_majority (hμ : Source μ) (ha : Atomless μ) (hu : Universal M) {p : ℝ}
    (ht : ∀ α, MuRandom μ α → Tendsto (fun n => 1 - minority μ α n) atTop (𝓝 p)) :
    IsLUB (rawGaps μ M) p ∧ p ∉ rawGaps μ M := by
  have upper : ∀ d ∈ rawGaps μ M, d < p := by
    rintro _ ⟨α,hr,rfl⟩
    exact below_majority hμ hu hr (ht α hr)
  refine ⟨⟨fun d hd => (upper d hd).le, ?_⟩,fun h => (upper _ h).false⟩
  intro b hb
  refine le_of_forall_lt_imp_le_of_dense fun d hd => ?_
  let t := (p-d)/3
  have hpos : 0 < t := by unfold t; linarith
  obtain ⟨α,hr,h⟩ := raw_atomless_max hμ ha hu hpos
  refine le_trans ?_ (hb (show _ ∈ rawGaps μ M from ⟨α,hr,rfl⟩))
  apply le_limsup_of_le (isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall ?_))
  · intro v hv
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.and ((ht α hr).eventually (lt_mem_nhds (sub_lt_self p hpos))))
    obtain ⟨n,hn,hl,hh⟩ := h N
    obtain ⟨h₁,h₂⟩ := hN n hn
    unfold t at hl hh h₂
    linarith only [hl,hh,h₁,h₂]
  · intro n
    exact (sub_le_self _ (div_nonneg (hu.pos _).le (hu.pos _).le)).trans (raw_le_one hμ.semi n)

/-- Exact resolution of the quantifier order for the fair coin. -/
theorem FairCoin.sharp (hu : Universal M) :
    IsLUB (rawGaps law M) (1/2) ∧ 1/2 ∉ rawGaps law M := by
  refine sharp_majority source atomless hu fun α hr => ?_
  simp only [minority_eq source hr,raw_eq,show (1:ℝ)-1/2=1/2 by norm_num,min_self]
  exact tendsto_const_nhds

/-- Any computable Bernoulli source with nondegenerate real parameter p.
The one-step law and additivity suffice; atomlessness follows geometrically. -/
theorem sharp_bernoulli (hμ : Source μ) (hu : Universal M) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (step : ∀ x, μ (x ++ [true]) = p * μ x) :
    IsLUB (rawGaps μ M) (max p (1-p)) ∧ max p (1-p) ∉ rawGaps μ M := by
  have zero (x) : μ (x ++ [false]) = (1-p)*μ x := by linarith [hμ.step x,step x]
  have hs : max p (1-p) < 1 := max_lt_iff.mpr ⟨hp',by linarith⟩
  have hn := hp.le.trans (le_max_left p (1-p))
  have ha : Atomless μ := by
    intro α
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hn hs) (fun n => hμ.nonneg _) ?_
    intro n
    change μ (pref α n) ≤ max p (1-p)^n
    induction n with
    | zero => simp [pref,hμ.root]
    | succ n ih =>
      rw [pref_succ,pow_succ']
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hn)
      cases α n
      · rw [zero]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hμ.nonneg _)
      · rw [step]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hμ.nonneg _)
  refine sharp_majority hμ ha hu fun α hr => ?_
  have eq (n : ℕ) : 1-minority μ α n = max p (1-p) := by
    unfold minority
    rw [zero,step,mul_div_cancel_right₀ _ (hr.support n).ne',mul_div_cancel_right₀ _ (hr.support n).ne',
      ← max_sub_sub_left,sub_sub_cancel]
  simp only [eq]
  exact tendsto_const_nhds

/-- At an atom, dominance bounds the decreasing prefix masses away from zero. -/
theorem predicts_atom (hμ : Source μ) (hu : Universal M)
    (hatom : ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ μ (pref α n)) :
    Tendsto (raw M α) atTop (𝓝 1) ∧ Tendsto (normalized M α) atTop (𝓝 1) := by
  obtain ⟨a,ha,hm⟩ := hatom
  let f n := M (pref α n)
  have child (n) : f (n+1) ≤ M (pref α n ++ [false]) + M (pref α n ++ [true]) := by
    unfold f; rw [pref_succ]
    cases α n
    · exact le_add_of_nonneg_right (hu.1.nonneg _)
    · exact le_add_of_nonneg_left (hu.1.nonneg _)
  have hf : Antitone f := antitone_nat_of_succ_le fun n => (child n).trans (hu.1.step _)
  obtain ⟨c,hc,hd⟩ := (universal_iff.mp hu).2.2 μ hμ.semi hμ.lower
  have bound (n) : c*a ≤ f n := (mul_le_mul_of_nonneg_left (hm n) hc.le).trans (hd _)
  have pos := (mul_pos hc ha).trans_le (le_ciInf bound)
  have ht := tendsto_atTop_ciInf hf ⟨c*a,by rintro _ ⟨i,rfl⟩; exact bound i⟩
  have hr : Tendsto (raw M α) atTop (𝓝 1) := by
    have hh := (ht.comp (tendsto_add_atTop_nat 1)).div ht pos.ne'
    rw [div_self pos.ne'] at hh; exact hh
  refine ⟨hr,tendsto_of_tendsto_of_tendsto_of_le_of_le hr tendsto_const_nhds (fun n => ?_) (fun n => ?_)⟩
  · exact div_le_div_of_nonneg_left (hu.1.nonneg _) (add_pos (hu.pos _) (hu.pos _)) (hu.1.step _)
  · exact div_le_one_of_le₀ (child n) (add_nonneg (hu.1.nonneg _) (hu.1.nonneg _))

/-- For a deterministic source the prefix likelihood has a positive
limit on every supported path. The zero gap is attained. -/
theorem deterministic_gaps (hμ : Source μ) (hu : Universal M) {b : Bool}
    (step : ∀ x, μ (x ++ [b]) = μ x) : rawGaps μ M = {0} := by
  have fixed : MuRandom μ (fun _ => b) := by
    have mass (n : ℕ) : μ (pref (fun _ => b) n) = 1 := by
      induction n with
      | zero => exact hμ.root
      | succ n ih => rw [pref_succ,step,ih]
    intro S hs _
    refine ⟨1,zero_lt_one,fun n => ?_⟩
    rw [mass,one_mul]
    simpa using hs.kraft (F := {pref (fun _ => b) n}) (by simp)
  have gap {β : ℕ → Bool} (hr : MuRandom μ β) :
      limsup (fun n => raw μ β n - raw M β n) atTop = 0 := by
    have mass (n : ℕ) : μ (pref β n) = 1 := by
      induction n with
      | zero => exact hμ.root
      | succ n ih =>
        have hs := hr.support (n+1)
        rw [pref_succ] at hs ⊢
        have h := step (pref β n)
        cases b <;> cases hβ : β n <;> rw [hβ] at hs <;> linarith [hμ.step (pref β n)]
    have ht := (predicts_atom hμ hu (α := β) ⟨1,zero_lt_one,fun n => (mass n).ge⟩).1.const_sub 1
    simpa only [raw,mass,div_self one_ne_zero,sub_self] using ht.limsup_eq
  ext d
  exact ⟨fun ⟨_,hr,hd⟩ => hd.trans (gap hr),fun hd => ⟨_,fixed,(show d = 0 from hd).trans (gap fixed).symm⟩⟩

theorem bernoulli_endpoints (hμ : Source μ) (hu : Universal M) {p : ℝ} (hp : p = 0 ∨ p = 1)
    (step : ∀ x, μ (x ++ [true]) = p * μ x) : rawGaps μ M = {0} := by
  rcases hp with rfl | rfl
  · exact deterministic_gaps hμ hu (b := false) fun x => by linarith [hμ.step x,step x]
  · exact deterministic_gaps hμ hu (b := true) fun x => by simpa using step x

end UniversalPrior
