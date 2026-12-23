import Pure.UniversalPrior.WeightedBridge
import Pure.UniversalPrior.WeightedRates

/-! A computable Bernoulli source admits one spacing certificate for both
orientations. Along a fixed random path the two forecasts share a positive
floor; varying the path allows their simultaneous undershoot to approach the
larger of the two one-step probabilities. -/
namespace UniversalPrior.Weighted
open Bernoulli Weak Filter
open scoped Topology
variable {M : Word → ℝ} {w : Bias} {α : Path}

theorem bias_exists {p : ℝ} (hp : Lower (chance p)) (h₀ : 0 < p) (h₁ : p < 1) (x : Bool) :
    ∃ w : Bias, w.p = p ∧ w.x = x := by
  have h (b : Bool) : ∀ᶠ n : ℕ in atTop,
      1/(2:ℝ)^n ≤ chance p b ∧ (chance p b)^n ≤ 1/2 := by
    have hb : 0 < chance p b := by cases b <;> simp [chance,h₀,h₁]
    have hc : chance p b < 1 := by cases b <;> simp [chance,h₀,h₁]
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have ht' := tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hc
    simpa only [one_div_pow] using (ht.eventually (ge_mem_nhds hb)).and
      (ht'.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨n,hn,hf,ht⟩ := ((eventually_gt_atTop 0).and ((h false).and (h true))).exists
  exact ⟨⟨p,hp,h₀,h₁,x,n,hn,by rintro (_|_); exact hf.1; exact ht.1,
    by rintro (_|_); exact hf.2; exact ht.2⟩,rfl,rfl⟩

theorem raw_chance (w : Bias) (α : Path) (n : ℕ) : raw (law w.p) α n = chance w.p (α n) := by
  rw [raw,pref_succ,Bernoulli.step,mul_div_cancel_right₀ _ (law_pos w _).ne']

theorem common_floor (hr : MuRandom (law w.p) α) (hu : Universal M) :
    ∃ b : ℝ, 0 < b ∧ ∀ n, b ≤ raw M α n ∧ raw M α n ≤ normalized M α n := by
  obtain ⟨hm,hl,hd⟩ := universal_iff.mp hu
  have hμ := Bernoulli.source w.comp
  obtain ⟨c,hc,hlo⟩ := hd _ hμ.semi hμ.lower
  obtain ⟨C,hC,hhi⟩ := hr M hm hl
  refine ⟨c/C * (1/2^w.base),by positivity,fun n => ⟨?_,?_⟩⟩
  · refine le_trans ?_ (raw_lower hr hu hlo hhi n)
    rw [raw_chance]; exact mul_le_mul_of_nonneg_left (w.small _) (by positivity)
  · exact div_le_div_of_nonneg_left (hm.nonneg _) (add_pos (hu.pos _) (hu.pos _)) (hm.step _)

def Joint (w : Bias) (α : Path) : Prop := WeakTwo w α ∧ KSchnorr w α ∧ PassLimits w α

/-- The smaller of the two undershoots at each common time. -/
noncomputable def gap (w : Bias) (M : Word → ℝ) (α : Path) (n : ℕ) :=
  min (raw (law w.p) α n - raw M α n) (raw (law w.p) α n - normalized M α n)

def gaps (w : Bias) (M : Word → ℝ) : Set ℝ := {d | ∃ α, Joint w α ∧ d = limsup (gap w M α) atTop}

theorem gap_upper (w : Bias) (hu : Universal M) {α : Path} (hr : MuRandom (law w.p) α) :
    limsup (gap w M α) atTop < max w.p (1-w.p) := by
  obtain ⟨b,hb,hl⟩ := common_floor hr hu
  refine lt_of_le_of_lt (b := max w.p (1-w.p) - b) ?_ (sub_lt_self _ hb)
  refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := -1) ?_) (Eventually.of_forall ?_)
  · intro n
    have hn : normalized M α n ≤ 1 := by
      unfold normalized; rw [pref_succ]
      apply div_le_one_of_le₀ _ (add_nonneg (hu.1.nonneg _) (hu.1.nonneg _))
      cases α n
      · exact le_add_of_nonneg_right (hu.1.nonneg _)
      · exact le_add_of_nonneg_left (hu.1.nonneg _)
    unfold gap; rw [raw_chance]
    exact le_min (by linarith [(hl n).2,chance_pos w (α n)]) (by linarith [chance_pos w (α n)])
  · intro n
    refine (min_le_left _ _).trans (sub_le_sub ?_ (hl n).1)
    rw [raw_chance]; cases α n <;> simp [chance]

theorem gap_lub (w : Bias) (hu : Universal M) (hmajor : chance w.p w.x = max w.p (1-w.p))
    (hr : ∀ α, Joint w α → MuRandom (law w.p) α)
    (hits : ∀ δ : ℝ, 0 < δ → ∃ α, Joint w α ∧ ∀ N : ℕ, ∃ n ≥ N,
      raw M α n < δ ∧ normalized M α n < δ ∧ α n = w.x) :
    IsLUB (gaps w M) (max w.p (1-w.p)) ∧ max w.p (1-w.p) ∉ gaps w M := by
  have upper : ∀ d ∈ gaps w M, d < max w.p (1-w.p) := by
    rintro _ ⟨α,ha,rfl⟩; exact gap_upper w hu (hr _ ha)
  refine ⟨⟨fun d hd => (upper d hd).le, ?_⟩,fun h => (upper _ h).false⟩
  intro b hb
  refine le_of_forall_lt_imp_le_of_dense fun d hd => ?_
  obtain ⟨α,ha,h⟩ := hits _ (sub_pos.mpr hd)
  refine le_trans ?_ (hb (show _ ∈ gaps w M from ⟨α,ha,rfl⟩))
  apply le_limsup_of_le (isBoundedUnder_of_eventually_le (a := max w.p (1-w.p)) (Eventually.of_forall ?_))
  · intro v hv
    obtain ⟨N,hN⟩ := eventually_atTop.mp hv
    obtain ⟨n,hn,h₁,h₂,hx⟩ := h N
    refine le_trans ?_ (hN n hn)
    unfold gap; rw [raw_chance,hx,hmajor]; exact le_min (by linarith) (by linarith)
  · intro n
    refine (min_le_left _ _).trans ((sub_le_self _ (div_nonneg (hu.pos _).le (hu.pos _).le)).trans ?_)
    rw [raw_chance]; cases α n <;> simp [chance]

#print axioms gap_lub
end UniversalPrior.Weighted
