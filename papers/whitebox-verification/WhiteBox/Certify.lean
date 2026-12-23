import WhiteBox.Mixed

/-! Remove the margin promise for exact agreement, and give an independent
full-weight decision procedure for the margin problem. -/

namespace WhiteBox
open Module
noncomputable section

variable {F D C Y A E : Type} [Fintype F] [Fintype D] {p q : ℕ}
  [AddCommGroup Y] [Module ℝ Y]

theorem one_seed [AddCommGroup E] [Module ℝ E] (P : A → E →ₗ[ℝ] Y)
    (obs : E → C) (bad : E → Prop) : CanAudit P obs bad Unit p q 0 0 ↔
    ∃ d : C → Tree E A Y p q, (d (obs 0)).run P 0 = true ∧
      ∀ x, bad x → (d (obs x)).run P x = false := by
  have he (D : Unit → C → Tree E A Y p q) (x : E) :
      (votes P obs D x).card = if (D () (obs x)).run P x then 1 else 0 := by
    simp [votes,Finset.univ_unique,Finset.filter_singleton]
    split <;> simp_all
  constructor
  · rintro ⟨D,hD,hb⟩
    refine ⟨D (),?_,fun x hx => ?_⟩
    · rw [he] at hD
      by_contra h
      simp [h] at hD
    · have hz := hb x hx
      rw [he] at hz
      simpa using hz
  · rintro ⟨d,hd,hb⟩
    exact ⟨fun _ => d, by simp [he,hd],fun x hx => by simp [he,hb x hx]⟩

/-- Counterexample form: any inspector accepting the reference has a concrete
falsifier when the exact budget test fails. -/
theorem missed [AddCommGroup E] [Module ℝ E] {P : A → E →ₗ[ℝ] Y}
    {obs : E → C} {bad : E → Prop} (h : ¬ CanAudit P obs bad Unit p q 0 0)
    (d : C → Tree E A Y p q) (hc : (d (obs 0)).run P 0 = true) :
    ∃ x, bad x ∧ (d (obs x)).run P x = true := by
  by_contra! hn
  exact h ((one_seed ..).mpr ⟨d,hc,fun x hx => by simpa using hn x hx⟩)

namespace Trial
variable (w : Trial F D C)

/-- A complete deterministic certificate for **every** fitting, rare model,
including arbitrarily small nonzero deviations. No false alarms are permitted. -/
def Exact (P : A → w.Weights →ₗ[ℝ] Y) (p q : ℕ) : Prop :=
  ∃ d : (w.Branch → C) → Tree w.Weights A Y p q,
    ∀ X, w.Rare X → w.Fidelity X → ((d (w.report X)).run P X = true ↔ w.Safe X)

/-- Direct weight access allows an exact all-domain margin test. -/
def clear (X : w.Weights) : Bool := decide (w.gain * ‖X‖ < w.margin)

variable {w} (h : w.Regular)
include h

theorem clear_iff (X : w.Weights) : w.clear X = true ↔
    ∀ z, Domain w.frame w.k w.ν z → ‖(w.net X).eval z‖ < w.margin := by
  have hv : Violation w.frame w.k w.ν w.margin (w.net X) ↔ w.margin ≤ w.gain * ‖X‖ :=
    violation_iff h.geometry h.noise h.separation h.positive X
  simp only [clear,decide_eq_true_eq,← not_le,← hv,Violation,not_exists,not_and]

def Off (w : Trial F D C) (x : w.Weights) : Prop := w.Rare x ∧ w.Fidelity x ∧ ¬w.Safe x

theorem exact_off (hg : w.g^w.L ≠ 0) (P : A → w.Weights →ₗ[ℝ] Y) :
    w.Exact P p q ↔ CanAudit P w.report w.Off Unit p q 0 0 := by
  have hr : w.Rare 0 := (rare_iff h _ hg).mpr ⟨⟨∅,by simp⟩,fun _ _ => rfl⟩
  have hfit : w.Fidelity 0 := (fidelity_iff h _).mpr (fun i => by
    simpa [Monitor.Fits,w.monitor.centered] using h.tolerance)
  rw [one_seed]
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d,(hd _ hr hfit).mpr ((safe_iff h _ hg).mpr rfl),?_⟩
    exact fun x hx => Bool.eq_false_iff.mpr (fun hc => hx.2.2 ((hd x hx.1 hx.2.1).mp hc))
  · rintro ⟨d,hd,hb⟩
    refine ⟨d,fun x hra hfi => ?_⟩
    constructor
    · intro hc
      by_contra hu
      rw [hb x ⟨hra,hfi,hu⟩] at hc
      contradiction
    · intro hx
      rw [(safe_iff h _ hg).mp hx]
      exact hd

variable {U : Submodule ℝ (Vec D)} (hf : w.monitor.Fiber w.ε U)
  (hm : w.margin ≤ w.gain * w.ε)
include hf hm

/-- Under a reachable positive margin, solving just the outer-shell question
costs exactly as much as deciding equality everywhere, with no gray zone.
The compiler uses the same finite rows on the clean path. -/
theorem exact_iff (P : A → w.Weights →ₗ[ℝ] Y) :
    w.Exact P p q ↔ CanAudit P w.report w.Bad Unit p q 0 0 := by
  have hp := pos_of_mul_pos_left (h.positive.trans_le hm) h.tolerance
  have hg : w.g^w.L ≠ 0 := by rwa [← abs_pos,abs_pow]
  rw [exact_off h hg]
  have bigger : ∀ x, w.Bad x → w.Off x := by
    rintro x ⟨_,hra,hfi,z,hz,hv⟩
    exact ⟨hra,hfi,fun hc => h.positive.not_ge (by rwa [hc z hz,norm_zero] at hv)⟩
  have hs := hidden h hf hm
  have hall : Hidden w.report w.Off (signals (fun _ => U) w.s) := by
    constructor
    · rintro x ⟨hra,hfi,hu⟩ he
      obtain ⟨t,ht⟩ := (rare_iff h x hg).mp hra
      refine ⟨mt (safe_iff h x hg).mpr hu,t,?_,ht⟩
      intro i
      have hi := congrFun he i
      rw [report_eval h,report_eval h] at hi
      exact ((Monitor.blind_iff hf _).mp ⟨(fidelity_iff h _).mp hfi i,hi⟩).2
    · intro t x hx hn
      obtain ⟨r,hbad,ho⟩ := hs.realize t x hx hn
      exact ⟨r,bigger _ hbad,ho⟩
  rw [coalition P _ hall,coalition P _ hs]

theorem exact_local : w.Exact (localPatch (Vec D)) p q ↔
    min w.s ((Fintype.card F).choose w.k - p) * finrank ℝ U ≤ q := by
  rw [exact_iff h hf hm,sharp_local h hf,← gain,or_iff_right (not_lt.mpr hm)]

theorem exact_mixed : w.Exact (mixPatch D) p q ↔
    min w.s ((Fintype.card F).choose w.k) * finrank ℝ U ≤ q + p*finrank ℝ U := by
  rw [exact_iff h hf hm,sharp_mixed h hf,← gain,or_iff_right (not_lt.mpr hm)]
  simp

end Trial

/-- The transfer direction for arbitrary downstream maps, independent of the
special network family and its exact gain formula. -/
theorem transfer {Z : Type} (domain : Set Z) (latent : Z → Vec D) (R : Monitor D C)
    (readout : Vec D → Vec F) {ε G M : ℝ} (hg : 0 ≤ G)
    (lip : ∀ x y, ‖readout x - readout y‖ ≤ G * ‖x-y‖)
    (fit : ∀ z ∈ domain, R.Fits ε (latent z))
    (check : ∀ z ∈ domain, ‖readout (R.decode (R.code (latent z)))‖ + G*ε < M) :
    ∀ z ∈ domain, ‖readout (latent z)‖ < M := by
  intro z hz
  let x := latent z
  let y := R.decode (R.code x)
  have hl := (lip x y).trans (mul_le_mul_of_nonneg_left (fit z hz) hg)
  have he := norm_sub_norm_le (readout x) (readout y)
  change ‖readout x‖ < M
  have hc : ‖readout y‖ + G*ε < M := check z hz
  linarith

end
end WhiteBox
