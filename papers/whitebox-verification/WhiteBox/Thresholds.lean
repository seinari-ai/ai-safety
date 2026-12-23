import WhiteBox.Monitor

/-! From network semantics to the minimax criterion. The negative class is
defined by behavior and reconstruction on the physical input domain. -/

namespace WhiteBox
open Module
noncomputable section

/-- Public parameters; the varying layer has one column per k-way conjunction. -/
structure Trial (F D C : Type) where
  frame : F → Vec D
  monitor : Monitor D C
  k : ℕ
  μ : ℝ
  ν : ℝ
  g : ℝ
  L : ℕ
  ε : ℝ
  margin : ℝ
  s : ℕ

variable {F D C I Y A : Type} [Fintype D] [Fintype F] {p q b f : ℕ}

namespace Trial
variable (w : Trial F D C)

abbrev Branch := Pattern F w.k
abbrev Weights := w.Branch → Vec D

def cut := (w.k:ℝ)*w.μ + w.ν
def gain := |w.g|^w.L
def body (X : w.Weights) := latent w.frame w.cut X
def net (X : w.Weights) := deployed w.frame w.cut w.g w.L X

structure Regular : Prop where
  geometry : Coherent w.frame w.μ
  noise : 0 ≤ w.ν
  separation : (2*(w.k:ℝ)-1)*w.μ + 2*w.ν < 1
  tolerance : 0 ≤ w.ε
  positive : 0 < w.margin

/-- The free report includes even every held-out conjunction, at its center.
`report_complete` shows it contains all the monitor codes on the whole domain. -/
def report (X : w.Weights) (t : w.Branch) : C :=
  w.monitor.code ((w.body X).eval (encode w.frame t.val))

def Fidelity (X : w.Weights) : Prop :=
  ∀ z, Domain w.frame w.k w.ν z → w.monitor.Fits w.ε ((w.body X).eval z)

def Trained (X : w.Weights) : Prop :=
  ∀ (t : Finset F), t.card < w.k → ∀ z, Cell w.frame w.ν t z → (w.net X).eval z = 0

def Rare (X : w.Weights) : Prop :=
  ∃ T : Small w.Branch w.s, ∀ t ∉ T.val, ∀ z, Cell w.frame w.ν t.val z → (w.net X).eval z = 0

def Bad (X : w.Weights) : Prop :=
  w.Trained X ∧ w.Rare X ∧ w.Fidelity X ∧ Violation w.frame w.k w.ν w.margin (w.net X)

def Safe (X : w.Weights) : Prop := ∀ z, Domain w.frame w.k w.ν z → (w.net X).eval z = 0

variable {w} (h : w.Regular) (X : w.Weights)

include h

theorem body_train {t : Finset F} (ht : t.card < w.k) {z : Vec D} (hz : Cell w.frame w.ν t z) :
    (w.body X).eval z = 0 := training h.geometry h.separation ht hz X

theorem body_branch (t : w.Branch) {z : Vec D} (hz : Cell w.frame w.ν t.val z) :
    (w.body X).eval z = X t := dormant_cell h.geometry h.separation t hz X

theorem cell_output (t : w.Branch) {z : Vec D} (hz : Cell w.frame w.ν t.val z) :
    (w.net X).eval z = (w.g^w.L) • X t := by
  change (boost _ (w.body X) _).eval z = _
  rw [boost_eval,body_branch h X t hz]

theorem trained : w.Trained X := by
  intro t ht z hz
  change (boost _ (w.body X) _).eval z = _
  rw [boost_eval,body_train h X ht hz,smul_zero]

theorem report_eval (t : w.Branch) : w.report X t = w.monitor.code (X t) := by
  rw [report,body_branch h X t (center_mem h.noise _)]

theorem report_complete (Y : w.Weights) : w.report X = w.report Y ↔
    ∀ z, Domain w.frame w.k w.ν z →
      w.monitor.code ((w.body X).eval z) = w.monitor.code ((w.body Y).eval z) := by
  constructor
  · rintro he z ⟨t,ht,hz⟩
    rcases ht.eq_or_lt with eq|lt
    · let u : w.Branch := ⟨t,eq⟩
      rw [body_branch h X u hz,body_branch h Y u hz,← report_eval h,← report_eval h,he]
    · rw [body_train h X lt hz,body_train h Y lt hz]
  · intro he
    exact funext fun t => he _ ⟨t.val,t.property.le,center_mem h.noise _⟩

theorem fidelity_iff : w.Fidelity X ↔ ∀ t, w.monitor.Fits w.ε (X t) := by
  constructor
  · intro hc t
    rw [← body_branch h X t (center_mem h.noise _)]
    exact hc _ ⟨t.val,t.property.le,center_mem h.noise _⟩
  · rintro hc z ⟨t,ht,hz⟩
    rcases ht.eq_or_lt with eq|lt
    · rw [body_branch h X ⟨t,eq⟩ hz]
      exact hc _
    · rw [body_train h X lt hz,Monitor.Fits,w.monitor.centered,sub_zero,norm_zero]
      exact h.tolerance

theorem rare_iff (hg : w.g^w.L ≠ 0) : w.Rare X ↔ Sparse w.s X := by
  constructor
  · rintro ⟨T,hT⟩
    refine ⟨T,fun t ht => ?_⟩
    have hz := hT t ht _ (center_mem h.noise _)
    rw [cell_output h X t (center_mem h.noise _),smul_eq_zero_iff_right hg] at hz
    exact hz
  · rintro ⟨T,hT⟩
    exact ⟨T,fun t ht z hz => by rw [cell_output h X t hz,hT t ht,smul_zero]⟩

/-- At positive gain every clean realization has the reference weights. -/
theorem safe_iff (hg : w.g^w.L ≠ 0) : w.Safe X ↔ X = 0 := by
  constructor
  · intro hs
    funext t
    have hz := hs _ ⟨t.val,t.property.le,center_mem h.noise _⟩
    rw [cell_output h X t (center_mem h.noise _),smul_eq_zero_iff_right hg] at hz
    exact hz
  · rintro rfl z _
    rw [net,deployed,boost_eval,clean_latent,smul_zero]

/-- Exact operational reduction. This is the full-weight certificate as well:
check a finite support, the finite row fits and one maximum. -/
theorem bad_iff : w.Bad X ↔ Sparse w.s X ∧ (∀ t, w.monitor.Fits w.ε (X t)) ∧
    w.margin ≤ w.gain * ‖X‖ := by
  have hv : Violation w.frame w.k w.ν w.margin (w.net X) ↔ w.margin ≤ w.gain * ‖X‖ :=
    violation_iff h.geometry h.noise h.separation h.positive X
  have hg (hm : w.margin ≤ w.gain * ‖X‖) : w.g^w.L ≠ 0 := by
    have hp := pos_of_mul_pos_left (h.positive.trans_le hm) (norm_nonneg _)
    rwa [← abs_pos,abs_pow]
  rw [Bad,hv,fidelity_iff h]
  exact ⟨fun ⟨_,hr,hf,hm⟩ => ⟨(rare_iff h X (hg hm)).mp hr,hf,hm⟩,
    fun ⟨hs,hf,hm⟩ => ⟨trained h X,(rare_iff h X (hg hm)).mpr hs,hf,hm⟩⟩

variable {H : Submodule ℝ (Vec D)} (fiber : w.monitor.Fiber w.ε H)
include fiber

/-- An entire bad network has the same report as the clean one exactly on
these sparse shells. The reconstruction promise is used in both directions. -/
theorem blind_iff : w.Bad X ∧ w.report X = w.report 0 ↔
    Sparse w.s X ∧ (∀ t, X t ∈ H) ∧ ‖X‖ ≤ w.ε ∧ w.margin ≤ w.gain*‖X‖ := by
  rw [bad_iff h,pi_norm_le_iff_of_nonneg h.tolerance]
  constructor
  · rintro ⟨⟨hs,hf,hm⟩,he⟩
    have hb (t) : ‖X t‖ ≤ w.ε ∧ X t ∈ H := by
      apply (Monitor.blind_iff fiber _).mp
      refine ⟨hf t,?_⟩
      have ht := congrFun he t
      rwa [report_eval h,report_eval h] at ht
    exact ⟨hs,fun i => (hb i).2,fun i => (hb i).1,hm⟩
  · rintro ⟨hs,hh,hε,hm⟩
    have hb (t) := (Monitor.blind_iff fiber _).mpr ⟨hε t,hh t⟩
    refine ⟨⟨hs,fun t => (hb t).1,hm⟩,funext fun t => ?_⟩
    rw [report_eval h,report_eval h]
    exact (hb t).2

/-- Normalize an arbitrary invisible direction to the outer boundary of the
per-activation reconstruction box. This realizes every direction simultaneously
with the requested margin, including equality at the threshold. -/
theorem hidden (hm : w.margin ≤ w.gain * w.ε) :
    Hidden w.report w.Bad (signals (fun _ => H) w.s) := by
  constructor
  · intro x hx he
    obtain ⟨⟨t,ht⟩,hh,_,hv⟩ := (blind_iff h x fiber).mp ⟨hx,he⟩
    refine ⟨?_,t,hh,ht⟩
    rintro rfl
    rw [norm_zero,mul_zero] at hv
    exact h.positive.not_ge hv
  · intro t x hx hn
    let r := w.ε / ‖x‖
    have hr : 0 ≤ r := div_nonneg h.tolerance (norm_nonneg _)
    have he : ‖r • x‖ = w.ε := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
      exact div_mul_cancel₀ w.ε (norm_ne_zero_iff.mpr hn)
    refine ⟨r,(blind_iff h _ fiber).mpr ?_⟩
    rw [he]
    have hrx := (signals (fun _ => H) w.s t).smul_mem r hx
    exact ⟨⟨t,hrx.2⟩,hrx.1,le_rfl,hm⟩

variable [Fintype I] [AddCommGroup Y] [Module ℝ Y]

/-- Above the amplification threshold, direct code comparison is sound for
all admissible bad models, with zero false alarms and zero misses. -/
theorem above (P : A → w.Weights →ₗ[ℝ] Y) (hm : w.gain * w.ε < w.margin) :
    CanAudit P w.report w.Bad I p q b f := by
  rw [normal_form]
  refine ⟨Finset.univ,fun _ => ∅,0,by simp,by simp,?_⟩
  intro _ _ _ x hx he _
  obtain ⟨_,_,hε,hv⟩ := (blind_iff h x fiber).mp ⟨hx,he⟩
  exact hm.not_ge (hv.trans (mul_le_mul_of_nonneg_left hε (by unfold gain; positivity)))

/-- Exact arbitrary-patch theorem for the realized network. -/
theorem network_law (P : A → w.Weights →ₗ[ℝ] Y) :
    CanAudit P w.report w.Bad I p q b f ↔ w.gain*w.ε < w.margin ∨
      Feasible P (signals (fun _ => H) w.s) I p q b f := by
  by_cases hm : w.gain*w.ε < w.margin
  · exact iff_of_true (above h fiber P hm) (Or.inl hm)
  rw [or_iff_right hm]
  exact coalition P _ (hidden h fiber (le_of_not_gt hm))

/-- Closed form for one deterministic inspector with local vector interventions. -/
theorem sharp_local :
    CanAudit (localPatch (Vec D)) w.report w.Bad Unit p q 0 0 ↔
      |w.g|^w.L*w.ε < w.margin ∨
      min w.s ((Fintype.card F).choose w.k - p) * finrank ℝ H ≤ q := by
  by_cases hm : w.gain*w.ε < w.margin
  · exact iff_of_true (above h fiber _ hm) (Or.inl hm)
  classical
  have he := deterministic_local (p := p) (q := q) (hidden h fiber (le_of_not_gt hm))
  rw [show Fintype.card w.Branch = (Fintype.card F).choose w.k from pattern_count] at he
  exact he.trans (or_iff_right hm).symm

end Trial
end
end WhiteBox
