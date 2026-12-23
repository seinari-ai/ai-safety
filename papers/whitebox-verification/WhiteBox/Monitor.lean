import WhiteBox.Network

/-! Compute the exact blind space of a fixed monitor. The decoder is calibrated
at the clean residual; a ReLU encoder can have arbitrarily many dictionary atoms. -/

namespace WhiteBox
open Module
noncomputable section

variable {D J C B : Type} {ε : ℝ}

structure Monitor (D C : Type) where
  code : Vec D → C
  decode : C → Vec D
  centered : decode (code 0) = 0

variable [Fintype D]

def Monitor.Fits (R : Monitor D C) (ε : ℝ) (v : Vec D) : Prop :=
  ‖v - R.decode (R.code v)‖ ≤ ε

def Monitor.Fiber (R : Monitor D C) (ε : ℝ) (H : Submodule ℝ (Vec D)) : Prop :=
  ∀ v, ‖v‖ ≤ ε → (R.code v = R.code 0 ↔ v ∈ H)

theorem Monitor.blind_iff {R : Monitor D C} {H : Submodule ℝ (Vec D)}
    (h : R.Fiber ε H) (v : Vec D) :
    R.Fits ε v ∧ R.code v = R.code 0 ↔ ‖v‖ ≤ ε ∧ v ∈ H := by
  constructor
  · rintro ⟨hv,he⟩
    rw [Fits,he,R.centered,sub_zero] at hv
    exact ⟨hv,(h v hv).mp he⟩
  · rintro ⟨hv,hh⟩
    have he := (h v hv).mpr hh
    exact ⟨by rwa [Fits,he,R.centered,sub_zero],he⟩

/-- Any fixed linear probe bank with any fixed linear reconstruction. -/
def probe (P : Vec D →ₗ[ℝ] Vec J) (W : Vec J →ₗ[ℝ] Vec D) : Monitor D (Vec J) :=
  ⟨P,W,by simp⟩

theorem probe_fiber (P : Vec D →ₗ[ℝ] Vec J) (W : Vec J →ₗ[ℝ] Vec D) :
    (probe P W).Fiber ε P.ker := by
  intro v _
  simp [probe]

theorem unseen_dim [Fintype J] (P : Vec D →ₗ[ℝ] Vec J) :
    Fintype.card D - Fintype.card J ≤ finrank ℝ P.ker := by
  have hr := P.finrank_range_add_finrank_ker
  have hu := P.range.finrank_le
  rw [finrank_pi] at hr hu
  omega

/-- Encoder rows, biases and a fixed synthesis dictionary. Decoder bias is the
one that reconstructs the clean residual exactly. -/
structure SAE (D J : Type) where
  rows : J → Vec D
  bias : Vec J
  dict : Vec J →ₗ[ℝ] Vec D

def SAE.fire (R : SAE D J) (v : Vec D) (j : J) := max 0 (dot (R.rows j) v + R.bias j)

def SAE.monitor (R : SAE D J) : Monitor D (Vec J) :=
  ⟨R.fire, fun y => R.dict (y - R.fire 0), by simp⟩

abbrev SAE.Active (R : SAE D J) := {j : J // 0 < R.bias j}

def SAE.activeMap (R : SAE D J) : Vec D →ₗ[ℝ] Vec R.Active :=
  tied fun j : R.Active => R.rows j

/-- Checkable inactivity margin. Positive units may switch off: the proof does
not assume an unchanged sign pattern for them. -/
def SAE.Slack (R : SAE D J) (ε : ℝ) : Prop :=
  ∀ j, R.bias j ≤ 0 → (∑ i, |R.rows j i|) * ε ≤ -R.bias j

theorem dot_bound (w v : Vec D) (hv : ‖v‖ ≤ ε) :
    |dot w v| ≤ (∑ i, |w i|) * ε := by
  rw [dot, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  have h : |v i| ≤ ε := (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm v i).trans hv)
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

@[simp] theorem SAE.fire_zero (R : SAE D J) (j : J) : R.fire 0 j = max 0 (R.bias j) := by
  simp [fire,dot]

theorem SAE.inactive {R : SAE D J} (h : R.Slack ε) {v : Vec D} (hv : ‖v‖ ≤ ε)
    {j : J} (hj : R.bias j ≤ 0) : R.fire v j = 0 := by
  rw [fire,max_eq_left]
  linarith [(abs_le.mp (dot_bound (R.rows j) v hv)).2, h j hj]

/-- Closed polyhedron at the clean code, for arbitrary encoder biases. -/
theorem SAE.level (R : SAE D J) (v : Vec D) : R.fire v = R.fire 0 ↔
    v ∈ R.activeMap.ker ∧ ∀ j, R.bias j ≤ 0 → dot (R.rows j) v ≤ -R.bias j := by
  constructor
  · intro he
    refine ⟨?_, fun j hj => ?_⟩
    · change R.activeMap v = 0
      funext j
      have hj := j.property
      have hvj := congrFun he j.val
      rw [fire_zero, max_eq_right hj.le, fire] at hvj
      change dot (R.rows j.val) v = 0
      rcases le_total (dot (R.rows j.val) v + R.bias j.val) 0 with hneg|hpos
      · rw [max_eq_left hneg] at hvj
        exact (hj.ne hvj).elim
      · rw [max_eq_right hpos] at hvj
        linarith
    · have hz := congrFun he j
      rw [fire_zero,max_eq_left hj,fire,max_eq_left_iff] at hz
      linarith
  · rintro ⟨he,hi⟩
    funext j
    rw [fire_zero]
    by_cases hj : 0 < R.bias j
    · have hz : dot (R.rows j) v = 0 := congrFun he ⟨j,hj⟩
      rw [fire,hz,zero_add]
    rw [fire,max_eq_left (le_of_not_gt hj),max_eq_left_iff]
    linarith [hi j (le_of_not_gt hj)]

/-- In the slack regime the inequalities impose no further cuts. -/
theorem SAE.fiber {R : SAE D J} (h : R.Slack ε) : R.monitor.Fiber ε R.activeMap.ker := by
  intro v hv
  change R.fire v = R.fire 0 ↔ _
  rw [level,and_iff_left_iff_imp]
  exact fun _ j hj => (abs_le.mp (dot_bound _ v hv)).2.trans (h j hj)

/-- The same inactivity margin upper-bounds the number of nonzero SAE codes. -/
theorem SAE.sparse [Fintype J] {R : SAE D J} (h : R.Slack ε) {v : Vec D} (hv : ‖v‖ ≤ ε) :
    (Finset.univ.filter fun j => R.fire v j ≠ 0).card ≤ Fintype.card R.Active := by
  rw [Fintype.card_subtype]
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge fun hle =>
    (Finset.mem_filter.mp hj).2 (inactive h hv hle)⟩

/-- Without centering, two fits at the same code cost two errors. -/
theorem two_errors {x y z : Vec D} (hx : ‖x-z‖ ≤ ε) (hy : ‖y-z‖ ≤ ε) :
    ‖x-y‖ ≤ 2*ε := by
  rw [← sub_sub_sub_cancel_right x y z,two_mul]
  exact (norm_sub_le ..).trans (add_le_add hx hy)

end
end WhiteBox
