import SAE.Model

/-! Scalar part of the phase diagram. An index k counts joint-event firings.
`b` is the minimum weighted distortion divided by the joint weight q. -/
noncomputable section
namespace SAE.Plant
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : Plant I E) {q k l : ℝ}

/-- Positive: recovery. Zero: coexistence. Negative: absorption. -/
def phase (q l : ℝ) := P.A * P.B - (P.A - P.ρ) * l - q * l * (P.s * P.A - l)

/-- q is the ratio of the joint mass to each singleton mass. -/
def criticalMass (l : ℝ) := (P.A * P.B - (P.A - P.ρ) * l) / (l * (P.s * P.A - l))

theorem phase_factor (hl : 0 < l) (hu : l < 1) :
    P.phase q l = (P.criticalMass l - q) * (l * (P.s * P.A - l)) := by
  have h : 0 < P.s * P.A - l := by nlinarith [P.s_ge, P.A_ge]
  unfold phase criticalMass
  rw [sub_mul _ q, div_mul_cancel₀ _ (mul_pos hl h).ne']; ring

structure Slice (q k : ℝ) where
  b : ℝ
  z : ℝ
  qp : 0 < q
  kp : 0 < k
  ks : k ≤ P.s
  bn : 0 ≤ b
  gap : 0 < P.B - q * b
  col : (P.B - q * b + P.ρ * k) * z = P.A
  row : P.s * P.A - b = k * P.A * z

namespace Slice
variable {P} (L : P.Slice q k)

theorem cp : 0 < P.B - q * L.b + P.ρ * k :=
  add_pos_of_pos_of_nonneg L.gap (mul_nonneg P.rho_nn L.kp.le)

theorem z_ge : 1 ≤ L.z := by
  apply (mul_le_mul_iff_right₀ L.cp).mp
  rw [L.col, mul_one]; unfold A
  linarith [mul_nonneg L.qp.le L.bn, mul_le_mul_of_nonneg_left L.ks P.rho_nn]

theorem zp : 0 < L.z := zero_lt_one.trans_le L.z_ge

theorem kz_le : k * L.z ≤ P.s := by
  apply (mul_le_mul_iff_left₀ P.A_pos).mp
  linarith only [L.row, L.bn]

theorem b_lt : L.b < P.s * P.A := by
  rw [← sub_pos, L.row]; exact mul_pos (mul_pos L.kp P.A_pos) L.zp

theorem root : (P.s * P.A - L.b) * (P.B - q * L.b + P.ρ * k) = k * P.A ^ 2 := by
  rw [L.row, mul_assoc, mul_comm L.z, L.col]; ring

theorem scoreFactor (l : ℝ) :
    (L.b - (P.s - k) * l) * (P.B - q * L.b + P.ρ * k + q * (P.s * P.A - (P.s - k) * l)) =
    (P.s - k) * (P.phase q l + (P.s - k - 1) * l * (P.ρ + q * l)) := by
  have hr := L.root
  unfold phase A at *
  linarith only [hr]

theorem factor_pos (hu : l < 1) :
    0 < P.B - q * L.b + P.ρ * k + q * (P.s * P.A - (P.s - k) * l) := by
  apply add_pos L.cp ∘ mul_pos L.qp
  have ha := mul_le_mul_of_nonneg_left P.A_ge (show 0 ≤ P.s by linarith [P.s_ge])
  linarith [mul_le_mul_of_nonneg_left hu.le (sub_nonneg.mpr L.ks), L.kp]

theorem score_sign (hu : l < 1) (hk : k < P.s) :
    (0 < L.b - (P.s - k) * l ↔ 0 < P.phase q l + (P.s - k - 1) * l * (P.ρ + q * l)) ∧
    (L.b - (P.s - k) * l = 0 ↔ P.phase q l + (P.s - k - 1) * l * (P.ρ + q * l) = 0) ∧
    (L.b - (P.s - k) * l < 0 ↔ P.phase q l + (P.s - k - 1) * l * (P.ρ + q * l) < 0) := by
  have hd := sub_pos.mpr hk
  have hf := L.factor_pos hu
  constructor
  · rw [← mul_pos_iff_of_pos_right hf, L.scoreFactor, mul_pos_iff_of_pos_left hd]
  constructor
  · rw [← mul_eq_zero_iff_right hf.ne', L.scoreFactor, mul_eq_zero_iff_left hd.ne']
  · rw [← mul_lt_mul_iff_left₀ hf, zero_mul, L.scoreFactor, ← mul_zero (P.s - k), mul_lt_mul_iff_right₀ hd, mul_zero]

theorem unique {M : P.Slice q k} : L.b = M.b ∧ L.z = M.z := by
  have h : (M.b - L.b) * (P.B - q * L.b + P.ρ * k + q * (P.s * P.A - M.b)) = 0 := by
    linarith only [L.root, M.root]
  have e : L.b = M.b := (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (add_pos L.cp (mul_pos L.qp (sub_pos.mpr M.b_lt))).ne')).symm
  refine ⟨e, (mul_right_injective₀ L.cp.ne') ?_⟩
  dsimp
  rw [L.col, e, M.col]

end Slice

/-- The smaller root is isolated on [0, B/q). This avoids cancellation or any
numeric root choice, even for the endpoint k = s. -/
theorem slice_exists (hq : 0 < q) (hk : 0 < k) (hs : k ≤ P.s) : Nonempty (P.Slice q k) := by
  let f (b : ℝ) := (P.s * P.A - b) * (P.B - q * b + P.ρ * k) - k * P.A ^ 2
  have h0 : 0 ≤ f 0 := by
    have h := mul_nonneg (sub_nonneg.mpr hs) (mul_pos P.B_pos P.A_pos).le
    unfold f A at *; linarith only [h]
  have h1 : f (P.B / q) < 0 := by
    have h : f (P.B / q) = -(k * P.B * (P.A + P.ρ * (1 / q))) := by
      unfold f A; field_simp; ring
    rw [h]; apply neg_neg_of_pos
    exact mul_pos (mul_pos hk P.B_pos) (add_pos_of_pos_of_nonneg P.A_pos
      (mul_nonneg P.rho_nn (by positivity)))
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc' (div_pos P.B_pos hq).le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f (P.B / q)) (f 0) from ⟨h1.le, h0⟩)
  have hb' : b < P.B / q := hb.2.lt_of_ne (by rintro rfl; exact h1.ne he)
  have hg : 0 < P.B - q * b := by linarith [(lt_div_iff₀ hq).mp hb']
  have hc' := add_pos_of_pos_of_nonneg hg (mul_nonneg P.rho_nn hk.le)
  refine ⟨⟨b, P.A / (P.B - q * b + P.ρ * k), hq, hk, hs, hb.1, hg,
    mul_div_cancel₀ P.A hc'.ne', ?_⟩⟩
  rw [← mul_div_assoc, eq_div_iff hc'.ne']
  unfold f at he; linarith only [he]

def slice (hq : 0 < q) (hk : 0 < k) (hs : k ≤ P.s) : P.Slice q k :=
  Classical.choice (P.slice_exists hq hk hs)

def full (hq : 0 < q) : P.Slice q P.s where
  b := 0
  z := 1
  qp := hq
  kp := by linarith [P.s_ge]
  ks := le_rfl
  bn := le_rfl
  gap := by simpa using P.B_pos
  col := by simp [A]
  row := by simp

end SAE.Plant
