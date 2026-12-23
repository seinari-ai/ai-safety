import Goodhart.Scale
import Goodhart.PressureGain

/-! Uniformity all the way to noiseless comparisons and to pure noise. Blocking the central
interval on the correlation length of the geometric kernel removes the factor divergent at
noise 1/2. The resulting scale depends on the affinity and one noise multiplier. -/

noncomputable section
namespace Goodhart
open Finset Real
namespace Heat.Step
variable (P : Step) (r : ℝ) (h₀ : 0 ≤ r) (h₁ : r < 1)

/-- Round displacement towards the origin. The number of blocks is set by the RMS;
the width D is set by the noise. -/
lemma block (D m : ℕ) (hD : 0 < D) (i : ℤ) (hi : i.natAbs ≤ m) :
    ∃ j ∈ range (2*(m/D)+1), (i+((j:ℤ)-↑(m/D))*D).natAbs < D := by
  have hq : i.natAbs / D ≤ m / D := Nat.div_le_div_right hi
  have hlo := Nat.div_mul_le_self i.natAbs D
  have hhi := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (i.natAbs / D)) hD
  rw [Nat.succ_mul] at hhi
  have he : (↑(i.natAbs / D * D) : ℤ) = ↑(i.natAbs / D) * (D:ℤ) := by norm_cast
  rcases le_total 0 i with h|h
  · have hj : m/D-i.natAbs/D ≤ 2*(m/D) := (Nat.sub_le _ _).trans (by rw [two_mul]; exact Nat.le_add_right _ _)
    refine ⟨m/D-i.natAbs/D,mem_range.mpr (Nat.lt_succ_of_le hj),?_⟩
    rw [Nat.cast_sub hq,sub_right_comm,sub_self,zero_sub,neg_mul,← he]
    omega
  · refine ⟨m/D+i.natAbs/D,mem_range.mpr (by omega),?_⟩
    rw [Nat.cast_add,add_sub_cancel_left,← he]
    omega

include h₀ in
lemma blocks (D m : ℕ) (hD : 0 < D) (hw : ((D:ℝ)-1)*(1-r) ≤ 1/2) (hle : r ≤ 1) (i : ℤ) :
    1/2 ≤ (∑ j ∈ range (2*(m/D)+1), geom r (i+((j:ℤ)-↑(m/D))*D)) +
      (1/(2*((m:ℝ)+1)))*dist i := by
  have h (j : ℕ) (_ : j ∈ range (2*(m/D)+1)) : 0 ≤ geom r (i+((j:ℤ)-↑(m/D))*D) := pow_nonneg h₀ _
  rcases le_or_gt i.natAbs m with hm|hm
  · obtain ⟨j,hj,he⟩ := block D m hD i hm
    apply le_add_of_le_of_nonneg _ (by unfold dist; positivity)
    apply le_trans _ (single_le_sum h hj)
    have hb := one_add_mul_le_pow (show -2 ≤ r-1 by linarith) (i+((j:ℤ)-↑(m/D))*D).natAbs
    rw [show 1+(r-1) = r by ring] at hb
    have hh : ((i+((j:ℤ)-↑(m/D))*D).natAbs:ℝ)+1 ≤ D := by exact_mod_cast he
    unfold geom
    linarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hle)]
  · apply le_add_of_nonneg_of_le (sum_nonneg h)
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by norm_num) (by positivity),dist]
    linarith [show (m:ℝ)+1 ≤ i.natAbs by exact_mod_cast Nat.succ_le_of_lt hm]

include h₀ h₁ in
lemma uniform_lower (n : ℕ) : 1 ≤ 32*(1+(1-r)*P.rms n)*P.run n (geom r) 0 := by
  let m := ⌊2*P.rms n⌋₊
  let D := ⌊1/(2*(1-r))⌋₊ + 1
  have hd : 0 < D := Nat.succ_pos _
  have hd' : (0:ℝ)<D := by positivity
  have hr := P.rms_nonneg n
  have he := sub_pos.mpr h₁
  have hw : ((D:ℝ)-1)*(1-r) ≤ 1/2 := by
    simp only [D,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    linarith [(le_div_iff₀ (by positivity : 0 < 2*(1-r))).mp
      (Nat.floor_le (by positivity : 0 ≤ 1/(2*(1-r))))]
  have h := P.mono n (f := fun _ => 1/2) (blocks r h₀ D m hd hw h₁.le) 0
  rw [P.const,P.add,P.sum,P.mul] at h
  have hu : (∑ j ∈ range (2*(m/D)+1), P.run n (fun i => geom r (i+((j:ℤ)-↑(m/D))*D)) 0) ≤
      (2*((m/D:ℕ):ℝ)+1) * P.run n (geom r) 0 := by
    apply le_trans (b := ∑ _j ∈ range (2*(m/D)+1), P.run n (geom r) 0)
    · apply sum_le_sum; intro j _; rw [P.shift]; exact P.center (geom_peak r h₀ h₁.le) _ _
    · simp
  have hn : 0 ≤ P.run n (geom r) 0 := P.positive n (fun _ => pow_nonneg h₀ _) _
  have hd₁ : 1 < (D:ℝ)*(2*(1-r)) := (div_lt_iff₀ (by positivity)).mp
    (by unfold D; rw [Nat.cast_add,Nat.cast_one]; exact Nat.lt_floor_add_one _)
  have hq : ((m/D:ℕ):ℝ) ≤ 4*(1-r)*P.rms n := by
    apply le_trans Nat.cast_div_le
    rw [div_le_iff₀ hd']
    linarith [show (m:ℝ) ≤ 2*P.rms n from Nat.floor_le (by positivity),
      mul_le_mul_of_nonneg_right hd₁.le hr]
  rcases hr.eq_or_lt with hz|hz
  · rw [← hz]; have e := P.rate_lower r h₀ h₁.le n; rw [← hz] at e; linarith
  have ht : 1/(2*((m:ℝ)+1)) * P.run n dist 0 ≤ 1/4 := by
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [P.first_le n hz,show 2*P.rms n < (m:ℝ)+1 from Nat.lt_floor_add_one _]
  linarith [mul_le_mul_of_nonneg_right hq hn]

include h₀ h₁ in
lemma uniform_upper (n : ℕ) : (1+(1-r)*P.rms n)*P.run n (geom r) 0 ≤ 3 := by
  have h : P.run n (geom r) 0 ≤ 1 := P.bound n (fun _ => pow_le_one₀ h₀ h₁.le) _
  linarith [(le_div_iff₀ (sub_pos.mpr h₁)).mp (P.rate_upper r h₀ h₁ n),
    mul_nonneg (sub_nonneg.mpr h₁.le) (P.positive n (f:=geom r) (fun _ => pow_nonneg h₀ _) 0)]

end Heat.Step
namespace Walk
open Heat.Step
variable (c σ : Rate)

def information (n : ℕ) := affinity c σ ^ n / (1+√(2*ratioRoot σ*(1-affinity c σ)/affinity c σ*n))

lemma noiseless (hσ : σ.val = 0) (n : ℕ) : 1-accuracy c σ n = 1/2*(1-c.val)^n := by
  have h (k : ℕ) : risk c σ k 0 1 = 0 ∧ risk c σ k 1 1 = (1-c.val)^k := by
    have hz (m : ℕ) : risk c σ m 0 0 = 0 := by simpa using risk_scale c σ m 1 1 (le_rfl : (0:ℝ) ≤ 0)
    induction k with
    | zero => simp [zero]
    | succ k ih =>
      have e := swap c σ k 1 0
      simp [risk_step,hσ,hz,ih.1,ih.2,e,pow_succ,mul_comm]
  rw [error_eq,(h n).2]

lemma rms_identity (h : c.val ≤ 2/3) (hs : 0 < σ.val) (ht : σ.val < 1-σ.val) (n : ℕ) :
    √(2*ratioRoot σ*(1-affinity c σ)/affinity c σ*n) =
      (1-ratioRoot σ)*(motion c σ h).rms n := by
  obtain ⟨hr,hl,he,hf⟩ := ratio_spec σ hs ht
  have e : bias σ * (1-ratioRoot σ)^2 = ratioRoot σ * (1-2*bias σ) := by
    have hx := (div_eq_iff hr.ne').mp hf
    linarith [congrArg (ratioRoot σ * ·) he]
  rw [← sqrt_sq (mul_nonneg (sub_nonneg.mpr hl.le) ((motion c σ h).rms_nonneg n)),mul_pow,rms_sq]
  congr 1
  change _ = (1-ratioRoot σ)^2 * (2*(c.val*bias σ / affinity c σ)*n)
  have ha : 1-affinity c σ = c.val*(1-2*bias σ) := by unfold affinity bias; ring
  rw [ha]; linear_combination - (2*c.val/affinity c σ*n) * e

/-- Absolute constants; n, coverage and noise can all vary jointly, including endpoints. -/
theorem universal (h : c.val ≤ 2/3) (hs : σ.val ≤ 1-σ.val) (n : ℕ) :
    information c σ n / 64 ≤ 1-accuracy c σ n ∧ 1-accuracy c σ n ≤ 3/2 * information c σ n := by
  rcases σ.property.1.eq_or_lt with hz|hz
  · rw [noiseless c σ hz.symm]
    have h₀ := pow_nonneg (sub_nonneg.mpr c.property.2) n
    simp [information,affinity,ratioRoot,← hz]; constructor <;> linarith
  rcases hs.eq_or_lt with eq|ht
  · have hσ : σ.val = 1/2 := by linarith
    have he : accuracy c σ n = 1/2 := (uninformative guess c σ eq n).trans (accuracy_zero c σ)
    have ha : affinity c σ = 1 := by
      rw [affinity,← eq,sqrt_mul_self hz.le,hσ]; ring
    rw [he]; norm_num [information,ha]
  obtain ⟨hr,hl,_⟩ := ratio_spec σ hz ht
  let P := motion c σ h
  have hp := P.rms_nonneg n
  have hd : 0 < 1+(1-ratioRoot σ)*P.rms n := by have := sub_pos.mpr hl; positivity
  have hρ := pow_nonneg (affinity_nonneg c σ) n
  have e := transform c σ h hz ht n 0
  rw [neg_zero,zpow_zero] at e
  rw [error_eq,e,information,rms_identity c σ h hz ht]
  constructor
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<64),div_le_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_left (P.uniform_lower _ hr.le hl n) hρ]
  · rw [← mul_div_assoc,le_div_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_left (P.uniform_upper _ hr.le hl n) hρ]

end Walk
end Goodhart
