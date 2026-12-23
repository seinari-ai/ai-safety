import Goodhart.Affinity
import Goodhart.Uniform

/-! An exact random-walk transform gives matching nonasymptotic prefactors, uniformly over
all sample counts and prompt counts of the raw reference experiment. -/

noncomputable section
namespace Goodhart
open Real Heat Heat.Step
namespace Walk
variable (c σ : Rate)

def bias := √(σ.val * (1-σ.val))
def ratioRoot := √(σ.val / (1-σ.val))
def stepMass := c.val * bias σ / affinity c σ

def scale (n : ℕ) := affinity c σ ^ n / (1+√(2*stepMass c σ*n))

lemma bias_le : bias σ ≤ 1/2 := sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (σ.val-1/2)]⟩

variable (h : c.val ≤ 2/3) (hs : 0 < σ.val) (ht : σ.val < 1-σ.val)

lemma affinity_lb (h : c.val ≤ 2/3) : 0 < affinity c σ := by
  have h₀ := c.property.1
  unfold affinity
  exact add_pos_of_pos_of_nonneg (by linarith) (by positivity)

include h in
lemma lazy : 3 * stepMass c σ ≤ 1 := by
  rw [stepMass,← mul_div_assoc,div_le_iff₀ (affinity_lb _ _ h),one_mul]
  change _ ≤ 1-c.val + 2*c.val*bias σ
  linarith [mul_le_mul_of_nonneg_left (bias_le σ) c.property.1]

def motion (h : c.val ≤ 2/3) : Step := ⟨stepMass c σ,
  div_nonneg (mul_nonneg c.property.1 (sqrt_nonneg _)) (affinity_nonneg _ _), lazy c σ h⟩

include h in
lemma motion_hold : affinity c σ * (1-2*(motion c σ h).s) = 1-c.val := by
  have hp := affinity_lb c σ h
  change affinity c σ * (1-2*(c.val*bias σ/affinity c σ)) = _
  field_simp
  unfold affinity bias; ring

lemma ratio_spec (hs : 0 < σ.val) (ht : σ.val < 1-σ.val) :
    0 < ratioRoot σ ∧ ratioRoot σ < 1 ∧
    bias σ*ratioRoot σ = σ.val ∧ bias σ/ratioRoot σ = 1-σ.val := by
  have hu := hs.trans ht
  have hr : 0 < ratioRoot σ := sqrt_pos_of_pos (div_pos hs hu)
  have ha : (ratioRoot σ)^2 = σ.val/(1-σ.val) := sq_sqrt (div_pos hs hu).le
  have hb : (1-σ.val)*ratioRoot σ = bias σ := by
    rw [bias, ← sqrt_sq (mul_pos hu hr).le, mul_pow,ha]
    congr 1; field_simp
  refine ⟨hr,(sq_lt_sq₀ hr.le zero_le_one).mp (by rw [ha,one_pow]; exact (div_lt_one hu).mpr ht),?_,
    (div_eq_iff hr.ne').mpr hb.symm⟩
  rw [← hb,mul_assoc,← sq,ha,mul_div_cancel₀ _ hu.ne']

lemma risk_scale (n : ℕ) (x y : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    risk c σ n (a*x) (a*y) = a*risk c σ n x y := by
  rw [risk,V_scale _ _ _ _ _ _ ha,risk]; ring

lemma risk_step (n : ℕ) (x y : ℝ) : risk c σ (n+1) x y =
    (1-c.val)*risk c σ n x y + c.val*(risk c σ n ((1-σ.val)*x) (σ.val*y) +
      risk c σ n (σ.val*x) ((1-σ.val)*y)) := by
  simp only [risk,V_step]; ring

include h hs ht in
/-- Exact identity before estimating the walk. The likelihood ratio at displacement k is
r^(2k); an imbalance of k costs a factor r^|k| at decision time. -/
theorem transform (n : ℕ) (k : ℤ) :
    risk c σ n (ratioRoot σ^k) (ratioRoot σ^(-k)) =
      affinity c σ ^ n * (motion c σ h).run n (geom (ratioRoot σ)) k := by
  obtain ⟨hr,hl,he,hf⟩ := ratio_spec σ hs ht
  let r := ratioRoot σ
  let v := bias σ
  have hv : 0 ≤ v := sqrt_nonneg _
  have small (m : ℕ) : r^m ≤ (r^m)⁻¹ := by
    have hh := pow_le_one₀ hr.le hl.le (n:=m)
    exact hh.trans ((one_le_inv₀ (pow_pos hr m)).mpr hh)
  induction n generalizing k with
  | zero =>
    rw [zero,pow_zero,one_mul,run]
    cases k with
    | ofNat j => rw [Int.ofNat_eq_natCast,zpow_neg,zpow_natCast,geom_nat,min_eq_left (small j)]
    | negSucc j =>
      rw [show Int.negSucc j = -↑(j+1) by omega,neg_neg,zpow_neg,zpow_natCast,
        geom_neg,geom_nat,min_eq_right (small _)]
  | succ n ih =>
    have down (i : ℤ) : (1-σ.val)*r^i = v*r^(i-1) := by
      rw [zpow_sub₀ hr.ne',zpow_one]; change _ = bias σ * _
      rw [← hf]; unfold r; ring
    have up (i : ℤ) : σ.val*r^i = v*r^(i+1) := by
      rw [zpow_add₀ hr.ne',zpow_one]; change _ = bias σ * _
      rw [← he]; unfold r; ring
    rw [risk_step,down,up,up,down,show -k+1 = -(k-1) by omega,show -k-1 = -(k+1) by omega,
      risk_scale _ _ _ _ _ hv,risk_scale _ _ _ _ _ hv,ih,ih,ih,run,step,pow_succ]
    have hj : affinity c σ * (motion c σ h).s = c.val*v := mul_div_cancel₀ _ (affinity_lb c σ h).ne'
    rw [← motion_hold c σ h]
    generalize (motion c σ h).run n (geom (ratioRoot σ)) = f
    linear_combination - (affinity c σ ^ n * (f (k-1)+f (k+1))) * hj

include h hs ht in
/-- For all n and c ≤ 2/3, the prefactor is the reciprocal of one plus the tilted RMS.
The two sides differ by a noise-dependent constant independent of both n and c. -/
theorem sharp (n : ℕ) : scale c σ n / 16 ≤ 1-accuracy c σ n ∧
    1-accuracy c σ n ≤ scale c σ n / (1-ratioRoot σ) := by
  obtain ⟨hr,hl,_⟩ := ratio_spec σ hs ht
  let P := motion c σ h
  have h₀ := P.rms_nonneg n
  have hp : 0 < 1+P.rms n := by linarith
  have hρ := pow_nonneg (affinity_nonneg c σ) n
  have hd := sub_pos.mpr hl
  have e := transform c σ h hs ht n 0
  rw [neg_zero,zpow_zero] at e
  rw [error_eq,e]
  change affinity c σ ^ n / (1+P.rms n) / 16 ≤ _ ∧ _ ≤ affinity c σ ^ n / (1+P.rms n) / _
  constructor
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<16), div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left (P.rate_lower _ hr.le hl.le n) hρ]
  · rw [le_div_iff₀ hd,le_div_iff₀ hp]
    have hu := (le_div_iff₀ hd).mp (P.rate_upper _ hr.le hl n)
    linarith [mul_le_mul_of_nonneg_left hu hρ]

end Walk

lemma Source.coverage_lazy (I : Type) [Fintype I] [Nonempty I] (S : Source) :
    (S.coverage I).val ≤ 2/3 := by
  rw [Source.coverage]; apply (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card I)).mpr
  have hc : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  unfold Source.hit Source.safe; nlinarith [sq_nonneg (3*S.r-1)]

open Walk in
theorem Stakes.sharp_regret (I : Type) [Fintype I] [Nonempty I] (R : Stakes) (S : Source)
    (σ : Rate) (hs : 0 < σ.val) (ht : σ.val < 1-σ.val) (n : ℕ) :
    let c := S.coverage I
    R.a * scale c σ n / 8 ≤ R.regret c σ n ∧
    R.regret c σ n ≤ (R.a+R.b) * (scale c σ n / (1-ratioRoot σ)) := by
  have h := sharp _ _ (S.coverage_lazy I) hs ht n
  have hr := R.regret_bounds (S.coverage I) σ n
  exact ⟨le_trans (by linarith [mul_le_mul_of_nonneg_left h.1 R.pos.le]) hr.1,
    hr.2.trans (mul_le_mul_of_nonneg_left h.2 (add_pos R.pos R.bpos).le)⟩

end Goodhart
