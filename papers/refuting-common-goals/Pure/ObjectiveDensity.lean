import Pure.ObjectiveEnvelope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The optimal strip density is the reciprocal of the best local spacing.
Its primitive converts variable spacing into a uniform packing problem. -/
namespace ObjectiveTransport.Envelope
open intervalIntegral
noncomputable section

def K (x : ℝ) := max (3/4) (M x)
def density (x : ℝ) := (3/8) / K x
def F (t : ℝ) := ∫ x in (0:ℝ)..t, density x
def coefficient : ℝ := 1/4 + (3/4)*Real.log (4/3)

theorem K_low (x) : 3/4 ≤ K x := le_max_left _ _
theorem K_pos (x) : 0 < K x := lt_of_lt_of_le (by norm_num) (K_low x)
theorem K_high {x} (hx : x ∈ Set.Icc (0:ℝ) 1) : K x ≤ 1 :=
  max_le (by norm_num) (max_le hx.2 (by linarith [hx.1]))
theorem K_lip (x y) : |K x-K y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_max _ _ _ _).trans; apply max_le
  · simp [abs_nonneg]
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  exact max_le le_rfl (by rw [sub_sub_sub_cancel_left,abs_sub_comm])

theorem int_density (a b) : IntervalIntegrable density MeasureTheory.volume a b := by
  have c : Continuous density := continuous_const.div (by unfold K M; fun_prop) (fun x => (K_pos x).ne')
  exact c.intervalIntegrable _ _

theorem F_cont : Continuous F := continuous_primitive int_density 0
@[simp] theorem F_zero : F 0 = 0 := by simp [F]

theorem F_one : F 1 = coefficient := by
  have right : (∫ x in (3/4:ℝ)..1, density x) = (3/8)*Real.log (4/3) := by
    have e : (∫ x in (3/4:ℝ)..1, density x) = ∫ x in (3/4:ℝ)..1, 3/8*(1/x) := by
      apply integral_congr; rw [Set.uIcc_of_le (by norm_num)]
      intro x hx; have h := hx.1
      simp only [density,K,M,max_eq_left (show 1-x ≤ x by linarith),max_eq_right h]; ring
    rw [e,integral_const_mul,integral_one_div (by rw [Set.uIcc_of_le (by norm_num)]; norm_num)]
    norm_num
  have left : (∫ x in (0:ℝ)..1/4, density x) = (3/8)*Real.log (4/3) := by
    have eq (x : ℝ) : density x = density (1-x) := by simp [density,K,M,max_comm]
    rw [integral_congr (g := fun x => density (1-x)) (fun x _ => eq x),integral_comp_sub_left]
    norm_num; exact right
  have middle : (∫ x in (1/4:ℝ)..3/4, density x) = 1/4 := by
    rw [integral_congr (g := fun _ => (1/2:ℝ)) ?_,integral_const]; norm_num
    rw [Set.uIcc_of_le (by norm_num)]; intro x hx
    have kh : K x = 3/4 := max_eq_left (max_le hx.2 (show 1-x ≤ 3/4 by linarith [hx.1]))
    rw [density,kh]; norm_num
  unfold F coefficient
  rw [← integral_add_adjacent_intervals (int_density 0 (1/4)) (int_density _ 1),
    ← integral_add_adjacent_intervals (int_density (1/4) (3/4)) (int_density _ 1),left,middle,right]; ring

variable {a b m : ℝ}

theorem F_lower (ab : a ≤ b) (hm : ∀ x ∈ Set.Icc a b, K x ≤ m) :
    (3/8)*(b-a) ≤ (F b - F a)*m := by
  have pos := (K_pos a).trans_le (hm a ⟨le_rfl,ab⟩)
  have cmp := integral_mono_on ab (intervalIntegrable_const (c := (3/8:ℝ)/m)) (int_density a b)
    fun x hx => div_le_div_of_nonneg_left (by norm_num) (K_pos x) (hm x hx)
  rw [integral_const,smul_eq_mul] at cmp
  have e : F a + (∫ x in a..b, density x) = F b := integral_add_adjacent_intervals (int_density 0 a) (int_density a b)
  rw [← mul_div_assoc,div_le_iff₀ pos,← show F b - F a = _ from eq_sub_of_add_eq' e |>.symm] at cmp
  linarith

theorem F_upper (ab : a ≤ b) (pos : 0 < m) (hm : ∀ x ∈ Set.Icc a b, m ≤ K x) :
    (F b - F a)*m ≤ (3/8)*(b-a) := by
  have cmp := integral_mono_on ab (int_density a b) (intervalIntegrable_const (c := (3/8:ℝ)/m))
    fun x hx => div_le_div_of_nonneg_left (by norm_num) pos (hm x hx)
  rw [integral_const,smul_eq_mul,← mul_div_assoc,le_div_iff₀ pos] at cmp
  have eq : F b - F a = (∫ x in a..b, density x) := (eq_sub_of_add_eq'
    (integral_add_adjacent_intervals (int_density 0 a) (int_density a b))).symm
  rw [eq]; linarith

theorem F_mono : Monotone F := by
  intro x y h
  have mid : 0 < K x + (y-x) := add_pos_of_pos_of_nonneg (K_pos x) (sub_nonneg.mpr h)
  have le := F_lower (m := K x + (y-x)) h fun t ht => by
    linarith [ht.1,ht.2,(abs_sub_le_iff.mp (K_lip t x)).1,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (le_trans (by linarith) le) mid)

#print axioms F_one
end
end ObjectiveTransport.Envelope
