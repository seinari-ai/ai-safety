import Pure.ObjectiveSpatial
import Pure.ObjectiveJoint

/-! Localized almost orthogonality from compact primitives. The cutoff is
differentiated 2n times in a steepest direction; the two remaining factors
retain the support of the original strips. -/
namespace ObjectiveTransport.Triple.CPZProof.HL
open MeasureTheory Set Real Finset
noncomputable section
variable {m : ℕ} [NeZero m] {w : ℝ} {p q : Flag m}

theorem charge (χ : Window m) (f : Pulse) (hw : 0 < w) (hw1 : w ≤ 1) (hp : p.unit) (q : Flag m)
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N) (b : ∀ x, |χ.val x| ≤ M) (c : ∀ y, |f.val y| ≤ N) :
    |∫ z, product χ w p q f f z| * (w/max w ‖p.c-q.c‖)^m ≤ M*N*N * ∫ z, joint p q w z := by
  have d := product_int χ hw hw1 hp q f f
  rw [← Real.norm_eq_abs,← integral_const_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (by positivity)) ?_
  rw [← integral_mul_const]
  refine integral_mono (d.norm.mul_const _) ((joint_int p q w).const_mul _) ?_
  intro z; simp only [Real.norm_eq_abs,joint]
  split
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold product; rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (b _) (c _) (abs_nonneg _) hM.le) (c _) (abs_nonneg _) (by positivity)
  · rename_i h; rw [zero_out χ f p q hw z h]; simp

theorem decay (m n : ℕ) [NeZero m] (hm : m ≤ n+n) (F : Source) :
    ∃ D : ℝ, 0 < D ∧ ∀ (p q : Flag m) (w : ℝ), 0 < w → w ≤ 1 → p.unit → q.unit →
      |∫ z, product (window m) w p q (F.wave n) (F.wave n) z| ≤ D * ∫ z, joint p q w z := by
  let χ (i : Fin m) := (((window m).steps i n).steps i n)
  obtain ⟨M,hM,b⟩ := uniform (fun i => (χ i).val) (fun i => (χ i).bound)
  obtain ⟨N,hN,c⟩ := (F.wave 0).bound
  obtain ⟨A,hA,a⟩ := (window m).bound
  obtain ⟨B,hB,l⟩ := (F.wave n).bound
  let k := (m:ℝ)^(n+n)
  refine ⟨max (A*B*B) (k*(M*N*N)),by positivity,?_⟩
  intro p q w hw hw1 hp hq
  have j : 0 ≤ ∫ z, joint p q w z := integral_nonneg fun z => by unfold joint; split <;> positivity
  rcases le_total ‖p.c-q.c‖ w with h|h
  · have e := charge (window m) (F.wave n) hw hw1 hp q hA hB a l
    rw [max_eq_left h,div_self hw.ne',one_pow,mul_one] at e
    exact e.trans (mul_le_mul_of_nonneg_right (le_max_left ..) j)
  obtain ⟨i,e⟩ := steepest p q
  have r := double_move (window m) F n i hw hw1 hp hq
  rw [e] at r
  have ch := charge (χ i) (F.wave 0) hw hw1 hp q hM hN (b i) c
  rw [max_eq_right h] at ch
  have pos := hw.trans_le h
  have kpos : 0 < k := pow_pos (Nat.cast_pos.mpr (NeZero.pos m)) _
  have f : 1 = (‖p.c-q.c‖ / m / w)^(n+n) * (w/‖p.c-q.c‖)^(n+n) * k := by
    unfold k; rw [← mul_pow,← mul_pow]; field_simp; simp
  have u := pow_le_pow_of_le_one (by positivity) ((div_le_one pos).mpr h) hm
  calc
    _ = |∫ z, product (χ i) w p q (F.wave 0) (F.wave 0) z| * (w/‖p.c-q.c‖)^(n+n) * k := by
      unfold χ; rw [← r,mul_assoc,mul_assoc,← mul_assoc _ _ k,← f,mul_one]
    _ ≤ M*N*N * (∫ z, joint p q w z) * k := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left u (abs_nonneg _)).trans ch) kpos.le
    _ = k*(M*N*N) * ∫ z, joint p q w z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) j

#print axioms decay
end
end ObjectiveTransport.Triple.CPZProof.HL
