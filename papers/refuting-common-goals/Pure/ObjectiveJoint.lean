import Pure.ObjectiveWindow
import Pure.ObjectiveBoundary

/-! An exact vertical slice of a sloping tube has length 2w. Integrating
one pointwise slope-shell bound therefore loses no further logarithm. -/
namespace ObjectiveTransport.Triple.CPZProof.HL
open MeasureTheory Set Real Metric
open scoped Classical
noncomputable section
variable {m : ℕ}

def tube (p : Flag m) (w : ℝ) (z : Space m) := ‖z.1‖ ≤ 3 ∧ |z.2-line p z.1| ≤ w

def joint (p q : Flag m) (w : ℝ) (z : Space m) :=
  if tube p w z ∧ |z.2-line q z.1| ≤ w then (w/max w ‖p.c-q.c‖)^m else 0

theorem strip_meas (p : Flag m) (w : ℝ) : MeasurableSet {z : Space m | |z.2-line p z.1| ≤ w} :=
  (isClosed_le (continuous_snd.sub ((lineCont p).comp continuous_fst)).abs continuous_const).measurableSet

theorem tube_meas (p : Flag m) (w : ℝ) : MeasurableSet {z | tube p w z} :=
  (isClosed_le continuous_fst.norm continuous_const).measurableSet.inter (strip_meas p w)

theorem tube_volume (p : Flag m) (w : ℝ) : volume {z | tube p w z} =
    ENNReal.ofReal (2*w) * volume (closedBall (0 : Chart m) 3) := by
  rw [Measure.volume_eq_prod,Measure.prod_apply (tube_meas p w)]
  have eq (x : Chart m) : volume (Prod.mk x ⁻¹' {z | tube p w z}) =
      (closedBall (0 : Chart m) 3).indicator (fun _ => ENNReal.ofReal (2*w)) x := by
    by_cases hx : ‖x‖ ≤ 3
    · rw [indicator_of_mem (by simpa [mem_closedBall] using hx : x ∈ closedBall (0 : Chart m) 3)]
      have e : Prod.mk x ⁻¹' {z | tube p w z} = Icc (line p x-w) (line p x+w) := by
        ext y; simp only [mem_preimage,mem_ofPred_eq,tube,hx,true_and,abs_le,mem_Icc]; constructor <;>
          intro h <;> constructor <;> linarith
      rw [e,volume_Icc]; congr 1; ring
    · simp [tube,hx,indicator,mem_closedBall]
  simp_rw [eq]
  rw [lintegral_indicator measurableSet_closedBall,setLIntegral_const]

private theorem tube_int (p : Flag m) (w a : ℝ) : Integrable
    ({z | tube p w z}.indicator (fun _ => a)) := by
  apply (integrable_indicator_iff (tube_meas p w)).mpr
  refine integrableOn_const ?_; rw [tube_volume]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_closedBall ..).measure_ne_top

theorem joint_int (p q : Flag m) (w : ℝ) : Integrable (joint p q w) := by
  have e : joint p q w = {z : Space m | |z.2-line q z.1| ≤ w}.indicator
      ({z | tube p w z}.indicator (fun _ => (w/max w ‖p.c-q.c‖)^m)) := by
    funext z; simp only [joint,indicator,mem_ofPred_eq]; split_ifs <;> grind
  rw [e]; exact (tube_int p w _).indicator (strip_meas q w)

theorem joint_sum (m : ℕ) [NeZero m] : ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Flag m)) (w L : ℝ),
    (∀ p ∈ S, p.unit) → 0 < w → w ≤ 1 → (∀ p : Flag m, (count S 4 (4*w) w p : ℝ) ≤ L) →
    ∀ p ∈ S, (∑ q ∈ S, ∫ z, joint p q w z) ≤ C*(1+|log w|)*L*w := by
  obtain ⟨C,hC,bc⟩ := boundaryCount m
  let V := volume.real (closedBall (0 : Chart m) 3)
  have hv : 0 ≤ V := measureReal_nonneg
  refine ⟨2*C*(V+1),by positivity,fun S w L unit hw hw1 cap p hp => ?_⟩
  have h (q) (_ : q ∈ S) := joint_int p q w
  rw [← integral_finsetSum S h]
  apply (integral_mono (integrable_finsetSum S h) (tube_int p w (C*(1+|log w|)*L)) ?_).trans
  · rw [integral_indicator_const _ (tube_meas p w),smul_eq_mul,Measure.real,tube_volume,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    have nl := (Nat.cast_nonneg _).trans (cap p)
    change 2*w*V*(C*(1+|log w|)*L) ≤ _
    linarith only [show 0 ≤ C*(1+|log w|)*L*w by positivity]
  intro z; by_cases hz : tube p w z
  · simp only [joint,hz,true_and,indicator_of_mem (show z ∈ {z | tube p w z} from hz)]
    exact bc S w L unit hw hw1 cap p hp z.1 z.2 hz.1
  · simp [joint,hz,indicator]

#print axioms joint_int
#print axioms joint_sum
end
end ObjectiveTransport.Triple.CPZProof.HL
