import Pure.ObjectiveSliceSampling
import Pure.ObjectiveSlicePairs
import Pure.ObjectiveDecay

/-! Thick planar high-low with an arbitrary rank-one perturbation of
size w. The same perturbation is retained at both smoothing widths. -/
namespace ObjectiveTransport.Triple.CPZProof.Slice
open MeasureTheory Set Real Finset Metric HL
noncomputable section

theorem beam_energy (G : Source) :
    ∃ A : ℝ, 0 < A ∧ ∀ (B : Finset F) (s z f : F → ℝ) (w : ℝ) (d : F → ℝ),
    (∀ p ∈ B, |s p| ≤ 1 ∧ |z p| ≤ 4 ∧ |f p| ≤ 1) → 0 < w → w ≤ 1 → (∀ p ∈ B, |d p| ≤ 1) →
    (∫ X in Icc (fun _ : Fin 2 => (-2:ℝ)) (fun _ => 2), ∫ Y : ℝ,
      (beamField (iteratedDeriv 2 G.val) w d s z f B X Y)^2) ≤ A*((1+|log w|)*pairs B s z w*w) := by
  obtain ⟨D,hd,h⟩ := decay 2 2 (by decide) G
  obtain ⟨C,hc,t⟩ := pair_sum
  let V := volume.real (closedBall (0 : Chart 2) 3)
  have hv : 0 ≤ V := measureReal_nonneg
  refine ⟨D*C*(V+1),by positivity,?_⟩
  intro B s z f w d hu hw hw1 hab
  have hw' : 0 < w/4 := by positivity
  have hw1' : w/4 ≤ 1 := by linarith
  let L := beam s z f w
  have unit (p) (hp : p ∈ B) : (L p).unit := beam_unit hw hw1 (hu p hp)
  refine (expand L (G.wave 2) d hw' hw1' unit).trans ?_
  have nn := pairs_nn B s z w
  have cost := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (t B s z f w hu hw hw1)
    (show 0 ≤ w/2*V by positivity)) hd.le
  refine le_trans ?_ (cost.trans ?_)
  · rw [sum_product,sum_mul,mul_sum]; refine sum_le_sum fun p hp => ?_
    rw [sum_mul,mul_sum]; refine sum_le_sum fun q hq => ?_
    refine (le_abs_self _).trans ?_; rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (hab p hp) (abs_nonneg _) (hab q hq))).trans
      ((h (L p) (L q) _ hw' hw1' (unit p hp) (unit q hq)).trans
        (mul_le_mul_of_nonneg_left (joint_beam s z f p q hw) hd.le))
  · linarith only [show 0 ≤ D*C*(1+|log w|)*pairs B s z w*w by positivity,
      show 0 ≤ D*C*V*(1+|log w|)*pairs B s z w*w by positivity]

theorem planar : Planar := by
  choose G smooth out eq using profile_pair
  choose A ha en using fun j => beam_energy ⟨G j,smooth j,out j⟩
  let D := ∑ j ∈ range 4, A j
  have hd : 0 < D := sum_pos (fun j _ => ha j) (by simp)
  obtain ⟨K,hk,sample⟩ := sampling
  refine ⟨bump,K*D,1,by positivity,bump.nonneg',fun _ => bump.le_one,?_,?_,?_⟩
  · intro x hx; apply bump.one_of_mem_closedBall
    simpa [bump,Metric.mem_closedBall,Real.dist_eq] using hx
  · intro x hx; exact bumpOut x (by linarith)
  intro Q B x y g s z f w P hq hb hw hw1 hp cap
  have nn := pairs_nn B s z w
  have v := sample Q B x y g s z f w P (D*((1+|log w|)*pairs B s z w*w)) hq hb hw hw1 hp cap
    (profile 1) (profile_smooth 1) (profile_zero 1) (by
      intro j hj d h; rw [← eq j]
      exact (en j B s z f w d hb hw hw1 h).trans (mul_le_mul_of_nonneg_right
        (single_le_sum (f:=A) (fun i _ => (ha i).le) (mem_range.mpr (by omega : j < 4))) (by positivity)))
  let H (q : F) := beamField (profile 1) w (fun _ => 1) s z f B ![x q,g q] (y q/4)
  have hcs : (∑ q ∈ Q, H q)^2 ≤ Q.card * (∑ q ∈ Q, H q ^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq Q (fun _ => (1:ℝ)) H
  have gap : planeSum bump Q B x y g s z f w w - 2*planeSum bump Q B x y g s z f w (w/2) =
      ∑ q ∈ Q, H q := by
    unfold planeSum H beamField; rw [sum_comm (s := Q),mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_; rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [profile,beam_line,Matrix.cons_val_zero,Matrix.cons_val_one,Nat.zero_add,pow_one,one_mul]
    congr 2 <;> ring_nf
  rw [gap,pow_one]; apply le_of_mul_le_mul_right _ hw
  rw [mul_assoc,← sq]; refine (mul_le_mul_of_nonneg_right hcs (sq_nonneg w)).trans ?_
  rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _)).trans_eq (by unfold pairs; ring)

#print axioms planar
end
end ObjectiveTransport.Triple.CPZProof.Slice
