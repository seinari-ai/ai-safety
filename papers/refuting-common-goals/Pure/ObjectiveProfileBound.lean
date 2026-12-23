import Pure.ObjectiveHighLow
import Pure.ObjectiveCascade

/-! Unrestricted tangential dimension via higher dyadic differences. -/
namespace ObjectiveTransport.Triple.CPZProof.HL
open Finset Real
noncomputable section

theorem weighted_cascade {m : ℕ} (B S : Finset (Flag m)) (d c : Flag m → ℝ) (r : ℕ) (w : ℝ) :
    cascade (weighted bump B S d c) r w = weighted (profile r) B S d c w := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    simp only [cascade,ih]; unfold weighted
    rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun q _ => ?_
    rw [mul_left_comm _ (c q),← mul_sub,mul_sum,← sum_sub_distrib]
    congr 1; refine sum_congr rfl fun p _ => ?_
    simp only [profile]; rw [show offset p q/(w/2) = 2*(offset p q/w) by ring]; ring

theorem cascade_eq {m : ℕ} (S : Finset (Flag m)) (r : ℕ) (w : ℝ) :
    cascade (incidenceSum bump S) r w = incidenceSum (profile r) S w := by
  rw [← show weighted bump S S (fun _ => 1) (fun _ => 1) = incidenceSum bump S from
    funext (weighted_one bump S),weighted_cascade,weighted_one]

theorem profile_estimate (m r : ℕ) [NeZero m] (hm : m ≤ r+r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Flag m)) (w P L : ℝ), (∀ p ∈ S, p.unit) → 0 < w → w ≤ 1 →
      (∀ p : Flag m, (count S w (4*w) 4 p : ℝ) ≤ P) →
      (∀ p : Flag m, (count S 4 (4*w) w p : ℝ) ≤ L) →
      (incidenceSum (profile r) S w)^2 * w^m ≤ C*(1+|log w|) * S.card^2 * P * L :=
  discrepancy m r hm (profile r) (profile_smooth r) (profile_zero r) (profile_primitive r)

theorem weighted_estimate (m r : ℕ) [NeZero m] (hm : m ≤ r+r ∨ (Odd r ∧ m ≤ r+r+2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B S : Finset (Flag m)) (d c : Flag m → ℝ) (w P L : ℝ),
      (∀ p ∈ B, p.unit) → (∀ q ∈ S, q.unit) → (∀ p ∈ B, |d p| ≤ 1) → (∀ q ∈ S, |c q| ≤ 1) →
      0 < w → w ≤ 1 →
      (∀ p : Flag m, (count S w (4*w) 4 p : ℝ) ≤ P) →
      (∀ p : Flag m, (count B 4 (4*w) w p : ℝ) ≤ L) →
      (cascade (weighted bump B S d c) r w)^2 * w^m ≤ C*(1+|log w|) * B.card * S.card * P * L := by
  simp only [weighted_cascade]
  rcases hm with h|⟨odd,h⟩
  · exact bilinear m r h (profile r) (profile_smooth r) (profile_zero r) (profile_primitive r)
  exact bilinear m (r+1) (by omega) (profile r) (profile_smooth r) (profile_zero r) (profile_extra odd)

#print axioms weighted_estimate
theorem cascade_estimate (m r : ℕ) [NeZero m] (hm : m ≤ r+r ∨ (Odd r ∧ m ≤ r+r+2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Flag m)) (w P L : ℝ), (∀ p ∈ S, p.unit) → 0 < w → w ≤ 1 →
      (∀ p : Flag m, (count S w (4*w) 4 p : ℝ) ≤ P) →
      (∀ p : Flag m, (count S 4 (4*w) w p : ℝ) ≤ L) →
      (cascade (incidenceSum bump S) r w)^2 * w^m ≤ C*(1+|log w|) * S.card^2 * P * L := by
  simp only [cascade_eq]
  rcases hm with h|⟨odd,h⟩
  · exact profile_estimate m r h
  exact discrepancy m (r+1) (by omega) (profile r) (profile_smooth r) (profile_zero r) (profile_extra odd)

#print axioms cascade_estimate
end
end ObjectiveTransport.Triple.CPZProof.HL
