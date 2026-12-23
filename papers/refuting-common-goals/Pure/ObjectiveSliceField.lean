import Pure.ObjectiveSlice
import Pure.ObjectiveWindow

/-! Encode a thickness-w bilinear perturbation as a second slope of size O(w).
Divide heights by four to keep every lifted flag in the unit chart. -/
namespace ObjectiveTransport.Triple.CPZProof.Slice
open Finset Real HL
noncomputable section

def beam (s z f : F → ℝ) (w : ℝ) (p : F) : F := ⟨0,z p/4, ![s p/2,w*f p/2]⟩

def beamField (φ : ℝ → ℝ) (w : ℝ) (d s z f : F → ℝ) (B : Finset F) (X : Fin 2 → ℝ) (Y : ℝ) :=
  ∑ p ∈ B, d p * φ ((Y - line (beam s z f w p) X) / (w/4))

theorem beam_line (s z f : F → ℝ) (w : ℝ) (p : F) (X : Fin 2 → ℝ) :
    line (beam s z f w p) X = (z p+s p*X 0+w*f p*X 1)/4 := by
  simp [line,beam,pairing,Fin.sum_univ_two]; ring

theorem beam_unit {s z f : F → ℝ} {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) {p : F}
    (h : |s p| ≤ 1 ∧ |z p| ≤ 4 ∧ |f p| ≤ 1) : (beam s z f w p).unit := by
  refine ⟨fun i => by simp [beam],by simp [beam,abs_div]; linarith [h.2.1],fun i => ?_⟩
  fin_cases i <;> simp [beam,abs_div,abs_mul,abs_of_pos hw]
  · linarith [h.1]
  · linarith [mul_le_of_le_one_right hw.le h.2.2]

end
end ObjectiveTransport.Triple.CPZProof.Slice
