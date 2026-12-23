import Pure.ObjectivePhase
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-! Spatial fields on the hyperplane chart. -/
namespace ObjectiveTransport.Triple.CPZProof.HL
open MeasureTheory Set Real Finset
noncomputable section
variable {m : ℕ}

def line (p : Flag m) (x : Fin m → ℝ) := p.y + pairing p.c (x-p.x)
def atom (f : ℝ → ℝ) (w : ℝ) (d : Flag m → ℝ) (p : Flag m) (x : Fin m → ℝ) (y : ℝ) :=
  d p * f ((y - line p x) / w)
def field (f : ℝ → ℝ) (w : ℝ) (d : Flag m → ℝ) (S : Finset (Flag m)) (x : Fin m → ℝ) (y : ℝ) :=
  ∑ p ∈ S, atom f w d p x y

lemma lineCont (p : Flag m) : Continuous (line p) := by unfold line pairing; fun_prop

lemma atomCont {f : ℝ → ℝ} (h : Continuous f) (w : ℝ) (d : Flag m → ℝ) (p : Flag m) :
    Continuous (Function.uncurry (atom f w d p)) := by
  unfold Function.uncurry atom
  exact continuous_const.mul (h.comp ((continuous_snd.sub ((lineCont p).comp continuous_fst)).div_const w))

lemma fieldCont {f : ℝ → ℝ} (h : Continuous f) (w : ℝ) (d : Flag m → ℝ) (S : Finset (Flag m)) :
    Continuous (Function.uncurry (field f w d S)) :=
  continuous_finsetSum S fun p _ => atomCont h w d p

end
end ObjectiveTransport.Triple.CPZProof.HL
