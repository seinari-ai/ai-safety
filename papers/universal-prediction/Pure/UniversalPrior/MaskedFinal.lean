import Pure.UniversalPrior.MaskedConstruction
import Pure.UniversalPrior.MaskedReplayComp
import Pure.UniversalPrior.MaskedSelection
import Pure.UniversalPrior.MaskedPositive
import Pure.UniversalPrior.Demuth
import Pure.UniversalPrior.WeakFloor

/-! Simultaneous failure along a prescribed row and target bit. -/
namespace UniversalPrior.Masked
open Weak MeasureTheory
variable {M : Word → ℝ}

def Joint (ν : Measure Path) (α : Path) :=
  Relative.WeakTwo ν α ∧ Relative.Schnorr ν α ∧ Relative.PassLimits ν α

theorem construction (w : System) (hu : Universal M) : ∃ a T K B, Programs a ∧ SReady w M a T K B ∧
    REPred (fun z : ℕ × Round × Word => T z.1 z.2.1 z.2.2) ∧
    REPred (fun z : ℕ × Round × Word => K z.1 z.2.1 z.2.2) := by
  obtain ⟨g,hg,hG⟩ := guards w
  obtain ⟨a,ha,hp,hs⟩ := Oracle.requests ℕ (List Word)
  obtain ⟨b,hb,eb⟩ := re_iff_prim_witness.mp (re_charge w (universal_iff.mp hu).2.1)
  exact ⟨a,_,_,_,hp,assembled hG hs eb,re_sreplay w hg ha hb⟩

theorem joint_simultaneous (w : System) (hu : Universal M) {δ : ℝ} (hd : 0 < δ) :
    ∃ α, Joint w.ν α ∧ ∀ N : ℕ, ∃ n ≥ N, raw M α n < δ ∧ normalized M α n < δ ∧
      α n = w.x ∧ w.row (pref α n) ∧ w.good (pref α n) := by
  have eff : Relative.LowerOpens w.ν := fun {_} _ {_} h =>
    CylinderLaw.lower_opens (ν := w.ν) w.cylinder w.src.lower h
  obtain ⟨a,T,K,B,ha,hr,ht,hk⟩ := construction w hu
  have hit (i) : ∃ v α, reach w K i v ∧ Joint w.ν α ∧ ∀ N : ℕ, ∃ n ≥ N,
      T i v (pref α n) ∧ ¬ charge w M i v (pref α n) ∧ α n = w.x ∧ w.good (pref α n) := by
    obtain ⟨v,H,hv,hc,hm,hj⟩ := schnorr_positive_round w hu ha hr i
    obtain ⟨α,hw,hs,hl,hits⟩ := Relative.joint_fusion w.ν eff
      (fun α n => T i v (pref α n) ∧ ¬ charge w M i v (pref α n) ∧ α n = w.x ∧ w.good (pref α n)) hc hm hj
    exact ⟨v,α,hv,⟨hw,hs,hl⟩,hits⟩
  exact selection w hu hr.legal ht hk hit hd

#print axioms joint_simultaneous
end UniversalPrior.Masked
