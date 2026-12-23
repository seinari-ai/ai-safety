import Approx.Round

/-! # From a one-sided cube bound to a two-sided spectral bound

An elementary finite proof. There is no loss in the alphabet size and
no measure construction. The diagonal trace must vanish.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.Ball
open JL

variable {X : Type*} [DecidableEq X] [Fintype X] {U : Mat X} {K r : ℝ}

theorem slack_twin (h : Good U) : twin (slack U) := by
  intro i j
  have he : gram U i j = gram U j i := by
    simp only [gram,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,outer]
    exact congrArg (_ * ·) (sum_congr rfl fun _ _ => mul_comm ..)
  simp only [slack,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,he,eye,h.flip i j,eq_comm (a := i)]

theorem price (F : Dual ℝ (Mat X)) (he : F (eye X) = 0)
    (hc : ∀ x, (∀ i, |x i| ≤ 2) → F (outer x) ≤ K) (hu : Good U) : F U ≤ 64*K := by
  obtain ⟨V,hv,hh⟩ := (compact X).exists_isMaxOn ⟨U,hu⟩ F.continuous_of_finiteDimensional.continuousOn
  have hv' : Good V := hv
  have hl := hh (show -( (1/64:ℝ)⁻¹ • slack V) ∈ {U | Good U} from
    (scaled (slack_twin hv') (slack_small hv') (by norm_num)).neg)
  change F _ ≤ F V at hl
  simp only [map_neg,map_smul,slack,map_sub,he,smul_eq_mul] at hl
  have hg : F (gram V) ≤ K := by
    rw [gram,map_smul,map_sum,smul_eq_mul,inv_mul_le_iff₀ (by positivity)]
    simpa using sum_le_sum (s := univ) (fun t _ => hc (sample V t) (size V t))
  exact (hh hu).trans (by change F V ≤ _; linarith)

theorem dual (F : Dual ℝ (Mat X)) (he : F (eye X) = 0)
    (hc : ∀ x, (∀ i, |x i| ≤ 2) → F (outer x) ≤ K) (hs : twin U) (hb : bound U r)
    (hr : 0 < r) : |F U| ≤ 64*K*r := by
  have hu := scaled hs hb hr
  have h₁ := price F he hc hu
  have h₂ := price F he hc hu.neg
  rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ hr] at h₁
  rw [map_neg,map_smul,smul_eq_mul,← mul_neg,inv_mul_le_iff₀ hr] at h₂
  exact abs_le.mpr (by constructor <;> linarith)

end ConvexReports.Approx.Ball
