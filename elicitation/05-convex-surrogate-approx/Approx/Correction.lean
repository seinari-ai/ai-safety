import Approx.Leverage

/-!
# A diagonal retained up to a small correction

The columns of `diag D - C` are orthogonal to W. Each *row* of C has small
Euclidean norm, including on the coordinates of W with large leverage.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx

variable {I : Type*} [Fintype I]

structure Correction (W : Submodule ℝ (Vector I)) (t : ℝ) where
  D : Vector I
  C : I → Vector I
  range : ∀ i, 0 < D i ∧ D i ≤ 1
  mass : t * (Fintype.card I - ∑ i, D i) ≤ 4 * finrank ℝ W
  cost : ∀ i, sq (C i) ≤ t
  kills : ∀ w ∈ W, ∀ v : Vector I, ∑ i, w i * (D i * v i - ∑ j, C i j * v j) = 0

def correct (W : Submodule ℝ (Vector I)) {t : ℝ} (ht : 0 < t) : Correction W t := by
  let D := (rescale W ht).choose
  obtain ⟨hD,h⟩ := (rescale W ht).choose_spec
  let f := LinearMap.mulLeft ℝ D
  let V := W.map f
  let p := projector V
  let C (i j : I) := D i * p.P i j
  refine ⟨D,C,hD.1,?_,?_,?_⟩
  · have he (i) : t * (1-D i) ≤ 4*p.P i i := by
      have hnonneg : 0 ≤ p.P i i := (sq_nonneg' _).trans_eq (p.diag i)
      by_cases e : D i = 1
      · rw [e,sub_self,mul_zero]; positivity
      obtain ⟨w,hw,hn,hb⟩ := hD.2 i e
      have hw' : D*w ∈ V := Submodule.mem_map_of_mem hw
      have h₁ : 0 < sq (D*w) := (sq_pos_of_ne_zero hn).trans_le (entry_le (D*w) i)
      have h₂ : t ≤ 4*p.P i i := by
        apply le_of_mul_le_mul_right _ h₁
        rw [mul_assoc]
        exact hb.trans (mul_le_mul_of_nonneg_left (p.bound i _ hw') (by norm_num))
      exact le_trans (by nlinarith [(hD.1 i).1] : t * (1-D i) ≤ t) h₂
    have hk := sum_le_sum (s := univ) (fun i _ => he i)
    rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hk
    have hd : (finrank ℝ V : ℝ) ≤ finrank ℝ W := by exact_mod_cast Submodule.finrank_map_le f W
    exact hk.trans (mul_le_mul_of_nonneg_left (p.trace.trans hd) (by norm_num))
  · intro i
    have eq : sq (C i) = D i ^ 2 * p.P i i := by
      simp only [C,sq,mul_pow,← mul_sum]
      exact congrArg (D i ^ 2 * ·) (p.diag i)
    rw [eq]
    obtain ⟨w,hw,he⟩ := p.mem i
    change D*w = p.P i at he
    have hd : 0 ≤ p.P i i := (sq_nonneg' _).trans_eq (p.diag i)
    rcases hd.eq_or_lt with hz|hz
    · rw [← hz,mul_zero]; exact ht.le
    have hh : D i^2 * ((D*w) i)^2 ≤ t * sq (D*w) := h i w hw
    rw [he,p.diag,pow_two (p.P i i),← mul_assoc] at hh
    exact le_of_mul_le_mul_right hh hz
  · intro w hw v
    have hfix := p.fixes (D*w) (Submodule.mem_map_of_mem hw)
    simp only [C,mul_sub,sum_sub_distrib,mul_sum]
    rw [sub_eq_zero,sum_comm (f := fun i j => w i * (D i * p.P i j * v j))]
    refine sum_congr rfl fun j _ => ?_
    calc
      _ = (D*w) j * v j := by simp only [Pi.mul_apply]; ring
      _ = (∑ i, p.P j i * (D*w) i) * v j := by rw [hfix]
      _ = _ := by
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by rw [p.flip i j,Pi.mul_apply]; ring

end ConvexReports.Approx
