import Approx.Potential

/-! # Uniform finite Gram approximation -/

noncomputable section
open Finset Real
open scoped Classical
namespace ConvexReports.Approx.JL

variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] {δ : ℝ} {d k : ℕ}

def dot (x y : Vector I) := ∑ i, x i * y i

omit [DecidableEq I] in
theorem lengths (x y : Vector I) (hx : sq x ≤ 2) (hy : sq y ≤ 2) :
    sq (x+y) ≤ 8 ∧ sq (x-y) ≤ 8 := by
  have h : sq (x+y) + sq (x-y) = 2 * (sq x + sq y) := by
    simp only [sq,← sum_add_distrib,mul_sum,Pi.add_apply,Pi.sub_apply]
    exact sum_congr rfl fun _ _ => by ring
  constructor <;> linarith [sq_nonneg' (x-y),sq_nonneg' (x+y)]

theorem polarization (x y : Vector I) (t : Finset I) :
    error (x+y) t - error (x-y) t = 4 * (draw x univ t * draw y univ t - dot x y) := by
  have hp : draw (x+y) univ t = draw x univ t + draw y univ t := by
    simp only [draw,← sum_add_distrib,Pi.add_apply]
    exact sum_congr rfl fun _ _ => by split <;> ring
  have hm : draw (x-y) univ t = draw x univ t - draw y univ t := by
    simp only [draw,← sum_sub_distrib,Pi.sub_apply]
    exact sum_congr rfl fun _ _ => by split <;> ring
  have he : sq (x+y) - sq (x-y) = 4 * dot x y := by
    simp only [sq,dot,← sum_sub_distrib,mul_sum,Pi.add_apply,Pi.sub_apply]
    exact sum_congr rfl fun _ _ => by ring
  rw [error,error,hp,hm]; linarith

omit [DecidableEq I] in
theorem gram (x : T → Vector I) (hx : ∀ i, sq (x i) ≤ 2) (hp : 0 < δ) (hr : δ ≤ 1)
    (hd : 0 < d) (ht : Fintype.card T ≤ 2^k) (hb : 1024*(2*k+2:ℝ) ≤ δ^2*d) :
    ∃ f g : T → Vector (Fin d), ∀ i j, |dot (x i) (x j) - dot (f i) (g j)| ≤ δ := by
  classical
  let z : (T × T) × Bool → Vector I := fun p => if p.2 then x p.1.1 + x p.1.2 else x p.1.1 - x p.1.2
  have hz (p) : sq (z p) ≤ 8 := by
    unfold z; split; exact (lengths _ _ (hx _) (hx _)).1; exact (lengths _ _ (hx _) (hx _)).2
  have he : 2 * (Fintype.card ((T × T) × Bool):ℝ) ≤ exp (δ^2*d/1024) := by
    have h : 2 * Fintype.card ((T × T) × Bool) ≤ 2^(2*k+2) := by
      simp only [Fintype.card_prod,Fintype.card_bool,pow_add,mul_comm 2 k,pow_mul]
      calc
        _ ≤ 2 * ((2^k * 2^k)*2) := by gcongr
        _ = _ := by ring
    refine (show 2 * (Fintype.card ((T × T) × Bool):ℝ) ≤ 2^(2*k+2) by exact_mod_cast h).trans ?_
    apply (pow_le_pow_left₀ (by norm_num) (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) _).trans
    rw [← exp_nat_mul,exp_le_exp]; push_cast; linarith
  obtain ⟨r,h⟩ := norms z hz hp hr he
  let f (i : T) (u : Fin d) := draw (x i) univ (r u)
  refine ⟨f,fun j u => f j u / d,fun i j => ?_⟩
  have h₁ : |residual (x i+x j) r| ≤ δ*d := h ((i,j),true)
  have h₂ : |residual (x i-x j) r| ≤ δ*d := h ((i,j),false)
  have hh : residual (x i+x j) r - residual (x i-x j) r =
      4 * (dot (f i) (f j) - d * dot (x i) (x j)) := by
    rw [residual,residual,← sum_sub_distrib]; simp only [polarization,← mul_sum,sum_sub_distrib,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; rfl
  have hh' : dot (f i) (fun u => f j u / d) = dot (f i) (f j) / d := by
    simp [dot,Finset.sum_div,mul_div_assoc]
  have hq : (0:ℝ) < d := by exact_mod_cast hd
  rw [hh',show dot (x i) (x j) - dot (f i) (f j) / d = (dot (x i) (x j) * d - dot (f i) (f j)) / d by field_simp,abs_div,abs_of_pos hq,div_le_iff₀ hq]
  have hp' := mul_pos hp hq
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2])

end ConvexReports.Approx.JL
