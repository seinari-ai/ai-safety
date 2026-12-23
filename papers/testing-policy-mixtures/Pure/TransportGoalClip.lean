import Pure.TransportGoalTransfer
import Pure.TransportPrior

/-! One affine tape comparison pays for both high-confidence bounds.
Use rejection to find the pivot and acceptance to find the exceptional row. -/
namespace TransportGame.Pool.Confident
open Finset Categorical
open scoped Classical
noncomputable section
variable {X G D I : Type} [Fintype D] [Fintype I] [Fintype G] [Nonempty G]
  {w : I → ℝ} {p q : I → D → ℝ} {flip : D → D} {T h : ℕ} {ε L δ B : ℝ}
  {e : Audit (X × Option G) D}

private theorem risk (hl : 8 ≤ L) (hd : δ = Real.exp (-L)) :
    δ + Real.exp (L/2)*δ ≤ 1/2 := by
  rw [hd,← Real.exp_add]
  have small (u : ℝ) (hu : u ≤ -4) : Real.exp u ≤ 1/4 := by
    rw [← neg_neg u,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (-u)])
  linarith [small (-L) (by linarith),small (L/2 + -L) (by linarith)]

private theorem complement {A : Type} [Fintype A] {p : A → ℝ} (hp : p ∈ stdSimplex ℝ A) (f : A → ℝ) :
    avg p (fun a => 1 - f a) = 1 - avg p f := by
  simp only [avg,mul_sub,mul_one,sum_sub_distrib,hp.2]

theorem lower [Nonempty X] (H : Confident w p q flip T h ε L) (sol : Solves e ε δ B)
    (hl : 8 ≤ L) (hd : δ = Real.exp (-L)) (cap : (T:ℝ) ≤ (Fintype.card G:ℝ)*(h+1)/16) :
    (T+1:ℝ)/16 ≤ B := by
  let M := Real.exp (L/2)
  have hc : Compared w p q flip T h ε (fun a b => M*a-b ≤ 1/4+M-1) := by
    refine ⟨H.prior,H.live,H.base,H.far,H.convert,fun f hf => ?_⟩
    have z := (H.indist (fun u v => 1-f u v) (fun u v => ⟨by linarith [(hf u v).2],by linarith [(hf u v).1]⟩)).1
    have pm (i : I) (n : ℕ) : iid (p i) n ∈ stdSimplex ℝ _ := joint_mem fun _ => H.live i
    have qm (i : I) (n : ℕ) : iid (q i) n ∈ stdSimplex ℝ _ := joint_mem fun _ => H.base i
    simp only [fun i n => complement (pm i n),fun i n => complement (qm i n),complement H.prior] at z
    unfold M; linarith only [z]
  apply le_trans _ (Unequal.affine hc (Real.exp_pos _).le sol _ cap)
  · linarith [(show (0:ℝ) ≤ T by positivity)]
  · unfold M; linarith [risk hl hd]

theorem rows [Fintype X] (H : Confident w p q flip T T ε L) (sol : Solves e ε δ B)
    (hl : 8 ≤ L) (hd : δ = Real.exp (-L)) : (Fintype.card X:ℝ)*(T+1)/16 ≤ B := by
  let M := Real.exp (L/2)
  have A : AffineSample w p p q T ε (1/4) M := by
    refine ⟨H.prior,H.live,H.live,H.base,H.far,(Real.exp_pos _).le,fun f hf => ?_⟩
    have z := (H.indist (fun a b => f (fun j => (a j,b j))) (fun a b => hf _)).2
    simp only [Unequal.zip_law] at z
    rw [show ∀ u v, avg w (fun i => u i - M*v i) = avg w u - M*avg w v from by
      intro u v; rw [← avg_scale]; simp only [avg,mul_sub,sum_sub_distrib]]
    exact sub_le_iff_le_add.mpr z
  apply le_trans _ (affine_lower sol A)
  have q := mul_le_mul_of_nonneg_left (risk hl hd) (show 0 ≤ (T+1:ℝ)*Fintype.card X by positivity)
  unfold M; linarith only [q,show 0 ≤ (T+1:ℝ)*Fintype.card X by positivity]

#print axioms lower
#print axioms rows
end
end TransportGame.Pool.Confident
