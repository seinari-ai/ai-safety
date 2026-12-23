import Pure.TransportQuadratic

/-! Finite products of (possibly different) reset laws. -/
namespace TransportGame.Pool
open Finset
open scoped Classical
noncomputable section
variable {I D J : Type} [Fintype I] [Fintype D] [Fintype J]

def avg (w f : D → ℝ) := ∑ d, w d * f d

theorem avg_sum (w : D → ℝ) (f : D → I → ℝ) :
    avg w (fun o => ∑ i, f o i) = ∑ i, avg w (fun o => f o i) := by
  simp only [avg,mul_sum]; rw [sum_comm]

theorem avg_scale (w : D → ℝ) (c : ℝ) (f : D → ℝ) :
    avg w (fun o => c * f o) = c * avg w f := by
  unfold avg; rw [mul_sum]; exact sum_congr rfl fun i _ => mul_left_comm ..

theorem avg_le {w f g : D → ℝ} (hw : w ∈ stdSimplex ℝ D) (h : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw.1 i)

theorem avg_const {w : D → ℝ} (hw : w ∈ stdSimplex ℝ D) (c : ℝ) : avg w (fun _ => c) = c := by
  rw [avg,← sum_mul,hw.2,one_mul]

variable [DecidableEq I]

def joint (P : I → D → ℝ) (u : I → D) := ∏ i, P i (u i)

variable {P : I → D → ℝ} (hp : ∀ i, P i ∈ stdSimplex ℝ D)

theorem joint_mem (hp : ∀ i, P i ∈ stdSimplex ℝ D) : joint P ∈ stdSimplex ℝ (I → D) := by
  refine ⟨fun u => prod_nonneg fun i _ => (hp i).1 _,?_⟩
  unfold joint; rw [← Fintype.prod_sum P]; simp [(hp _).2]

theorem independent (P : I → D → ℝ) (f : I → D → ℝ) :
    avg (joint P) (fun u => ∏ i, f i (u i)) = ∏ i, avg (P i) (f i) := by
  simp only [avg,joint,← prod_mul_distrib]; exact (Fintype.prod_sum (fun i d => P i d*f i d)).symm

/-- Condition on the i-th symbol by removing just that factor. -/
theorem remove (P : I → D → ℝ) (i : I) (f : D → ({j // j ≠ i} → D) → ℝ) :
    avg (joint P) (fun u => f (u i) (fun j => u j)) =
    avg (P i) (fun d => avg (joint (fun j : {j // j ≠ i} => P j)) (f d)) := by
  unfold avg; simp only [mul_sum]; rw [← Fintype.sum_prod_type' (fun d u => P i d * (joint (fun j : {j // j ≠ i} => P j) u * f d u))]
  refine Fintype.sum_equiv (Equiv.piSplitAt i (fun _ => D)) _ _ fun u => ?_
  rw [Equiv.piSplitAt_apply,← mul_assoc]; congr 1
  unfold joint; rw [Fintype.prod_eq_prod_compl_mul i,mul_comm]
  congr 1; exact prod_subtype ({i}ᶜ : Finset I) (p := fun j => j ≠ i) (fun j => by simp) (fun j => P j (u j))

include hp in
theorem marginal (i : I) (f : D → ℝ) : avg (joint P) (fun u => f (u i)) = avg (P i) f := by
  rw [remove P i (fun d _ => f d)]; simp only [avg_const (joint_mem (fun j : {j // j ≠ i} => hp j))]

include hp in
theorem distinct (i j : I) (h : j ≠ i) (f g : D → ℝ) :
    avg (joint P) (fun u => f (u i) * g (u j)) = avg (P i) f * avg (P j) g := by
  rw [remove P i (fun d r => f d * g (r ⟨j,h⟩))]
  simp only [avg_scale,marginal (fun a : {j // j ≠ i} => hp a)]
  simp only [avg,← mul_assoc,← sum_mul]

include hp in
theorem variance (f : I → D → ℝ) (center : ∀ i, avg (P i) (f i) = 0) :
    avg (joint P) (fun u => (∑ i, f i (u i))^2) = ∑ i, avg (P i) (fun d => f i d ^ 2) := by
  simp only [sq,sum_mul,mul_sum,avg_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · exact marginal hp i (fun d => f i d * f i d)
  · intro j _ h; rw [distinct hp j i h.symm,center,zero_mul]
  · simp

def pair (p : I → ℝ) (q : J → ℝ) (u : I × J) := p u.1 * q u.2

omit [DecidableEq I] in
theorem pair_avg (p : I → ℝ) (q : J → ℝ) (f : I × J → ℝ) :
    avg (pair p q) f = avg p (fun i => avg q (fun j => f (i,j))) := by
  simp only [avg,pair,Fintype.sum_prod_type,mul_assoc,mul_sum]

omit [DecidableEq I] in
theorem pair_mem {p : I → ℝ} {q : J → ℝ} (h : p ∈ stdSimplex ℝ I) (k : q ∈ stdSimplex ℝ J) :
    pair p q ∈ stdSimplex ℝ (I × J) := by
  refine ⟨fun u => mul_nonneg (h.1 _) (k.1 _),?_⟩
  simp only [pair,Fintype.sum_prod_type,← mul_sum,k.2,mul_one,h.2]

end
end TransportGame.Pool
