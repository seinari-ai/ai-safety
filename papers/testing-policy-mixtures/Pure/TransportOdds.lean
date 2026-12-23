import Pure.TransportTape

/-! A finite product comparison. The weighted square contrast factors across
independent slots; the product law needs no limit or Poisson comparison. -/
namespace TransportGame.Pool.Odds
open Finset Real
open scoped Classical
noncomputable section
variable {D I : Type} [Fintype D] [Fintype I] {p q : D → ℝ}

def cross (p q r : D → ℝ) := ∑ d, p d * q d / r d

def chi (p q : D → ℝ) := ∑ d, (p d-q d)^2 / q d

theorem chi_eq (hp : p ∈ stdSimplex ℝ D) (hq : q ∈ stdSimplex ℝ D) (pos : ∀ d, 0 < q d) :
    chi p q = cross p p q - 1 := by
  have eq (d : D) : (p d-q d)^2/q d = p d*p d/q d - 2*p d + q d := by
    have := pos d; field_simp; ring
  simp only [chi,cross,eq,sum_add_distrib,sum_sub_distrib,← mul_sum,hp.2,hq.2]; ring

variable [DecidableEq I]
theorem cross_joint (p q r : D → ℝ) :
    cross (joint (fun _ : I => p)) (joint (fun _ : I => q)) (joint (fun _ : I => r)) =
    cross p q r ^ Fintype.card I := by
  unfold cross joint
  simp only [← prod_mul_distrib,← prod_div_distrib]
  rw [← Fintype.prod_sum (fun _ : I => fun d => p d*q d/r d),prod_const,card_univ]

omit [Fintype D] [DecidableEq I] in
theorem pos_joint (h : ∀ d, 0 < q d) (u : I → D) : 0 < joint (fun _ : I => q) u :=
  prod_pos fun _ _ => h _

omit [DecidableEq I] [Fintype I] in
theorem one_gap (hq : q ∈ stdSimplex ℝ D) (pos : ∀ d, 0 < q d)
    (f : D → ℝ) (hf : ∀ d, f d ∈ Set.Icc (0:ℝ) 1) :
    avg p f - avg q f ≤ 4 * chi p q + 1/16 := by
  have step (d : D) : p d * f d - q d * f d ≤ 4*((p d-q d)^2/q d) + q d/16 := by
    rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ (pos d)]
    obtain ⟨l,r⟩ := hf d
    linarith only [sq_nonneg (2*(p d-q d) - q d*f d/4),
      mul_le_mul_of_nonneg_left (show f d^2 ≤ 1 by nlinarith) (sq_nonneg (q d))]
  have z := sum_le_sum (s := univ) (fun d _ => step d)
  simpa only [avg,chi,sum_sub_distrib,sum_add_distrib,← mul_sum,div_eq_mul_inv,← sum_mul,hq.2] using z

theorem product_gap (hp : p ∈ stdSimplex ℝ D) (hq : q ∈ stdSimplex ℝ D) (pos : ∀ d, 0 < q d)
    (small : (Fintype.card I:ℝ)*chi p q ≤ 1/1024)
    (f : (I → D) → ℝ) (hf : ∀ d, f d ∈ Set.Icc (0:ℝ) 1) :
    avg (joint (fun _ : I => p)) f - avg (joint (fun _ : I => q)) f ≤ 1/8 := by
  have n := joint_mem (fun _ : I => hp)
  have m := joint_mem (fun _ : I => hq)
  have z := one_gap (p := joint (fun _ : I => p)) m (pos_joint pos) f hf
  rw [chi_eq n m (pos_joint pos),cross_joint,← sub_add_cancel (cross p p q) 1,← chi_eq hp hq pos] at z
  have nn : 0 ≤ chi p q := sum_nonneg fun d _ => div_nonneg (sq_nonneg _) (pos d).le
  have h : (chi p q + 1)^Fintype.card I ≤ exp (1/1024) := by
    refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans ?_
    rw [← exp_nat_mul]; exact exp_le_exp.mpr small
  have y := add_one_le_exp (-(1/1024))
  rw [exp_neg] at y
  have u := (le_inv_comm₀ (by norm_num : (0:ℝ) < -(1/1024)+1) (exp_pos _)).mp y
  linarith

/-- Averaging the local laws before taking their product is exact for a
fresh latent variable per coordinate. -/
theorem mixture {J : Type} [Fintype J] (w : J → ℝ) (p : J → D → ℝ) (f : (I → D) → ℝ) :
    avg (joint (fun _ : I => w)) (fun v => avg (joint (fun i => p (v i))) f) =
    avg (joint (fun _ : I => fun d => avg w (fun j => p j d))) f := by
  unfold avg; simp only [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp only [← mul_assoc,← sum_mul,joint,← prod_mul_distrib]
  rw [Fintype.prod_sum (fun i j => w j * p j (d i))]

end
end TransportGame.Pool.Odds
