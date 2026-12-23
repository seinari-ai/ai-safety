import Pure.TransportIndependent

/-! Pooled flattening by leave-one-out. No binomial or equal-law assumption. -/
namespace TransportGame.Pool
open Finset Real
open scoped Classical
noncomputable section
variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq I]

def hit (a d : D) : ℝ := if d = a then 1 else 0

omit [Fintype D] in
theorem hit_pos (a d : D) : 0 ≤ hit a d := by unfold hit; split <;> norm_num

def hits (u : I → D) (a : D) := ∑ i, hit a (u i)

omit [Fintype D] [DecidableEq I] in
theorem hits_pos (u : I → D) (a : D) : 0 ≤ hits u a := sum_nonneg fun _ _ => hit_pos _ _

omit [Fintype D] in
theorem split_hits (u : I → D) (a : D) (i : I) :
    hits u a = hit a (u i) + hits (fun j : {j // j ≠ i} => u j) a := by
  unfold hits; rw [Fintype.sum_eq_add_sum_compl i]; congr 1
  exact sum_subtype ({i}ᶜ : Finset I) (p := fun j => j ≠ i) (fun j => by simp) _

variable {P : I → D → ℝ}

theorem reciprocal (hp : ∀ i, P i ∈ stdSimplex ℝ D) (a : D) :
    (∑ i, P i a) * avg (joint P) (fun u => (1+hits u a)⁻¹) ≤ 1 := by
  have one (i : I) : P i a * avg (joint P) (fun u => (1+hits u a)⁻¹) ≤
      avg (joint P) (fun u => hit a (u i) / hits u a) := by
    let H (v : {j // j ≠ i} → D) := (1+hits v a)⁻¹
    have l (u : I → D) : (1+hits u a)⁻¹ ≤ H (fun j => u j) := by
      unfold H; apply inv_anti₀ (by linarith [hits_pos (fun j : {j // j ≠ i} => u j) a]); rw [split_hits u a i]; linarith [hit_pos a (u i)]
    refine (mul_le_mul_of_nonneg_left (avg_le (joint_mem hp) l) ((hp i).1 a)).trans_eq ?_
    have eq (u : I → D) : hit a (u i) / hits u a = hit a (u i) * H (fun j => u j) := by
      rw [split_hits u a i]; unfold H hit; split <;> simp [div_eq_mul_inv]
    simp_rw [eq]
    rw [remove P i (fun _ v => H v),avg_const (hp _),remove P i (fun d v => hit a d * H v)]
    simp only [avg_scale]; simp [avg,hit,ite_mul,mul_ite]
  rw [sum_mul]
  refine (sum_le_sum (fun i _ => one i)).trans ?_
  rw [← avg_sum (joint P) (fun u i => hit a (u i) / hits u a)]
  refine (avg_le (joint_mem hp) (g := fun _ => 1) fun u => ?_).trans_eq (avg_const (joint_mem hp) 1)
  simp only [div_eq_mul_inv,← sum_mul]; change hits u a * (hits u a)⁻¹ ≤ 1
  by_cases h : hits u a = 0
  · simp [h]
  · rw [mul_inv_cancel₀ h]

def prelim (P : I → D → ℝ) (s : ℕ) := joint (fun j : I × Fin s => P j.1)

def mass (P : I → D → ℝ) (d : D) := ∑ i, P i d

def flatten (u : I → D) (a : D) := (1+hits u a)⁻¹

omit [Fintype D] [DecidableEq I] in
theorem flatten_pos (u : I → D) (a : D) : 0 < flatten u a :=
  inv_pos.mpr (by linarith [hits_pos u a])

omit [Fintype D] [DecidableEq I] in
theorem flatten_le (u : I → D) (a : D) : flatten u a ≤ 1 := by
  rw [flatten,inv_le_one_iff₀]; exact Or.inr (by linarith [hits_pos u a])

omit [DecidableEq I] in
theorem dimension (u : I → D) : ∑ a, (1+hits u a) = (Fintype.card D:ℝ) + Fintype.card I := by
  unfold hits hit; rw [sum_add_distrib,sum_comm (s := univ (α := D)) (t := univ (α := I))]; simp

theorem pooled (hp : ∀ i, P i ∈ stdSimplex ℝ D) {s : ℕ} (hs : 0 < (s:ℝ)) :
    avg (prelim P s) (fun u => ∑ a, (mass P a)^2 * flatten u a) ≤ Fintype.card I / (s:ℝ) := by
  rw [avg_sum,le_div_iff₀ hs,sum_mul]
  have total : ∑ a, mass P a = (Fintype.card I:ℝ) := by unfold mass; rw [sum_comm]; simp [(hp _).2]
  refine le_trans ?_ total.le; refine sum_le_sum fun a _ => ?_
  rw [avg_scale]
  have h := reciprocal (P := fun j : I × Fin s => P j.1) (fun i => hp i.1) a
  have eq : ∑ j : I × Fin s, P j.1 a = s * mass P a := by
    simp [Fintype.sum_prod_type,mass,mul_sum]
  rw [eq] at h
  change (s:ℝ) * mass P a * avg (prelim P s) (fun u => flatten u a) ≤ 1 at h
  have pos : 0 ≤ mass P a := sum_nonneg fun i _ => (hp i).1 a
  linarith only [mul_le_mul_of_nonneg_right h pos]

#print axioms pooled
end
end TransportGame.Pool
