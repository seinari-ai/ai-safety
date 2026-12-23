import Pure.TransportPooled

/-! A batch of n fresh observations of each law. Bounding one scalar
projection suffices for both second moments, including i=j cross terms. -/
namespace TransportGame.Pool
open Finset Real
open scoped Classical
noncomputable section
variable {I D J : Type} [Fintype I] [Fintype D] [Fintype J] {n : ℕ}

def iid (p : D → ℝ) (n : ℕ) := joint (fun _ : Fin n => p)

def hist (u : Fin n → D) (a : D) := hits u a / n

def err (p : D → ℝ) (u : Fin n → D) (a : D) := hist u a - p a

def lin (f g : D → ℝ) := ∑ a, f a * g a

theorem hist_dot (u : Fin n → D) (v : D → ℝ) : lin (hist u) v = (n:ℝ)⁻¹ * ∑ i, v (u i) := by
  simp only [lin,hist,div_eq_inv_mul,mul_assoc,← mul_sum]; congr 1
  simp only [hits,hit,sum_mul,ite_mul,one_mul,zero_mul]; rw [sum_comm]; simp

variable {p : D → ℝ} (hp : p ∈ stdSimplex ℝ D) (hn : 0 < (n:ℝ))

include hp hn in
theorem hist_var (v : D → ℝ) :
    avg (iid p n) (fun u => lin (err p u) v ^ 2) ≤ (∑ a, p a * v a ^ 2) / n := by
  let m := ∑ d, p d * v d
  let f := fun d => v d - m
  have z : avg p f = 0 := by simp [avg,f,m,mul_sub,sum_sub_distrib,← sum_mul,hp.2]
  have eq (u : Fin n → D) : lin (err p u) v = (n:ℝ)⁻¹ * ∑ j, f (u j) := by
    simp only [lin,err,sub_mul,sum_sub_distrib,f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change lin (hist u) v - m = _
    rw [hist_dot]; field_simp
  simp_rw [eq,mul_pow]
  rw [avg_scale,iid,variance (P := fun _ : Fin n => p) (fun _ => hp) (fun _ => f) (fun _ => z)]
  have var : avg p (fun d => f d ^ 2) = (∑ d, p d * v d ^ 2) - m^2 := by
    simp only [avg,f,sub_sq,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← mul_assoc,← sum_mul,hp.2]
    have q : ∑ d, p d * 2 * v d = 2*m := by
      unfold m; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [q]; ring
  simp only [var,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp; nlinarith [sq_nonneg m]

include hp hn in
theorem cell_var (a : D) : avg (iid p n) (fun u => err p u a ^ 2) ≤ p a / n := by
  simpa [lin,hit,mul_ite,ite_pow] using hist_var hp hn (hit a)

variable [DecidableEq I] {P : I → D → ℝ} (hP : ∀ i, P i ∈ stdSimplex ℝ D)

abbrev Batch (I D : Type) (n : ℕ) := I → Fin n → D

def fresh (P : I → D → ℝ) (n : ℕ) := joint (fun i => iid (P i) n)

include hP in
theorem fresh_mem (n : ℕ) : fresh P n ∈ stdSimplex ℝ (Batch I D n) :=
  joint_mem fun i => joint_mem fun _ => hP i

include hP in
theorem fresh_one (i : I) (f : (Fin n → D) → ℝ) :
    avg (fresh P n) (fun u => f (u i)) = avg (iid (P i) n) f :=
  marginal (P := fun i => iid (P i) n) (fun i => joint_mem fun _ => hP i) i f

/-- Weighted cross term calculated on original symbols, averaging out the
random copy choice. The two batches are independent even for a shared law. -/
def cross (P : I → D → ℝ) (t : D → ℝ) (u v : Batch I D n) (i j : I) :=
  lin (err (P j) (v j)) (fun d => t d * err (P i) (u i) d)

include hP hn in
theorem cross_var (t : D → ℝ) (i j : I) :
    avg (pair (fresh P n) (fresh P n)) (fun B => cross P t B.1 B.2 i j ^ 2) ≤
      ∑ d, P j d * P i d * t d ^ 2 / (n:ℝ)^2 := by
  rw [pair_avg]
  have l (u : Batch I D n) : avg (fresh P n) (fun v => cross P t u v i j ^ 2) ≤
      ∑ d, (P j d * t d ^ 2 / n) * err (P i) (u i) d ^ 2 := by
    unfold cross; rw [fresh_one hP j (fun a => lin (err (P j) a) _ ^ 2)]
    refine (hist_var (hP j) hn _).trans_eq ?_
    rw [div_eq_mul_inv,sum_mul]; exact sum_congr rfl fun d _ => by ring
  refine (avg_le (fresh_mem hP _) l).trans ?_
  rw [avg_sum]; refine sum_le_sum fun d _ => ?_
  rw [avg_scale,fresh_one hP i (fun a => err (P i) a d ^ 2)]
  refine (mul_le_mul_of_nonneg_left (cell_var (hP i) hn d)
    (div_nonneg (mul_nonneg ((hP j).1 d) (sq_nonneg _)) hn.le)).trans_eq ?_
  ring

def frob (P : I → D → ℝ) (t : D → ℝ) (B : Batch I D n × Batch I D n) :=
  ∑ i, ∑ j, cross P t B.1 B.2 i j ^ 2

include hP hn in
theorem frob_var (t : D → ℝ) (ht : ∀ d, t d ∈ Set.Icc (0:ℝ) 1) :
    avg (pair (fresh P n) (fresh P n)) (frob P t) ≤
      ((n:ℝ)^2)⁻¹ * ∑ d, mass P d ^ 2 * t d := by
  unfold frob; simp_rw [avg_sum]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => cross_var hn hP t i j).trans ?_
  simp_rw [sum_comm (s := univ (α := I)) (t := univ (α := D))]
  rw [mul_sum]; refine sum_le_sum fun d _ => ?_
  simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
  change mass P d * mass P d * t d ^ 2 * _ ≤ _
  rw [← sq,mul_comm _ ((n:ℝ)^2)⁻¹]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith [(ht d).1,(ht d).2]) (sq_nonneg _)) (by positivity)

#print axioms cross_var
end
end TransportGame.Pool
