import Pure.TransportNullCount

/-! Predictable tape compensation stopped at a deterministic null cursor. -/
namespace TransportGame.Pool.Crossing
open Finset Real Threshold Compensated
open scoped Classical
noncomputable section
variable {n N : ℕ} {p t T z : ℝ} {g : ℕ → ℝ}

theorem noise_rec (x : Word n) (a : Bool) (p : ℝ) (g : ℕ → ℝ) (j : ℕ) :
    noise p g (Fin.cons a x : Word (n+1)) (j+1) = ((if a then 1 else 0)-p)*g 0 +
      noise p (fun i => g ((if a then 1 else 0)+i)) x j := by
  have e (r : ℕ) : primitive g ((if a then 1 else 0)+r) = (if a then 1 else 0)*g 0 +
      primitive (fun i => g ((if a then 1 else 0)+i)) r := by
    cases a <;> simp only [if_true,Bool.false_eq_true,if_false,zero_add,zero_mul]
    rw [primitive,primitive,Nat.one_add,sum_range_succ',one_mul,add_comm]; simp [Nat.add_comm]
  unfold noise; rw [sum_range_succ']; simp only [prior,Fin.tail_cons,Fin.cons_zero,e]; ring

theorem one_noise (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 1) (a : ℝ) (ha : |a| ≤ 1) :
    avg (bit p) (fun b => exp (t*(((if b then 1 else 0)-p)*a))) ≤ exp (p*t^2) := by
  let f := fun b : Bool => ((if b then 1 else 0)-p)*a
  have k (b : Bool) : exp (t*f b) ≤ t*f b+t^2*f b^2+1 := by
    have u : |t*f b| ≤ 1 := by
      unfold f; rw [abs_mul,abs_mul]; apply mul_le_one₀ ht (by positivity); apply mul_le_one₀ _ (abs_nonneg _) ha
      rw [abs_le]; cases b <;> simp <;> constructor <;> linarith [hp.1,hp.2]
    linarith only [(abs_le.mp (abs_exp_sub_one_sub_id_le u)).2]
  refine le_trans (avg_le (valid hp) k) (le_trans ?_ (add_one_le_exp _))
  have u : a^2 ≤ 1 := by nlinarith [sq_abs a,abs_nonneg a]
  simp only [avg,Fintype.sum_bool,bit,f,if_true,Bool.false_eq_true,if_false]
  linarith only [mul_le_mul_of_nonneg_left u (mul_nonneg hp.1 (sq_nonneg t)),sq_nonneg (p*t*a)]

theorem noise_mgf (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 1) (hg : ∀ i, |g i| ≤ 1) (h : N ≤ n) :
    avg (iid (bit p) n) (fun x => exp (t*noise p g x N)) ≤ exp ((N*p)*t^2) := by
  induction N generalizing n g with
  | zero =>
    have a (x : Word n) : prior x 0 = 0 := by cases n <;> simp [prior]
    simp only [noise,a,primitive,range_zero,sum_empty,mul_zero,sub_zero,exp_zero,Nat.cast_zero,zero_mul,
      avg_const (show iid (bit p) n ∈ stdSimplex ℝ _ from joint_mem fun _ => valid hp),le_refl]
  | succ N ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iid_cons,Nat.cast_succ,show ((N:ℝ)+1)*p*t^2=N*p*t^2+p*t^2 by ring,exp_add]
      simp only [noise_rec,mul_add,exp_add,avg_scale]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_noise hp ht _ (hg 0)) (exp_pos _).le)
      rw [← avg_scale]; apply avg_le (valid hp); intro b; rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (ih (fun _ => hg _) (Nat.le_of_succ_le_succ h)) (exp_pos _).le

variable {D U : Type} [Fintype D] [DecidableEq D] [Fintype U] {w : D → U → ℝ} {V : D → ℕ}

theorem sum_mgf (v : ∀ i, w i ∈ stdSimplex ℝ U) (F : D → U → ℝ) (c : D → ℝ)
    (h : ∀ i, avg (w i) (fun x => exp (t*F i x)) ≤ exp (c i)) :
    avg (joint w) (fun x => exp (t*(∑ i, F i (x i)))) ≤ exp (∑ i, c i) := by
  simp only [mul_sum,exp_sum]; rw [independent w (fun i x => exp (t*F i x))]
  exact prod_le_prod (fun i _ => sum_nonneg fun _ _ => mul_nonneg ((v i).1 _) (exp_pos _).le) fun i _ => h i

theorem null_noise (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : 1 ≤ z) (ht : z ≤ T)
    (g : D → ℕ → ℝ) (hg : ∀ i j, |g i j| ≤ 1) (hv : ∀ i, V i ≤ n) (mass : ∑ i, V i*p ≤ T) :
    avg (joint (fun _ : D => iid (bit p) n)) (fun x => if 2*√T*√z ≤ ∑ i, noise p (g i) (x i) (V i) then 1 else 0) ≤ exp (-z) := by
  let t := √z/√T
  have zp : 0 < z := by linarith
  have tp : 0 < T := by linarith
  have t0 : 0 ≤ t := by unfold t; positivity
  have t1 : |t| ≤ 1 := by rw [abs_of_nonneg t0]; exact (div_le_one (by positivity : 0<√T)).mpr (sqrt_le_sqrt ht)
  have v (_ : D) : iid (bit p) n ∈ stdSimplex ℝ _ := joint_mem fun _ => valid hp
  have a := sum_mgf v (fun i x => noise p (g i) x (V i)) (fun i => V i*p*t^2) (fun i => noise_mgf hp t1 (hg i) (hv i))
  rw [← sum_mul] at a
  apply exp_event (joint_mem v) t0 a
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_right mass (sq_nonneg t)) z) ?_
  unfold t; rw [div_pow,sq_sqrt zp.le,sq_sqrt tp.le]; field_simp; linarith only [sq_sqrt zp.le]

#print axioms null_noise
end
end TransportGame.Pool.Crossing
