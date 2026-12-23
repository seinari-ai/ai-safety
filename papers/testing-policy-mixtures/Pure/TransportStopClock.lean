import Pure.TransportSlots
import Pure.TransportClockGap

/-! Complete a truncated success clock by the number of successes still
owed at the end of the tape. This preserves every clipped crossing and
gives a finite exponential supermartingale without infinite waiting times. -/
namespace TransportGame.Pool.Crossing
open Finset Real Threshold
open scoped Classical
noncomputable section
variable {n k : ℕ} {p t : ℝ}

def finish (p : ℝ) : {n : ℕ} → Word n → ℕ → ℝ
  | 0, _, b => b
  | _+1, _, 0 => 0
  | _+1, u, b+1 => p + finish p (Fin.tail u) (if u 0 then b else b+1)

@[simp] theorem finish_zero (u : Word n) : finish p u 0 = 0 := by cases n <;> simp [finish]

theorem finish_pos (hp : 0 ≤ p) (u : Word n) (b : ℕ) : 0 ≤ finish p u b := by
  induction n generalizing b with
  | zero => simp [finish]
  | succ n ih => cases b with
    | zero => simp
    | succ b => rw [finish]; exact add_nonneg hp (ih _ _)

def boost (t : ℝ) := t+2*t^2

theorem boost_bound (ht : |t| ≤ 1/8) : exp (-boost t)-1 ≤ -t ∧ exp (boost t)-1 ≤ t+4*t^2 := by
  have a := abs_le.mp ht
  have h : (boost t)^2 ≤ 2*t^2 := by
    unfold boost; rw [show (t+2*t^2)^2 = t^2*(1+2*t)^2 by ring]
    nlinarith only [mul_le_mul_of_nonneg_left (show (1+2*t)^2 ≤ 2 by nlinarith [a.1,a.2]) (sq_nonneg t)]
  have b : |boost t| ≤ 1 := by rw [abs_le]; unfold boost; constructor <;> nlinarith [a.1,a.2]
  have e := (abs_le.mp (abs_exp_sub_one_sub_id_le b)).2
  have d := (abs_le.mp (abs_exp_sub_one_sub_id_le (show |-boost t| ≤ 1 by rwa [abs_neg]))).2
  unfold boost at *; constructor <;> linarith only [e,d,h]

theorem stop_mgf (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 1/8) (n b : ℕ) :
    avg (iid (bit p) n) (fun u => exp (t*finish p u b)) ≤ exp (boost t*b) := by
  have hv (n : ℕ) : iid (bit p) n ∈ stdSimplex ℝ _ := joint_mem fun _ => valid hp
  induction n generalizing b with
  | zero =>
    simp only [finish,avg_const (hv 0),exp_le_exp]; exact mul_le_mul_of_nonneg_right (by unfold boost; nlinarith) (by positivity)
  | succ n ih => cases b with
    | zero => simp [avg_const (hv (n+1))]
    | succ b =>
      rw [iid_cons]; simp only [finish,Fin.tail_cons,Fin.cons_zero,mul_add,exp_add,avg_scale]
      have step : avg (bit p) (fun d => exp (boost t * ↑(if d then b else b+1))) ≤
          exp (boost t * ↑(b+1)) * exp (-(t*p)) := by
        have a : (1-p)+p*exp (-boost t) ≤ exp (-(t*p)) := by
          refine le_trans ?_ (add_one_le_exp _); linarith only [mul_le_mul_of_nonneg_left (boost_bound ht).1 hp.1]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left a (exp_pos _).le)
        rw [avg,Fintype.sum_bool]; simp only [bit,if_true,Bool.false_eq_true,if_false]
        rw [mul_add,← mul_assoc _ p,mul_right_comm _ p,← exp_add,Nat.cast_succ,show boost t*(b+1)+ -boost t = boost t*b by ring]; exact le_of_eq (by ring)
      refine (mul_le_mul_of_nonneg_left (avg_le (valid hp) (fun d => ih (if d then b else b+1))) (exp_pos _).le).trans ?_
      refine (mul_le_mul_of_nonneg_left step (exp_pos _).le).trans_eq ?_
      rw [← exp_add,← exp_add]; congr 1; ring

theorem count_nat (x : Word k) : (cnt x : ℝ) = count x := by
  unfold cnt count hits; refine Eq.trans (b:=∑ i ∈ (univ.filter fun i => x i = true), (1:ℝ)) (by simp) ?_
  rw [sum_filter]; exact sum_congr rfl fun i _ => by cases x i <;> simp [hit]

abbrev Sample (n k : ℕ) := Word k × Word n

def law (p : ℝ) (q : Fin k → ℝ) (n : ℕ) := pair (Slots.mass q) (iid (bit p) n)

def completed (p : ℝ) (x : Sample n k) := finish p x.2 (cnt x.1)

variable {q : Fin k → ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hv : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
include hp hv

theorem law_mem : law p q n ∈ stdSimplex ℝ _ := pair_mem (Slots.valid_mass hv) (joint_mem fun _ => valid hp)

theorem completed_mgf (ht : |t| ≤ 1/8) :
    avg (law p q n) (fun x => exp (t*completed p x)) ≤ exp (Slots.rate q * (t+4*t^2)) := by
  rw [law,pair_avg]; refine (avg_le (Slots.valid_mass hv) fun x => stop_mgf hp ht n (cnt x)).trans ?_
  simp_rw [count_nat]; refine (Slots.mgf hv (boost t)).trans ?_
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (boost_bound ht).2 (sum_nonneg fun i _ => (hv i).1))

#print axioms completed_mgf
end
end TransportGame.Pool.Crossing
