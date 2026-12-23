import Pure.TransportHingeMean
import Pure.TransportReserve

/-! Independent fair thinning, for both the supplier's prefixes and the
reserve. The threshold includes the actual sampled tie bit. -/
namespace TransportGame.Pool.Crossing
open Finset Real Reserve
open scoped Classical
noncomputable section
variable {n : ℕ}

def thinAvg (k : ℕ) (f : ℕ → ℝ) := avg (iid (bit (1/2)) k) (fun c => f (cnt c))

def grad (b k : ℕ) := avg (iid (bit (1/2)) k) (fun c => if b ≤ cnt c then (1:ℝ) else -1)

def response (b k : ℕ) (h : ℝ) := avg (iid (bit (1/2)) k) (fun c => if (b:ℝ) ≤ cnt c+h then (1:ℝ) else -1)

theorem fair_mem (n : ℕ) : iid (bit (1/2)) n ∈ stdSimplex ℝ _ := Reserve.fair_mem

theorem thin_zero (f : ℕ → ℝ) : thinAvg 0 f = f 0 := by
  have h (x : Word 0) : cnt x = 0 := by simp [cnt]
  simp only [thinAvg,h,avg_const (fair_mem 0)]

theorem thin_succ (k : ℕ) (f : ℕ → ℝ) :
    thinAvg (k+1) f = avg (bit (1/2)) (fun b => thinAvg k (fun j => f ((if b then 1 else 0) + j))) := by
  unfold thinAvg; rw [iid_cons]; simp only [count_cons]

theorem thin_plus (k m : ℕ) (f : ℕ → ℝ) :
    thinAvg (k+m) f = thinAvg m (fun i => thinAvg k (fun j => f (j+i))) := by
  induction m generalizing f with
  | zero => simp [thin_zero]
  | succ m ih =>
    rw [← Nat.add_assoc,thin_succ,thin_succ]; apply congrArg (avg _); funext b
    rw [ih]; simp only [Nat.add_left_comm (if b then 1 else 0)]

theorem resp_mono (b : ℕ) (h : ℝ) : Monotone (fun k => response b k h) := by
  apply monotone_nat_of_le_succ; intro k
  unfold response; rw [iid_cons,← avg_const (valid (show (1:ℝ)/2 ∈ Set.Icc 0 1 by constructor <;> norm_num)) (avg _ _)]
  apply avg_le (valid (by constructor <;> norm_num)); intro a; apply avg_le (fair_mem k); intro c
  rw [count_cons,Nat.cast_add]; split_ifs <;> first | norm_num1; done | linarith [Nat.cast_nonneg (α:=ℝ) (if a then 1 else 0)]

theorem resp_abs (b k : ℕ) (h : ℝ) : |response b k h| ≤ 1 := by
  unfold response; rw [abs_le]; constructor
  · conv_lhs => rw [← avg_const (fair_mem k) (-1)]
    exact avg_le (fair_mem k) (fun _ => by split <;> norm_num)
  · conv_rhs => rw [← avg_const (fair_mem k) 1]
    exact avg_le (fair_mem k) (fun _ => by split <;> norm_num)

theorem grad_abs (b k : ℕ) : |grad b k| ≤ 1 := by simpa [grad,response] using resp_abs b k 0

theorem prior_all (x : Word n) : prior x n = cnt x := by
  induction n with
  | zero => simp [prior,cnt]
  | succ n ih =>
    rw [prior,ih]; conv_rhs => rw [← Fin.cons_self_tail x,count_cons]

theorem thin_prior (x : Word n) (j : ℕ) (f : ℕ → ℝ) :
    avg (fair n) (fun c => f (prior (mask x c) j)) = thinAvg (prior x j) f := by
  change avg (iid (bit (1/2)) n) _ = _
  induction n generalizing j f with
  | zero => simp only [prior,thin_zero,avg_const (fair_mem 0)]
  | succ n ih => cases j with
    | zero => simp only [prior,thin_zero,avg_const (fair_mem _)]
    | succ j =>
      rw [iid_cons]; have eq (b : Bool) (c : Word n) : Fin.tail (mask x (Fin.cons b c)) = mask (Fin.tail x) c := by
        funext i; simp [mask,Fin.tail]
      simp only [prior,eq,show ∀ b (c : Word n), mask x (Fin.cons b c) 0 = (x 0 && b) from fun b c => by simp [mask]]
      cases a : x 0
      · simp only [Bool.false_and,Bool.false_eq_true,if_false,zero_add,avg_const (valid (show (1:ℝ)/2 ∈ Set.Icc 0 1 by constructor <;> norm_num))]; exact ih _ _ _
      · simp only [Bool.true_and,if_true,Nat.one_add]; rw [thin_succ]; exact congrArg (avg _) (funext fun b => ih _ j (fun k => f ((if b then 1 else 0)+k)))

theorem thin_resp (b k : ℕ) (x : Word n) : Reserve.thin x (response b k) = grad b (k+cnt x) := by
  have e := thin_prior x n (fun i => response b k i)
  simp only [prior_all,count_nat] at e
  change thin x (response b k) = thinAvg (k+cnt x) (fun i => if b ≤ i then 1 else -1)
  rw [thin_plus]; unfold thin; change avg _ (fun c => response b k (count (mask x c))) = _
  rw [e]; simp [thinAvg,response,← Nat.cast_add]

#print axioms thin_resp
#print axioms resp_mono
end
end TransportGame.Pool.Crossing
