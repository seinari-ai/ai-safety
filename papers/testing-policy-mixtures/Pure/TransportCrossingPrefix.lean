import Pure.TransportHinge

/-! Prefix laws and pathwise identities for the completed threshold.
The discrete derivative is a signed threshold even at the last tick. -/
namespace TransportGame.Pool.Crossing
open Finset Real Threshold
open scoped Classical
noncomputable section
variable {n j : ℕ} {p : ℝ}

def prior : {n : ℕ} → Word n → ℕ → ℕ
  | 0, _, _ => 0
  | _+1, _, 0 => 0
  | _+1, x, j+1 => (if x 0 then 1 else 0) + prior (Fin.tail x) j

theorem count_cons (b : Bool) (x : Word n) : cnt (Fin.cons b x : Word (n+1)) = (if b then 1 else 0) + cnt x := by
  apply Nat.cast_injective (R:=ℝ); rw [count_nat,Nat.cast_add,count_nat]; unfold count hits
  rw [Fin.sum_univ_succ]; simp only [Fin.cons_succ,Fin.cons_zero]; cases b <;> simp [hit]

theorem prior_law (hp : p ∈ Set.Icc (0:ℝ) 1) (h : j ≤ n) (f : ℕ → ℝ) :
    avg (iid (bit p) n) (fun x => f (prior x j)) = avg (iid (bit p) j) (fun y => f (cnt y)) := by
  have z (x : Word 0) : cnt x = 0 := by simp [cnt]
  have l (x : Word n) : prior x 0 = 0 := by cases n <;> simp [prior]
  have v (n : ℕ) : iid (bit p) n ∈ stdSimplex ℝ _ := joint_mem fun _ => valid hp
  induction j generalizing n f with
  | zero => simp only [l,z,avg_const (v _)]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iid_cons,iid_cons (h:=j)]; simp only [prior,Fin.cons_zero,Fin.tail_cons,count_cons]
      exact congrArg (avg (bit p)) (funext fun b => ih (Nat.le_of_succ_le_succ h) (fun r => f ((if b then 1 else 0)+r)) (by intro x; cases n <;> simp [prior]))

theorem crossing_side (hp : 0 ≤ p) (x : Word n) (b : ℕ) (h : j < n) :
    if b ≤ prior x j then finish p x b ≤ p*j else p*(j+1:ℝ) ≤ finish p x b := by
  induction j generalizing n b with
  | zero =>
    cases n with
    | zero => omega
    | succ n => cases b with
      | zero => simp
      | succ b => simp only [prior,finish,Nat.cast_zero,zero_add,mul_one]; exact le_add_of_nonneg_right (finish_pos hp _ _)
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n => cases b with
      | zero => simp; positivity
      | succ b =>
        have a := ih (Fin.tail x) (if x 0 then b else b+1) (Nat.lt_of_succ_lt_succ h)
        rw [prior,finish,Nat.cast_succ]; cases k : x 0 <;> simp only [k,if_true,Bool.false_eq_true,if_false,zero_add] at * <;>
          split at a <;> split <;> first | omega | linarith

def jump (x : Word n) (b j : ℕ) : ℝ := if b ≤ prior x j then 1 else -1

theorem hinge_jump (hp : 0 ≤ p) (x : Word n) (b : ℕ) (h : j < n) :
    hinge (finish p x b) (p*(j+1:ℝ))-hinge (finish p x b) (p*j) = p*jump x b j := by
  have a := crossing_side hp x b h
  have g : p*j ≤ p*(j+1:ℝ) := by linarith
  unfold hinge jump; split at a
  · rw [if_pos (by assumption),min_eq_right (a.trans g),min_eq_right a]; ring
  · rw [if_neg (by assumption),min_eq_left a,min_eq_left (g.trans a)]; ring

theorem realized_sum {k : ℕ} (hp : 0 ≤ p) (x : Sample n k) (V N : ℕ) (hv : V ≤ n) (hn : N ≤ n) :
    realized p V x N = p*((∑ j ∈ range N, jump x.2 (cnt x.1) j)-∑ j ∈ range V, jump x.2 (cnt x.1) j) := by
  have sum (r : ℕ) (hr : r ≤ n) : hinge (completed p x) (p*r) = p*∑ j ∈ range r, jump x.2 (cnt x.1) j := by
    induction r with
    | zero => simp [hinge,completed,min_eq_left (finish_pos hp _ _)]
    | succ r ih =>
      rw [sum_range_succ,mul_add,← ih (by omega),Nat.cast_succ]; unfold completed; linarith only [hinge_jump hp x.2 (cnt x.1) (show r < n by omega)]
  rw [realized,sum V hv,sum N hn,mul_sub]

#print axioms prior_law
#print axioms realized_sum
end
end TransportGame.Pool.Crossing
