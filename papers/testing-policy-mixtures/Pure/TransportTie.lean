import Pure.TransportCrossingPrefix

/-! A fair tie coin followed by V reference slots and a zero suffix realizes
exactly the integer reference threshold plus an independent fair bit. -/
namespace TransportGame.Pool.Slots
open Finset Crossing
open scoped Classical
noncomputable section
variable {n V : ℕ} {p : ℝ}

def pad (n V : ℕ) (p : ℝ) (j : Fin n) : ℝ := if j.val < V then p else 0

def tie (n V : ℕ) (p : ℝ) (j : Fin (n+1)) : ℝ :=
  if j.val = 0 then 1/2 else if j.val ≤ V then p else 0

theorem tie_valid (hp : p ∈ Set.Icc (0:ℝ) 1) (n V : ℕ) (j : Fin (n+1)) :
    tie n V p j ∈ Set.Icc (0:ℝ) 1 := by unfold tie; split_ifs <;> first | assumption | norm_num

private theorem cons_avg (q : Fin (n+1) → ℝ) (f : ℕ → ℝ) :
    avg (mass q) (fun x => f (cnt x)) = avg (bit (q 0)) (fun b =>
      avg (mass (fun i : Fin n => q i.succ)) (fun x => f ((if b then 1 else 0)+cnt x))) := by
  unfold avg; rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,Fintype.sum_prod_type]
  simp only [mul_sum]; refine sum_congr rfl fun b _ => sum_congr rfl fun x _ => ?_
  unfold mass joint; rw [Fin.prod_univ_succ]; simp [Fin.consEquiv_apply,mul_assoc]
  exact Or.inl (Or.inl (congrArg f (count_cons b x)))

theorem padded_count (p : ℝ) (h : V ≤ n) (f : ℕ → ℝ) :
    avg (mass (pad n V p)) (fun x => f (cnt x)) = avg (iid (bit p) V) (fun x => f (cnt x)) := by
  induction n generalizing V f with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; simp [mass,iid,joint,avg]
  | succ n ih =>
    rw [cons_avg]; cases V with
    | zero =>
      have e : (fun i : Fin n => pad (n+1) 0 p i.succ) = pad n 0 p := by ext; simp [pad]
      rw [e,avg,Fintype.sum_bool]; simp [pad,bit]
      exact ih (Nat.zero_le _) f
    | succ V =>
      have e : (fun i : Fin n => pad (n+1) (V+1) p i.succ) = pad n V p := by ext; simp [pad]
      rw [e,iid_cons,show pad (n+1) (V+1) p 0 = p by simp [pad]]
      simp only [count_cons]; exact congrArg (avg (bit p)) (funext fun b =>
        ih (Nat.le_of_succ_le_succ h) (fun k => f ((if b then 1 else 0)+k)))

private theorem tail_eq (n V : ℕ) (p : ℝ) : (fun i : Fin n => tie n V p i.succ) = pad n V p := by
  ext i; simp [tie,pad]

theorem tie_count (p : ℝ) (h : V ≤ n) (f : ℕ → ℝ) :
    avg (mass (tie n V p)) (fun x => f (cnt x)) =
      avg (iid (bit p) V) (fun x => (f (cnt x)+f (cnt x+1))/2) := by
  rw [cons_avg,tail_eq,show tie n V p 0 = 1/2 by simp [tie],avg,Fintype.sum_bool]
  simp only [bit,if_true,Bool.false_eq_true,if_false,zero_add,add_comm 1]
  rw [padded_count p h (fun k => f (k+1)),padded_count p h f]
  unfold avg; simp only [mul_sum,← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

theorem tie_rate (p : ℝ) (h : V ≤ n) : rate (tie n V p) = p*V+1/2 := by
  unfold rate; rw [Fin.sum_univ_succ,tail_eq,show tie n V p 0 = 1/2 by simp [tie],add_comm]
  suffices z : ∑ i : Fin n, pad n V p i = p*V by rw [z]
  rw [show (∑ i : Fin n, pad n V p i) = ∑ i ∈ range n, if i < V then p else 0 from
    Fin.sum_univ_eq_sum_range (fun i => if i < V then p else 0) n,← sum_filter]
  have e : (range n).filter (fun i => i < V) = range V := by ext i; simp; omega
  rw [e,sum_const,card_range,nsmul_eq_mul,mul_comm]

#print axioms tie_valid
#print axioms tie_rate
#print axioms tie_count
end
end TransportGame.Pool.Slots
