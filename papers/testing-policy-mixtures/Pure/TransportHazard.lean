import Pure.TransportReserve

/-! A reserve slot may persist across many ticks. Exponentiate its entire
history before taking the product across independent slots. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Threshold
open scoped Classical
noncomputable section
variable {I Ω : Type} [Fintype I] [Fintype Ω] {M H : ℕ}

def price (x : ℕ → Bool) (k : ℕ) :=
  exp ((∑ j ∈ range k, hit true (x (j+1)) / ((j:ℝ)+1))/4) - 1

private theorem price_step (x : ℕ → Bool) (k : ℕ) :
    price x (k+1) ≤ (1+1/(2*((k:ℝ)+1))) * price x k + hit true (x (k+1)) / (2*((k:ℝ)+1)) := by
  let r := (k:ℝ)+1
  have hr : 1 ≤ r := by unfold r; simp
  have rp : 0 < r := by linarith
  have e : exp (1/r/4) ≤ 1+1/(2*r) := by
    have a : 1/r/4 ≤ 1/4 := by gcongr; exact one_div_le_one_div_of_le zero_lt_one hr |>.trans_eq (by norm_num)
    have z : 0 ≤ 1/r/4 := by positivity
    have l := (abs_le.mp (abs_exp_sub_one_sub_id_le (show |1/r/4| ≤ 1 by rw [abs_of_nonneg z]; linarith))).2
    rw [show 1/(2*r) = 2*(1/r/4) by field_simp; ring]; nlinarith
  let t := (∑ j ∈ range k, hit true (x (j+1)) / ((j:ℝ)+1))/4
  have tp : 1 ≤ exp t := one_le_exp_iff.mpr (div_nonneg (sum_nonneg fun j _ =>
    div_nonneg (by unfold hit; split <;> norm_num) (by positivity)) (by norm_num))
  unfold price; rw [sum_range_succ,add_div,exp_add]
  change exp t * exp (hit true (x (k+1))/r/4) - 1 ≤ (1+1/(2*r)) * (exp t-1) + hit true (x (k+1))/(2*r)
  cases x (k+1) <;> simp [hit]
  · nlinarith only [mul_nonneg (show 0 ≤ r⁻¹ * (2:ℝ)⁻¹ by positivity) (sub_nonneg.mpr tp)]
  · simp at e; nlinarith only [mul_le_mul_of_nonneg_left e (exp_pos t).le]

def hazard (alive : I → Ω → ℕ → Bool) (k : ℕ) (u : I → Ω) :=
  ∑ j ∈ range k, (∑ i, hit true (alive i (u i) (j+1))) / ((j:ℝ)+1)

theorem hazard_mgf [DecidableEq I] (P : I → Ω → ℝ) (v : ∀ i, P i ∈ stdSimplex ℝ Ω)
    (alive : I → Ω → ℕ → Bool) (k : ℕ) (hM : 0 < (M:ℝ))
    (cap : ∀ j < k, (∑ i, avg (P i) (fun x => hit true (alive i x (j+1)))) ≤ ((j:ℝ)+1)/M) :
    avg (joint P) (fun u => exp (hazard alive k u / 4)) ≤ exp ((k:ℝ)/M) := by
  have total : (∑ i, avg (P i) (fun x => price (alive i x) k)) ≤ (k:ℝ)/M := by
    induction k with
    | zero => simp [avg,price]
    | succ j ih =>
      have prev := ih fun a h => cap a (by omega)
      have step := cap j (by omega)
      refine (sum_le_sum (s:=univ) fun i _ => avg_le (v i) fun x => price_step (alive i x) j).trans ?_
      have a (i : I) : avg (P i) (fun x => (1+1/(2*((j:ℝ)+1))) * price (alive i x) j + hit true (alive i x (j+1)) / (2*((j:ℝ)+1))) =
          (1+1/(2*((j:ℝ)+1))) * avg (P i) (fun x => price (alive i x) j) + avg (P i) (fun x => hit true (alive i x (j+1))) / (2*((j:ℝ)+1)) := by
        simp only [avg,mul_add,sum_add_distrib,← mul_div_assoc,← sum_div,mul_sum]
        congr 1; exact sum_congr rfl fun _ _ => mul_left_comm ..
      simp only [a,sum_add_distrib,← mul_sum,← sum_div,Nat.cast_succ]
      apply (add_le_add (mul_le_mul_of_nonneg_left prev (by positivity)) (div_le_div_of_nonneg_right step (by positivity))).trans
      field_simp; linarith
  have eq (u : I → Ω) : exp (hazard alive k u / 4) = ∏ i, (price (alive i (u i)) k+1) := by
    unfold hazard price; simp only [sub_add_cancel,Finset.sum_div]; rw [sum_comm,exp_sum]
  simp_rw [eq]; rw [independent P (fun i x => price (alive i x) k+1)]
  refine le_trans ?_ (exp_le_exp.mpr total)
  rw [exp_sum]
  refine prod_le_prod (fun i _ => sum_nonneg fun x _ => mul_nonneg ((v i).1 _) (by simp [price]; positivity)) fun i _ => ?_
  have e := add_one_le_exp (avg (P i) (fun x => price (alive i x) k))
  simpa only [avg,mul_add,mul_one,sum_add_distrib,(v i).2] using e

def uniform (H : ℕ) (_ : Fin H) := 1/(H:ℝ)

theorem uniform_mem (hH : 0 < H) : uniform H ∈ stdSimplex ℝ _ := by
  refine ⟨fun _ => by unfold uniform; positivity,?_⟩
  simp [uniform,show (H:ℝ) ≠ 0 by positivity]

def marked (H : ℕ) (q : ℝ) := pair (bit q) (uniform H)

def alive (x : Bool × Fin H) (r : ℕ) := x.1 && decide (x.2.val < r)

def expires (x : Bool × Fin H) (r : ℕ) := x.1 && decide (x.2.val + 1 = r)

private theorem below (H r : ℕ) : #{i : Fin H | i.val < r} = min H r := by
  by_cases h : r < H
  · rw [min_eq_right h.le,show ({i : Fin H | i.val < r} : Finset _) = Iio (⟨r,h⟩ : Fin H) by ext; simp [Fin.lt_def],Fin.card_Iio]
  · rw [min_eq_left (by omega),filter_true_of_mem (fun i _ => by omega),card_fin]

theorem alive_mean (q : ℝ) (H r : ℕ) :
    avg (marked H q) (fun x => hit true (alive x r)) = q*((min H r:ℕ):ℝ)/H := by
  rw [marked,pair_avg,avg,Fintype.sum_bool]
  simp only [avg,hit,alive,bit,uniform,Bool.true_and,decide_eq_true_eq,Bool.false_and,
    Bool.false_eq_true,if_false,if_true,mul_zero,sum_const_zero,add_zero,← mul_sum,sum_boole,below]
  ring

/-- The payoff may know every earlier removal tick and the occupancy bit.
It must take one value on the surviving marks of this occupied slot. -/
theorem conditional_tick (q : ℝ) {r : ℕ} (hr : 0 < r) (le : r ≤ H)
    (f : Bool × Fin H → ℝ)
    (blind : ∀ i j : Fin H, i.val < r → j.val < r → f (true,i) = f (true,j)) :
    avg (marked H q) (fun x => f x * hit true (expires x r)) =
      avg (marked H q) (fun x => f x * hit true (alive x r)) / r := by
  let t : Fin H := ⟨r-1,by omega⟩
  have a (i : Fin H) : (i.val+1 = r) ↔ i = t := by rw [Fin.ext_iff]; unfold t; simp; omega
  have b (i : Fin H) : f (true,i) * (if i.val < r then 1 else 0) =
      f (true,t) * (if i.val < r then 1 else 0) := by
    split
    · rw [blind i t (by assumption) (by simp [t]; omega)]
    · simp
  rw [marked,pair_avg,pair_avg]; simp only [avg,Fintype.sum_bool,hit,expires,alive,bit,uniform,Bool.true_and,
    decide_eq_true_eq,Bool.false_and,Bool.false_eq_true,if_false,if_true,mul_zero,sum_const_zero,
    add_zero,a,b,← mul_sum,sum_boole,below,min_eq_right le]
  simp; field_simp

variable {D : Type} [Fintype D]

abbrev Address (D : Type) (M H : ℕ) := Bool × D × Fin (M*H)

def markedLaw (M H : ℕ) (y : D → ℝ) (i : Address D M H) := marked H (rates M H y i.2.1 i.2.2)

theorem marked_mem (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) {y : D → ℝ} (hy : y ∈ stdSimplex ℝ D)
    (i : Address D M H) : markedLaw M H y i ∈ stdSimplex ℝ _ :=
  pair_mem (valid (valid_rates hm hy H _ _)) (uniform_mem hh)

theorem stock_mean (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) {y : D → ℝ} (hy : y ∈ stdSimplex ℝ D) (r : ℕ) :
    (∑ i, avg (markedLaw M H y i) (fun x => hit true (alive x r))) = ((min H r:ℕ):ℝ)/M := by
  simp only [markedLaw,alive_mean,rates,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,Fintype.card_bool,Nat.cast_ofNat,nsmul_eq_mul,
    ← mul_sum,← sum_div,← sum_mul,hy.2,Nat.cast_mul]
  field_simp

/-- The sum of uncolored occupancy hazards in the last ceil(zM) ticks.
A double contributes twice, so the same bound applies to OR occupancy. -/
theorem small_ticks [DecidableEq D] (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) {y : D → ℝ}
    (hy : y ∈ stdSimplex ℝ D) {z : ℝ} (hz : 1 ≤ z) :
    avg (joint (markedLaw M H y)) (fun u => exp (hazard (fun _ => alive) ⌈z*M⌉₊ u / 4)) ≤ exp (2*z) := by
  have mp := zero_lt_one.trans_le hm
  refine (hazard_mgf _ (marked_mem hm hh hy) (fun _ => alive) _ mp (fun j _ => ?_)).trans ?_
  · rw [stock_mean hm hh hy]; gcongr; exact_mod_cast min_le_right H (j+1)
  · rw [exp_le_exp,div_le_iff₀ mp]; linarith [Nat.ceil_lt_add_one (show 0 ≤ z*M by positivity),one_le_mul_of_one_le_of_one_le hz hm]

/-- Other slots may be revealed in full. For the tested slot the
payoff sees every removal strictly before this tick in descending order. -/
theorem pay_tick [DecidableEq I] (q : I → ℝ) (i : I) {r : ℕ} (hr : 0 < r) (le : r ≤ H)
    (f : Bool × Fin H → ({j // j ≠ i} → Bool × Fin H) → ℝ)
    (blind : ∀ u (s t : Fin H), s.val < r → t.val < r → f (true,s) u = f (true,t) u) :
    let P := joint (fun j => marked H (q j))
    avg P (fun u => f (u i) (fun j => u j) * hit true (expires (u i) r)) =
      avg P (fun u => f (u i) (fun j => u j) * hit true (alive (u i) r)) / r := by
  let p := fun j => marked H (q j)
  let v := joint (fun j : {j // j ≠ i} => p j)
  let g := fun x => avg v (f x)
  have h (a : Bool × Fin H → ℝ) : avg (joint p) (fun u => f (u i) (fun j => u j) * a (u i)) =
      avg (p i) (fun x => g x * a x) := by
    rw [remove p i (fun x u => f x u * a x)]
    simp only [avg,g,v,← mul_assoc,← sum_mul]
  dsimp only; rw [h (fun x => hit true (expires x r)),h (fun x => hit true (alive x r))]
  apply conditional_tick _ hr le g
  intro s t hs ht; unfold g; rw [show f (true,s) = f (true,t) from funext fun u => blind u _ _ hs ht]

#print axioms conditional_tick
#print axioms pay_tick
#print axioms small_ticks
end
end TransportGame.Pool.Reserve
