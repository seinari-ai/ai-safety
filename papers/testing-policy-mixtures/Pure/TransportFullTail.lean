import Pure.TransportReserveTail

/-! A single bound for the entire marked path, including the last few
reverse ticks and the charge for any aligned double success. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Threshold
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] {M H n : ℕ} {y : D → ℝ}

private theorem thin_unit (x : Word n) (g : ℝ → ℝ) (bound : ∀ h, |g h| ≤ 1) :
    |thin x g| ≤ 1 := by
  rw [abs_le]; exact ⟨(avg_const fair_mem _).symm.le.trans (avg_le fair_mem fun _ => (abs_le.mp (bound _)).1),
    (avg_le fair_mem fun _ => (abs_le.mp (bound _)).2).trans_eq (avg_const fair_mem _)⟩

private theorem cell_bound (x : Word n) (g : ℝ → ℝ) (bound : ∀ h, |g h| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    t*thin x g - deletion x g ≤ t + Slots.count x := by
  rw [sub_eq_add_neg]; apply add_le_add (mul_le_of_le_one_right ht (abs_le.mp (thin_unit x g bound)).2)
  unfold deletion Slots.count hits; rw [← sum_neg_distrib]
  apply sum_le_sum; intro i _; by_cases h : x i = true
  · simp only [if_pos h,hit]; linarith only [(abs_le.mp (thin_unit (Function.update x i false) g bound)).1]
  · simp [h,hit]

def liveCount (u : Full D M H) (r : ℕ) := ∑ i, hit true (alive (u i) r)

omit [DecidableEq D] in
private theorem stock_le (u : Full D M H) (r : ℕ) :
    ∑ a, Slots.count (stock u r a) ≤ liveCount u r := by
  simp only [liveCount,Fintype.sum_prod_type,Fintype.sum_bool,Slots.count,hits,← sum_add_distrib]
  apply sum_le_sum; intro a _; apply sum_le_sum; intro i _
  simp only [stock,join,current]; cases alive (u (true,a,i)) r <;> cases alive (u (false,a,i)) r <;> norm_num [hit]

omit [DecidableEq D] in
theorem small_score (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) (hy : y ∈ stdSimplex ℝ D)
    (V : D → G → ℝ) (F : D → ℝ → ℝ → ℝ) (m : ℕ → Full D M H → G → ℝ)
    (unit : ∀ i z h, |F i z h| ≤ 1) (u : Full D M H) (j : ℕ) (hj : j < H) :
    pathScore y V F m j u / ((j:ℝ)+1) ≤ 1/(M:ℝ) + liveCount u (j+1)/((j:ℝ)+1) := by
  have mp := zero_lt_one.trans_le hm
  let g := fun a => F a (atTime V (m j u) a)
  have e := sum_le_sum (s:=univ) (fun a _ => cell_bound (stock u (j+1) a) (g a) (unit a _)
    (mul_nonneg (div_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) mp.le) (hy.1 a)))
  rw [sum_add_distrib,← mul_sum,hy.2,mul_one] at e
  unfold pathScore numerator; simp only [thin_rate hm hh y (show j+1 ≤ H by omega),Nat.cast_succ]
  refine (div_le_div_of_nonneg_right (e.trans (add_le_add le_rfl (stock_le u (j+1)))) (by positivity : 0 ≤ (j:ℝ)+1)).trans_eq ?_
  field_simp

def sumScore (f : ℕ → Full D M H → ℝ) (u : Full D M H) :=
  ∑ j ∈ range H, f j u / ((j:ℝ)+1)

omit [DecidableEq D] in
theorem split_score (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) (hy : y ∈ stdSimplex ℝ D)
    (V : D → G → ℝ) (F : D → ℝ → ℝ → ℝ) (m : ℕ → Full D M H → G → ℝ)
    (unit : ∀ i z h, |F i z h| ≤ 1) (u : Full D M H) {z : ℝ} (hz : 1 ≤ z) :
    let f := pathScore y V F m
    sumScore f u ≤ Slots.early M z f H u + (2*z + hazard (fun _ => alive) ⌈z*M⌉₊ u) := by
  let f := pathScore y V F m
  let k := ⌈z*M⌉₊
  let b := fun j : ℕ => 1/(M:ℝ) + liveCount u (j+1) / ((j:ℝ)+1)
  have mp := zero_lt_one.trans_le hm
  have bp (j : ℕ) : 0 ≤ b j := by
    have p : 0 ≤ liveCount u (j+1) := sum_nonneg fun _ _ => by unfold hit; split <;> norm_num
    unfold b; positivity
  have e (j : ℕ) (hj : j ∈ range H) : f j u/((j:ℝ)+1) ≤
      (if z ≤ ((j:ℝ)+1)/M then f j u/((j:ℝ)+1) else 0) + if j ∈ range k then b j else 0 := by
    by_cases h : z ≤ ((j:ℝ)+1)/M
    · rw [if_pos h]; exact le_add_of_nonneg_right (by split; exact bp j; exact le_rfl)
    · have jl : (j:ℝ) < k := lt_of_lt_of_le (by linarith [(div_lt_iff₀ mp).mp (lt_of_not_ge h)]) (Nat.le_ceil (z*M))
      rw [if_neg h,zero_add,if_pos (mem_range.mpr (by exact_mod_cast jl))]
      exact small_score hm hh hy V F m unit u j (mem_range.mp hj)
  have q := sum_le_sum e
  rw [sum_add_distrib] at q
  conv_rhs at q => rhs; rw [← sum_filter]
  refine q.trans (add_le_add le_rfl ?_)
  refine (sum_le_sum_of_subset_of_nonneg (show (range H).filter (· ∈ range k) ⊆ range k from fun i hi => (mem_filter.mp hi).2) (fun i _ _ => bp i)).trans ?_
  simp only [b,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  apply add_le_add _ le_rfl
  rw [← mul_div_assoc,mul_one,div_le_iff₀ mp]; unfold k
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ z*M by positivity),one_le_mul_of_one_le_of_one_le hz hm]

def budget (G : Type) [Fintype G] (M H : ℕ) (z : ℝ) :=
  2*√((H:ℝ)/M)*(center G+6*√z+2)+14*z

theorem full_tail (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) (hy : y ∈ stdSimplex ℝ D)
    (V : D → G → ℝ) (F : D → ℝ → ℝ → ℝ) (m : ℕ → Full D M H → G → ℝ)
    (inc : ∀ i h, Monotone (fun z => F i z h)) (unit : ∀ i z h, |F i z h| ≤ 1)
    {z : ℝ} (hz : 1 ≤ z) :
    avg (joint (markedLaw M H y)) (Slots.mark (fun u => ¬admissible u ∨
      budget G M H z ≤ sumScore (pathScore y V F m) u)) ≤ (H:ℝ)/(4*(M:ℝ)^3)+2*exp (-z) := by
  let P := joint (markedLaw M H y)
  have l := joint_mem (marked_mem hm hh hy)
  let f := pathScore y V F m
  let A := 2*√((H:ℝ)/M)*(center G+6*√z+2)
  let a := fun u => admissible u ∧ A ≤ Slots.early M z f H u
  let b := fun u : Full D M H => hazard (fun _ => alive) ⌈z*M⌉₊ u
  let d := fun u : Full D M H => if admissible u then (0:ℝ) else 1
  have point (u : Full D M H) : Slots.mark (fun x => ¬admissible x ∨ budget G M H z ≤ sumScore f x) u ≤
      d u + Slots.mark a u + exp (-(3*z))*exp (b u/4) := by
    have p : 0 ≤ exp (-(3*z))*exp (b u/4) := by positivity
    by_cases ok : admissible u
    · simp only [Slots.mark,d,if_pos ok,zero_add]
      by_cases h : a u
      · rw [if_pos h]; split <;> linarith
      rw [if_neg h,zero_add]; split
      · rename_i bad
        have low : Slots.early M z f H u < A := lt_of_not_ge fun x => h ⟨ok,x⟩
        have s : sumScore f u ≤ Slots.early M z f H u + (2*z+b u) := split_score hm hh hy V F m unit u hz
        have big : A+14*z ≤ sumScore f u := bad.resolve_left (not_not.mpr ok); rw [← exp_add,one_le_exp_iff]; linarith
      · exact p
    · simp only [Slots.mark,d,if_neg ok]; split_ifs <;> linarith
  have a1 : avg P d ≤ (H:ℝ)/(4*(M:ℝ)^3) := marked_doubles hm hh hy
  have a2 : avg P (Slots.mark a) ≤ exp (-z) := path_tail hm hh hy V F m inc unit hz
  have a3 : avg P (fun u => exp (-(3*z))*exp (b u/4)) ≤ exp (-z) := by
    rw [avg_scale]; refine (mul_le_mul_of_nonneg_left (small_ticks hm hh hy hz) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]; congr 1; ring
  have h := avg_le l point
  simp only [avg,mul_add,sum_add_distrib] at h a1 a2 a3 ⊢
  exact h.trans ((add_le_add (add_le_add a1 a2) a3).trans_eq (by ring))

#print axioms full_tail
end
end TransportGame.Pool.Reserve
