import Pure.TransportCouple
import Pure.TransportDisclose

/-! Three sparse tapes. Each active column spends one pooled categorical
sample. Reserve columns are given independent removal schedules; reference
columns are counted with a fair tie. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Threshold
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D] {M H n : ℕ} {y : D → ℝ}

abbrev Draw (n : ℕ) := Fin 3 × Fin n

def intensity (M : ℕ) := 1/(2*(M:ℝ)^2)

def coins (M n : ℕ) := joint (fun _ : Draw n => bit (intensity M))

def uses (c : Draw n → Bool) := #{i | c i = true}

theorem intensity_mem (hm : 1 ≤ (M:ℝ)) : intensity M ∈ Set.Icc (0:ℝ) 1 := by
  unfold intensity; exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

theorem coins_mem (hm : 1 ≤ (M:ℝ)) (n : ℕ) : coins M n ∈ stdSimplex ℝ _ :=
  joint_mem fun _ => valid (intensity_mem hm)

theorem cap (hm : 1 ≤ (M:ℝ)) (H : ℕ) (z : ℝ) :
    avg (coins M (M*H)) (Slots.mark (fun c => 3*(H:ℝ)/M+z ≤ uses c)) ≤ exp (-z) := by
  let b := 3*(H:ℝ)/M
  have point (c : Draw (M*H) → Bool) : Slots.mark (fun x => b+z ≤ uses x) c ≤ exp (-(b+z))*exp (uses c) := by
    unfold Slots.mark; split
    · rw [← exp_add,one_le_exp_iff]; linarith
    · positivity
  have e (c : Draw (M*H) → Bool) : exp (uses c) = ∏ i, exp (hit true (c i)) := by
    rw [← exp_sum]; congr 1; unfold uses; rw [← mul_one ((#{i | c i = true}):ℝ),← nsmul_eq_mul,← sum_const,sum_filter]
    apply sum_congr rfl; intro i _; cases c i <;> simp [hit]
  have one : avg (bit (intensity M)) (fun a => exp (hit true a)) ≤ exp (2*intensity M) := by
    refine le_trans ?_ (add_one_le_exp _); simp [avg,bit,hit]; nlinarith only [mul_le_mul_of_nonneg_right exp_one_lt_three.le (intensity_mem hm).1]
  refine (avg_le (coins_mem hm _) point).trans ?_
  rw [avg_scale]; simp_rw [e]; unfold coins; rw [independent _ (fun _ a => exp (hit true a))]
  refine (mul_le_mul_of_nonneg_left (prod_le_prod (fun i _ => sum_nonneg fun a _ => mul_nonneg ((valid (intensity_mem hm)).1 a) (exp_pos _).le) (fun i _ => one)) (exp_pos _).le).trans_eq ?_
  rw [← exp_sum,← exp_add]; congr 1
  simp [b,intensity]; field_simp; ring

def columns (c : Draw n → Bool) (l : Draw n → D) (i : Draw n) (a : D) := c i && decide (a = l i)

def refBits (x : Draw n → D → Bool) : Grid D n := fun a i => x (0,i) a

def reserves (x : Draw (M*H) → D → Bool) (i : Address D M H) := x (if i.1 then 1 else 2,i.2.2) i.2.1

def tieCount (x : Grid D n) (t : D → Bool) (a : D) := cnt (x a) + if t a then 1 else 0

def handles (x : Draw (M*H) → D → Bool) (s : Address D M H → Fin H) : Full D M H := fun i => (reserves x i,s i)

def extras (f : (D → ℕ) → Full D M H → ℝ) (x : Draw (M*H) → D → Bool) :=
  avg (joint (fun _ : D => bit (1/2))) (fun t => avg (joint (fun _ : Address D M H => uniform H))
    (fun s => f (tieCount (refBits x) t) (handles x s)))

def simulate (M H : ℕ) (y : D → ℝ) (f : (D → ℕ) → Full D M H → ℝ) :=
  avg (coins M (M*H)) (fun c => avg (joint (fun _ : Draw (M*H) => y)) (fun l => extras f (columns c l)))

theorem extras_test (hh : 0 < H) {f : (D → ℕ) → Full D M H → ℝ} (hf : ∀ b, Test01 (f b)) : Test01 (extras f) :=
  fun x => average_test (joint_mem (fun _ => valid (by constructor <;> norm_num))) fun t =>
    average_test (joint_mem (fun _ => uniform_mem hh)) fun s => hf _ _

omit [DecidableEq D] in
theorem prob_mem (hy : y ∈ stdSimplex ℝ D) (a : D) : y a ∈ Set.Icc (0:ℝ) 1 :=
  ⟨hy.1 a,(single_le_sum (f:=y) (fun i _ => hy.1 i) (mem_univ a)).trans_eq hy.2⟩

def target (M : ℕ) (y : D → ℝ) (a : D) := intensity M*y a

omit [DecidableEq D] in
theorem target_mem (hm : 1 ≤ (M:ℝ)) (hy : y ∈ stdSimplex ℝ D) (a : D) : target M y a ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (intensity_mem hm).1 (hy.1 a),mul_le_one₀ (intensity_mem hm).2 (hy.1 a) (prob_mem hy a).2⟩

theorem categorical (hm : 1 ≤ (M:ℝ)) (hy : y ∈ stdSimplex ℝ D) (f : (D → Bool) → ℝ) (hf : Test01 f) :
    avg (pair (bit (intensity M)) y) (fun z => f (fun a => z.1 && decide (a = z.2))) ≤
    avg (joint (fun a => bit (target M y a))) f + (intensity M)^2 := by
  have e := linear_le _ (target_mem hm hy) f hf
  have s : ∑ a, target M y a = intensity M := by simp only [target,← mul_sum,hy.2,mul_one]
  unfold linear at e; rw [s] at e
  refine le_trans (le_of_eq ?_) e
  rw [pair_avg,avg,Fintype.sum_bool]; simp only [Bool.true_and,Bool.false_and,avg_const hy,bit,if_true,Bool.false_eq_true,if_false]
  simp only [avg,target,← mul_assoc,mul_sum,add_comm]; rfl

private def tensors : (Draw (M*H) → D → Bool) ≃ Grid D (M*H) × (Address D M H → Bool) where
  toFun x := (refBits x,reserves x)
  invFun z := fun i a => if i.1 = 0 then z.1 a i.2 else z.2 (decide (i.1 = 1),a,i.2)
  left_inv x := by funext ⟨c,i⟩ a; fin_cases c <;> rfl
  right_inv z := by apply Prod.ext; rfl; funext ⟨b,a,i⟩; cases b <;> rfl

theorem repackage (y : D → ℝ) (f : (D → ℕ) → Full D M H → ℝ) :
    avg (joint (fun _ : Draw (M*H) => joint (fun a => bit (target M y a)))) (extras f) =
    avg (joint (fun a => iid (bit (target M y a)) (M*H))) (fun x =>
      avg (joint (fun _ : D => bit (1/2))) (fun t => avg (joint (markedLaw M H y)) (f (tieCount x t)))) := by
  let W := joint (fun a => iid (bit (target M y a)) (M*H))
  let Q := joint (fun i : Address D M H => bit (target M y i.2.1))
  let T := joint (fun _ : D => bit (1/2))
  let S := joint (fun _ : Address D M H => uniform H)
  let G := fun (z : Grid D (M*H) × (Address D M H → Bool)) => avg T (fun t => avg S (fun s => f (tieCount z.1 t) (fun i => (z.2 i,s i))))
  calc
    _ = avg (pair W Q) G := by
      refine Fintype.sum_equiv tensors _ _ fun x => ?_
      change _ * extras f x = pair W Q (refBits x,reserves x) * extras f x
      congr 1
      simp only [W,Q,joint,pair,iid,Fintype.prod_prod_type,Fintype.prod_bool,refBits,reserves]
      rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
      congr 1
      · exact prod_comm
      · congr 1 <;> exact prod_comm
    _ = _ := by
      rw [pair_avg]; apply congrArg (avg W); funext x; unfold G; rw [Threshold.commute Q T]
      apply congrArg (avg T); funext t
      have h (i : Address D M H) : target M y i.2.1 = rates M H y i.2.1 i.2.2 := by unfold target intensity rates; ring
      unfold Q S; simp_rw [h]; exact pair_joint _ _ (f (tieCount x t))

theorem simulator_error (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) (hy : y ∈ stdSimplex ℝ D)
    (f : (D → ℕ) → Full D M H → ℝ) (hf : ∀ b, Test01 (f b)) :
    simulate M H y f ≤ avg (joint (fun a => iid (bit (target M y a)) (M*H))) (fun x =>
      avg (joint (fun _ : D => bit (1/2))) (fun t => avg (joint (markedLaw M H y)) (f (tieCount x t)))) +
      3*(M*H:ℕ)*(intensity M)^2 := by
  let I := Draw (M*H)
  let w := fun _ : I => bit (intensity M)
  let q := fun _ : I => y
  let a := fun (_ : I) (z : Bool × D) (d : D) => z.1 && decide (d = z.2)
  rw [← repackage]
  unfold simulate coins
  refine le_trans (pair_joint w q (fun z => extras f (fun i => a i (z i)))).le ?_
  refine (hybrid _ (fun _ => joint (fun d => bit (target M y d))) (fun _ => pair_mem (valid (intensity_mem hm)) hy)
    (fun _ => joint_mem fun d => valid (target_mem hm hy d)) a (fun _ => id) (fun _ => intensity M^2)
    (fun _ => categorical hm hy) (extras f) (extras_test hh hf)).trans_eq ?_
  simp [I,Draw]

#print axioms cap
#print axioms simulator_error
end
end TransportGame.Pool.Reserve
