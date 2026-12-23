import Pure.TransportNullReserve

/-! An upper bound on the initial reserve potential and a lower bound on
the null potential use a common deterministic center for each reference. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Compensated
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D] {M H n : ℕ} {p T z : ℝ} {y : D → ℝ}

def nullMean (n : ℕ) (p : ℝ) (y : D → ℝ) (g : D → ℕ → ℝ) :=
  ∑ i, run p ⌊n*y i⌋₊ (primitive (g i)) 0

def nullCount (n : ℕ) (y : D → ℝ) (i : D) := ⌊n*y i⌋₊

omit [DecidableEq D] in
theorem null_mass (hp : 0 ≤ p) (hy : y ∈ stdSimplex ℝ D) (n : ℕ) :
    ∑ i, nullCount n y i*p ≤ n*p := by
  rw [← sum_mul]; refine mul_le_mul_of_nonneg_right ?_ hp
  refine (sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (hy.1 i))).trans_eq ?_
  rw [← mul_sum,hy.2,mul_one]

omit [DecidableEq D] in
theorem null_len (hy : y ∈ stdSimplex ℝ D) (n : ℕ) (i : D) : nullCount n y i ≤ n := by
  refine Nat.floor_le_of_le ?_
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((single_le_sum (s:=univ) (fun j _ => hy.1 j) (mem_univ i)).trans_eq hy.2)

theorem null_lower (hp : p ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ stdSimplex ℝ D) (hz : 1 ≤ z) (ht : z ≤ T)
    (g : D → ℕ → ℝ) (hg : ∀ i j, |g i j| ≤ 1) (mass : n*p ≤ T) :
    avg (joint (fun _ : D => iid (bit p) n)) (fun x => if 3*√T*√z ≤ nullMean n p y g -
      energy g (fun i => prior (x i) (nullCount n y i)) then 1 else 0) ≤ exp (-z) := by
  let F := fun i (x : Word n) => run p (nullCount n y i) (primitive (g i)) 0 - primitive (g i) (prior x (nullCount n y i))
  simp only [nullMean,energy,← sum_sub_distrib]
  apply cost_tail (fun _ : D => joint_mem (fun _ : Fin n => valid hp)) F _ hz ht ((null_mass hp.1 hy n).trans mass)
  intro i t h; have a := prefix_mgf hp (show |-t| ≤ 1 by rwa [abs_neg]) (hg i) (null_len hy n i)
  simpa only [iid,neg_sq,neg_mul,← mul_neg,neg_sub,F] using a

theorem init_upper (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) (hy : y ∈ stdSimplex ℝ D) (hz : 1 ≤ z) (ht : z ≤ T)
    (g : D → ℕ → ℝ) (hg : ∀ i j, |g i j| ≤ 1) (mass : ((M*H:ℕ):ℝ)*(1/(M:ℝ)^2) ≤ T) :
    let p := 1/(M:ℝ)^2
    avg (joint (markedLaw M H y)) (fun u => if 3*√T*√z+Fintype.card D*p+3*((M*H:ℕ):ℝ)*p^2 ≤
      energy g (fun i => cnt (stock u H i)) - nullMean (M*H) p y g then 1 else 0) ≤ exp (-z) := by
  intro p
  let n := M*H
  have hp : p ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold p; positivity,one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hm) |>.trans_eq (by norm_num)⟩
  have yi (i) : y i ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1 i,(single_le_sum (s:=univ) (fun j _ => hy.1 j) (mem_univ i)).trans_eq hy.2⟩
  let q := fun i => either (p*y i/2)
  have a (i) : q i ∈ Set.Icc (0:ℝ) 1 ∧ q i ≤ p*y i := either_bound ⟨mul_nonneg hp.1 (hy.1 i),mul_le_one₀ hp.2 (hy.1 i) (yi i).2⟩
  have b : ∑ i, (n:ℝ)*q i ≤ T := by
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (a i).2 (Nat.cast_nonneg n)) ?_
    rw [← mul_sum,← mul_sum,hy.2,mul_one]; exact mass
  let f := fun i (x : Word n) => primitive (g i) (cnt x) - run (q i) n (primitive (g i)) 0
  have v (i) : iid (bit (q i)) n ∈ stdSimplex ℝ _ := joint_mem fun _ => valid (a i).1
  have l := cost_tail v f _ hz ht b (fun i _ h => count_mgf (a i).1 h (primitive_lip (hg i)) n)
  let E := fun x : Grid D n => if 3*√T*√z+Fintype.card D*p+3*(n:ℝ)*p^2 ≤ energy g (fun i => cnt (x i)) - nullMean n p y g then (1:ℝ) else 0
  refine (stock_law hh M y E).trans_le ?_
  have e : (fun i => either (y i/(2*(M:ℝ)^2))) = q := by funext i; unfold q p; congr 1; ring
  simp_rw [show ∀ i, either (y i/(2*(M:ℝ)^2)) = q i from fun i => congrFun e i]; refine le_trans (avg_le (joint_mem v) (fun x => ?_)) l
  have d := sum_le_sum (s:=univ) fun i _ => null_bias hp (yi i) (g i) (hg i) n
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,hy.2,mul_one] at d
  unfold E f q nullMean energy primitive; unfold primitive at d; rw [sum_sub_distrib]; split_ifs <;> first | norm_num1; done | linarith

#print axioms init_upper
#print axioms null_lower
end
end TransportGame.Pool.Reserve
