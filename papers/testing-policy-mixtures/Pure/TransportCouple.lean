import Pure.TransportRetained

/-! Two dimension-free comparisons. Product errors add for arbitrary
bounded tests; the linear single-success law loses at most the second
factorial moment. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Threshold
open scoped Classical
noncomputable section
variable {I A B C : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]

def Test01 {X : Type} (f : X → ℝ) := ∀ x, f x ∈ Set.Icc (0:ℝ) 1

omit [DecidableEq I] in
theorem average_test {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I) {f : I → ℝ} (hf : Test01 f) :
    avg w f ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(avg_const hw _).symm.le.trans (avg_le hw fun i => (hf i).1),
   (avg_le hw fun i => (hf i).2).trans_eq (avg_const hw _)⟩

omit [DecidableEq I] in
theorem avg_error {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I) {f g : I → ℝ} {c : ℝ}
    (h : ∀ i, f i ≤ g i+c) : avg w f ≤ avg w g+c := by
  refine (avg_le hw h).trans_eq ?_; simp only [avg,mul_add,sum_add_distrib,← sum_mul,hw.2,one_mul]

omit [DecidableEq I] in
theorem dual_error {w : I → ℝ} {q : A → ℝ} (hw : w ∈ stdSimplex ℝ I) (hq : q ∈ stdSimplex ℝ A)
    {f : I → ℝ} {g : A → ℝ} {c : ℝ} (h : avg w (fun i => 1-f i) ≤ avg q (fun i => 1-g i)+c) :
    avg q g ≤ avg w f+c := by
  simp only [avg,mul_sub,mul_one,sum_sub_distrib,hw.2,hq.2] at h ⊢; linarith

theorem hybrid (p : I → A → ℝ) (q : I → B → ℝ) (hp : ∀ i, p i ∈ stdSimplex ℝ A)
    (hq : ∀ i, q i ∈ stdSimplex ℝ B) (a : I → A → C) (b : I → B → C) (e : I → ℝ)
    (h : ∀ i (g : C → ℝ), Test01 g → avg (p i) (fun x => g (a i x)) ≤ avg (q i) (fun x => g (b i x)) + e i)
    (f : (I → C) → ℝ) (hf : Test01 f) :
    avg (joint p) (fun x => f (fun i => a i (x i))) ≤ avg (joint q) (fun x => f (fun i => b i (x i))) + ∑ i, e i := by
  let P := fun i => pair (p i) (q i)
  let F := fun (s : Finset I) (x : I → A × B) => f (fun i => if i ∈ s then a i (x i).1 else b i (x i).2)
  have step (s : Finset I) (i : I) (hi : i ∉ s) : avg (joint P) (F (insert i s)) ≤ avg (joint P) (F s) + e i := by
    let Q := joint (fun j : {j // j ≠ i} => P j)
    let T := Equiv.piSplitAt i (fun _ => A × B)
    have split (t : Finset I) : avg (joint P) (F t) = avg Q (fun v => avg (P i) (fun z => F t (T.symm (z,v)))) := by
      rw [Threshold.commute,← remove P i (fun z v => F t (T.symm (z,v)))]
      exact congrArg (avg _) (funext fun x => congrArg (F t) (T.symm_apply_apply x).symm)
    rw [split,split]; apply avg_error (joint_mem fun j => pair_mem (hp _) (hq _)); intro v
    let g := fun z => f (fun j => if hj : j = i then z else if j ∈ s then a j (v ⟨j,hj⟩).1 else b j (v ⟨j,hj⟩).2)
    have E (z : A × B) : F (insert i s) (T.symm (z,v)) = g (a i z.1) ∧ F s (T.symm (z,v)) = g (b i z.2) := by
      constructor <;> apply congrArg f <;> funext j <;> by_cases hj : j = i <;> simp [T,hj,hi,Equiv.piSplitAt_symm_apply]
    simp only [(E _).1,(E _).2,P,pair_avg,avg_const (hq _),avg_const (hp _)]
    exact h i g (fun _ => hf _)
  have bound (s : Finset I) : avg (joint P) (F s) ≤ avg (joint P) (F ∅) + ∑ i ∈ s, e i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [sum_insert hi]; linarith only [ih,step s i hi]
  have t := bound univ
  simp only [P,← pair_joint,F,mem_univ,if_true,notMem_empty,if_false,avg_const (joint_mem hp),avg_const (joint_mem hq)] at t
  exact t

variable (p : I → ℝ)
def singleBit (i j : I) := decide (j = i)

def linear (p : I → ℝ) (f : (I → Bool) → ℝ) := (1-∑ i, p i)*f (fun _ => false) + ∑ i, p i * f (singleBit i)

theorem linear_le (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (f : (I → Bool) → ℝ) (hf : Test01 f) :
    linear p f ≤ avg (joint (fun i => bit (p i))) f + (∑ i, p i)^2 := by
  let P := fun i => bit (p i)
  have v : ∀ i, P i ∈ stdSimplex ℝ Bool := fun i => valid (hp i)
  let B := fun (x : I → Bool) i => hit true (x i)
  let C := fun x i j => if j = i then (0:ℝ) else B x i * B x j
  let O := fun _ : I => false
  have bp (x : I → Bool) (i : I) : 0 ≤ B x i := by unfold B hit; split <;> norm_num
  have cp (x : I → Bool) (i j : I) : 0 ≤ C x i j := by unfold C; split; rfl; exact mul_nonneg (bp ..) (bp ..)
  have point (x : I → Bool) : f O + (∑ i, B x i * (f (singleBit i)-f O)) ≤ f x + ∑ i, ∑ j, C x i j := by
    by_cases z : x = O
    · subst x; simp [C,B,O,hit]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp z
    have xi : x i = true := Bool.eq_true_of_not_eq_false hi
    rw [← add_sum_erase _ _ (mem_univ i)]
    have bi : B x i = 1 := by simp [B,hit,xi]
    rw [bi,one_mul,← add_assoc,add_sub_cancel]
    have u (j : I) (hj : j ∈ univ.erase i) : B x j * (f (singleBit j)-f O) ≤ ∑ k, C x j k := by
      refine le_trans ?_ (single_le_sum (f:=C x j) (fun k _ => cp _ _ _) (mem_univ i))
      rw [show C x j i = B x j by simp [C,(mem_erase.mp hj).1.symm,bi]]
      exact mul_le_of_le_one_right (bp ..) (by linarith [(hf (singleBit j)).2,(hf O).1])
    rw [← add_sum_erase _ (fun j => ∑ k, C x j k) (mem_univ i),← add_assoc]
    refine add_le_add ?_ (sum_le_sum u)
    by_cases e : x = singleBit i
    · rw [← e]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => cp ..)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp e
    have ne : j ≠ i := by intro e; subst j; simp [xi,singleBit] at hj
    have xj : x j = true := by simpa [singleBit,ne] using hj
    have q := single_le_sum (f:=C x i) (fun k _ => cp _ _ _) (mem_univ j)
    rw [show C x i j = 1 by simp [C,B,hit,xi,xj,ne]] at q
    linarith only [q,(hf (singleBit i)).2,(hf x).1]
  have est := avg_le (joint_mem v) point
  have h (i : I) : avg (P i) (hit true) = p i := by simp [avg,P,bit,hit]
  have m (i : I) : avg (joint P) (fun x => B x i * (f (singleBit i)-f O)) = p i * (f (singleBit i)-f O) := by
    rw [marginal v i (fun b => hit true b * (f (singleBit i)-f O))]; simp [P,avg,bit,hit]
  have c (i j : I) : avg (joint P) (fun x => C x i j) ≤ p i * p j := by
    by_cases l : j = i
    · simp only [C,l,if_true,avg_const (joint_mem v)]; exact mul_self_nonneg _
    simp only [C,if_neg l,B]; rw [distinct v i j l (hit true) (hit true),h,h]
  have ad (g l : (I → Bool) → ℝ) : avg (joint P) (fun x => g x + l x) = avg (joint P) g + avg (joint P) l := by simp [avg,mul_add,sum_add_distrib]
  rw [ad,ad,avg_const (joint_mem v),avg_sum,avg_sum] at est
  simp only [m,avg_sum] at est
  refine le_trans ?_ (est.trans (add_le_add le_rfl ?_))
  · unfold linear; simp only [mul_sub,sum_sub_distrib,← sum_mul,O]; exact le_of_eq (by ring)
  · rw [sq,sum_mul]; simp_rw [mul_sum]; exact sum_le_sum fun i _ => sum_le_sum fun j _ => c i j

#print axioms hybrid
#print axioms linear_le
end
end TransportGame.Pool.Reserve
