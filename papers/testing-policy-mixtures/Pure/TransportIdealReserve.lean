import Pure.TransportSimulator
import Pure.TransportRefineCount

/-! The sparse sampler's reference counts are replaced once by the
padded integer clocks used by the retained endpoint. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D] {M H n : ℕ} {y : D → ℝ}

def refLaw (M H : ℕ) (y : D → ℝ) (a : D) :=
  Slots.mass (Slots.tie (M*H) ⌊((M*H:ℕ):ℝ)*y a⌋₊ (intensity M))

def ideal (M H : ℕ) (y : D → ℝ) (f : (D → ℕ) → Full D M H → ℝ) :=
  avg (joint (refLaw M H y)) (fun w => avg (joint (markedLaw M H y)) (f (fun a => cnt (w a))))

def fee (M H d : ℕ) := 7*((M*H:ℕ):ℝ)*(intensity M)^2 + d*intensity M

omit [Fintype D] [DecidableEq D] in
theorem ref_mem (hm : 1 ≤ (M:ℝ)) (H : ℕ) (y : D → ℝ) (a : D) : refLaw M H y a ∈ stdSimplex ℝ _ :=
  Slots.valid_mass (Slots.tie_valid (intensity_mem hm) _ _)

private theorem tie_compare {p t : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) (g : ℕ → ℝ) (hg : Test01 g) :
    avg (pair (iid (bit (p*t)) n) (bit (1/2))) (fun z => g (cnt z.1 + if z.2 then 1 else 0)) ≤
    avg (Slots.mass (Slots.tie n ⌊(n:ℝ)*t⌋₊ p)) (fun w => g (cnt w)) + (4*n*p^2*t+p) := by
  let f := fun k => (g k+g (k+1))/2
  have hf : Test01 f := fun i => by unfold f; constructor <;> linarith [(hg i).1,(hg i).2,(hg (i+1)).1,(hg (i+1)).2]
  have h : ⌊(n:ℝ)*t⌋₊ ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) ht.2)
  rw [Slots.tie_count _ h,pair_avg]
  refine le_trans (le_of_eq ?_) (compare_ref hp ht n f hf)
  apply congrArg (avg _); funext x; simp [avg,bit,f]; ring

theorem ideal_bound (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) (hy : y ∈ stdSimplex ℝ D)
    (f : (D → ℕ) → Full D M H → ℝ) (hf : ∀ b, Test01 (f b)) :
    simulate M H y f ≤ ideal M H y f + fee M H (Fintype.card D) := by
  let P := fun a => iid (bit (target M y a)) (M*H)
  let B := fun _ : D => bit (1/2)
  let F := fun b => avg (joint (markedLaw M H y)) (f b)
  let c := fun _ : D => fun z : Word (M*H) × Bool => cnt z.1 + if z.2 then 1 else 0
  have pv (a : D) : P a ∈ stdSimplex ℝ _ := joint_mem fun _ => valid (target_mem hm hy _)
  have bv (a : D) : B a ∈ stdSimplex ℝ _ := valid (by constructor <;> norm_num)
  have est := hybrid (fun a => pair (P a) (B a)) (refLaw M H y) (fun a => pair_mem (pv a) (bv a)) (ref_mem hm H y)
    c (fun _ w => cnt w) (fun a => 4*((M*H:ℕ):ℝ)*intensity M^2*y a+intensity M)
    (fun a => tie_compare (intensity_mem hm) (prob_mem hy a) _) F (fun b => average_test (joint_mem (marked_mem hm hh hy)) (hf b))
  rw [← pair_joint P B] at est
  refine (simulator_error hm hh hy f hf).trans ((add_le_add est le_rfl).trans_eq ?_)
  rw [sum_add_distrib,← mul_sum,hy.2,sum_const,card_univ,nsmul_eq_mul]
  change ideal M H y f + _ + _ = _; unfold fee; ring

theorem ideal_close (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) (hy : y ∈ stdSimplex ℝ D)
    (f : (D → ℕ) → Full D M H → ℝ) (hf : ∀ b, Test01 (f b)) :
    |simulate M H y f - ideal M H y f| ≤ fee M H (Fintype.card D) := by
  have upper := ideal_bound hm hh hy f hf
  have lower := ideal_bound hm hh hy (fun b x => 1-f b x) (fun b x => by constructor <;> linarith [(hf b x).1,(hf b x).2])
  have sub {A : Type} [Fintype A] {p : A → ℝ} (v : p ∈ stdSimplex ℝ A) (g : A → ℝ) :
      avg p (fun i => 1-g i) = 1-avg p g := by simp only [avg,mul_sub,mul_one,sum_sub_distrib,v.2]
  have tv : joint (fun _ : D => bit (1/2)) ∈ stdSimplex ℝ _ := joint_mem fun _ => valid (by constructor <;> norm_num)
  simp only [simulate,extras,ideal,sub (joint_mem (marked_mem hm hh hy)),sub (joint_mem (ref_mem hm H y)),
    sub (joint_mem (fun _ : Address D M H => uniform_mem hh)),sub tv,sub (joint_mem (fun _ : Draw (M*H) => hy)),sub (coins_mem hm _)] at lower upper ⊢
  rw [abs_le]; constructor <;> linarith only [lower,upper]

theorem avg_abs_error {I : Type} [Fintype I] {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I)
    {f g : I → ℝ} {c : ℝ} (h : ∀ i, |f i - g i| ≤ c) : |avg w f - avg w g| ≤ c := by
  rw [abs_le]; constructor
  · linarith only [avg_error (f:=g) (g:=f) (c:=c) hw (fun i => by linarith [(abs_le.mp (h i)).1])]
  · linarith only [avg_error (f:=f) (g:=g) (c:=c) hw (fun i => by linarith [(abs_le.mp (h i)).2])]

theorem ideal_close_of (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) (hy : y ∈ stdSimplex ℝ D)
    {f g : (D → ℕ) → Full D M H → ℝ} {c : ℝ} (h : ∀ b x, |f b x - g b x| ≤ c) :
    |ideal M H y f - ideal M H y g| ≤ c :=
  avg_abs_error (joint_mem (ref_mem hm H y)) fun _ => avg_abs_error (joint_mem (marked_mem hm hh hy)) (h _)

#print axioms ideal_close
end
end TransportGame.Pool.Reserve
