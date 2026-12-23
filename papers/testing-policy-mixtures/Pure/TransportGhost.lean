import Pure.TransportProfiles

/-! Ghost exchange on whole bin blocks. The selector may inspect all
blocks. The monotone profiles need be specified only for deterministic
pairs of possible outcomes in each bin. -/
namespace TransportGame.Pool.Threshold
open Finset Real
open scoped Classical
noncomputable section
variable {D G U : Type} [Fintype D] [DecidableEq D] [Fintype G] [Fintype U]

def exch (σ : D → Bool) (x : (D → U) × (D → U)) :=
  ((fun i => if σ i then x.1 i else x.2 i), (fun i => if σ i then x.2 i else x.1 i))

omit [Fintype U] [Fintype D] [DecidableEq D] in
theorem exch_twice (σ : D → Bool) (x : (D → U) × (D → U)) : exch σ (exch σ x) = x := by
  ext i <;> simp only [exch] <;> split <;> simp

theorem exchange (P : D → U → ℝ) (f : (D → U) × (D → U) → ℝ) :
    let w := pair (joint P) (joint P)
    avg w f = avg w (fun x => avg (signs D) (fun σ => f (exch σ x))) := by
  intro w
  have e (σ : D → Bool) : avg w (fun x => f (exch σ x)) = avg w f := by
    let T : ((D → U) × (D → U)) ≃ _ := ⟨exch σ,exch σ,exch_twice σ,exch_twice σ⟩
    refine Fintype.sum_equiv T _ _ fun x => ?_
    change w x * f (exch σ x) = w (exch σ x) * f (exch σ x)
    congr 1; unfold w pair joint; rw [← prod_mul_distrib,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by simp only [exch]; split <;> ring
  have h := avg_const (signs_mem (D:=D)) (avg w f)
  refine h.symm.trans ?_
  have a : (fun _ : D → Bool => avg w f) = (fun σ => avg w (fun x => f (exch σ x))) := funext fun σ => (e σ).symm
  rw [a]; simp only [avg,mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem mean_zero (w : D → ℝ) : avg (signs D) (fun σ => signed σ w) = 0 := by
  unfold signs signed; rw [avg_sum]
  refine sum_eq_zero fun d _ => ?_
  have c : coin ∈ stdSimplex ℝ Bool := ⟨fun _ => by norm_num [coin],by rw [Fintype.sum_bool]; norm_num [coin]⟩
  rw [marginal (fun _ : D => c) d (fun x => sign x * w d),avg,Fintype.sum_bool]
  simp [coin,sign]

omit [DecidableEq D] [Fintype D] in
theorem root {p : U → ℝ} (hp : p ∈ stdSimplex ℝ U) (f : U → ℝ) (hf : ∀ i, 0 ≤ f i) :
    avg p (fun i => √(f i)) ≤ √(avg p f) := by
  have s := sum_mul_sq_le_sq_mul_sq univ (fun i => √(p i)) (fun i => √(p i)*√(f i))
  simp only [← mul_assoc,← sq,mul_pow,sq_sqrt (hp.1 _),sq_sqrt (hf _),hp.2,one_mul] at s
  exact le_sqrt_of_sq_le s

/-- A compact common hypothesis for the drift multiplier and the integrated
threshold difference. Include a constant offset; it has zero signed mean. -/
def Profile (F : U → ℝ → ℝ) (b : U → U → ℝ) :=
  ∀ x y, ∃ (a : ℝ) (r : ℝ → ℝ), Monotone r ∧ (∀ t, r t ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ t, F x t - F y t = a + b x y * r t

def atTime (V : D → G → ℝ) (m : G → ℝ) (i : D) := ∑ g, V i g * m g

theorem ghost {P : D → U → ℝ} (v : ∀ i, P i ∈ stdSimplex ℝ U) (V : D → G → ℝ)
    (F : D → U → ℝ → ℝ) (b : D → U → U → ℝ) (prof : ∀ i, Profile (F i) (b i))
    (m : (D → U) → G → ℝ) :
    avg (joint P) (fun x => ∑ i, (F i (x i) (atTime V (m x) i) -
      avg (P i) (fun y => F i y (atTime V (m x) i)))) ≤
      410 * √(Fintype.card G+2:ℝ) * √(∑ i, avg (P i) (fun u => avg (P i) (fun y => b i u y ^ 2))) := by
  let w := pair (joint P) (joint P)
  let f := fun x : (D → U) × (D → U) => ∑ i, (F i (x.1 i) (atTime V (m x.1) i) - F i (x.2 i) (atTime V (m x.1) i))
  let B := fun x : (D → U) × (D → U) => ∑ i, b i (x.1 i) (x.2 i)^2
  let C := 410 * √(Fintype.card G+2:ℝ)
  have hw : w ∈ stdSimplex ℝ _ := pair_mem (joint_mem v) (joint_mem v)
  have eq (x : D → U) : avg (joint P) (fun y => f (x,y)) = ∑ i, (F i (x i) (atTime V (m x) i) -
      avg (P i) (fun y => F i y (atTime V (m x) i))) := by
    unfold f; rw [avg_sum]; refine sum_congr rfl fun i _ => ?_
    rw [← marginal v i (fun y => F i y (atTime V (m x) i)),← avg_const (joint_mem v) (F i (x i) (atTime V (m x) i))]
    simp only [avg,mul_sub,sum_sub_distrib,← sum_mul,(joint_mem v).2,one_mul]
  have eB : avg w B = ∑ i, avg (P i) (fun u => avg (P i) (fun y => b i u y ^ 2)) := by
    unfold B w; rw [avg_sum]; refine sum_congr rfl fun i _ => ?_
    rw [pair_avg]; simp_rw [show ∀ x : D → U, avg (joint P) (fun y => b i (x i) (y i)^2) = _ from fun x => marginal v i (fun y => b i (x i) y ^ 2)]
    exact marginal v i (fun u => avg (P i) (fun y => b i u y ^ 2))
  simp_rw [← eq]; rw [← pair_avg _ _ f,exchange,← eB]
  apply le_trans (b:=avg w (fun x => C*√(B x)))
  · apply avg_le hw; intro x
    choose a r mono rng diff using fun i => prof i (x.1 i) (x.2 i)
    let q := fun σ => m (exch σ x).1
    let R := fun σ i => r i (atTime V (q σ) i)
    let c := fun i => b i (x.1 i) (x.2 i)
    have l := monotone c V q R (fun σ i => rng _ _) (fun i _ _ h => mono i h)
    have z (σ : D → Bool) : f (exch σ x) = signed σ a + signed σ (fun i => c i * R σ i) := by
      unfold f signed; rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
      change F i ((exch σ x).1 i) (atTime V (q σ) i) - F i ((exch σ x).2 i) (atTime V (q σ) i) = _
      have d := diff i (atTime V (q σ) i)
      unfold c R sign; simp only [exch]; split <;> linarith only [d]
    simp_rw [z]
    have m0 := mean_zero a
    simp only [avg,mul_add,sum_add_distrib] at m0 ⊢
    rw [m0,zero_add]; exact l
  · rw [avg_scale]; exact mul_le_mul_of_nonneg_left (root hw B (fun _ => sum_nonneg fun _ _ => sq_nonneg _)) (by unfold C; positivity)

#print axioms ghost
end
end TransportGame.Pool.Threshold
