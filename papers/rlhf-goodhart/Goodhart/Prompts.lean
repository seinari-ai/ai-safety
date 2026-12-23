import Goodhart.Testing

/-! Tensorization at fixed sample count. One data set, a random context on each draw, and all
2^d possible assignments of preferences to contexts. Learners may use the entire tagged history.
The exact reduction does not approximate occupancy counts by independent Poisson variables. -/

noncomputable section
namespace Goodhart
open Finset Function

variable {I : Type} [Fintype I]

structure Survey (I : Type) [Fintype I] where
  freq : I → ℝ
  prob : freq ∈ simplex I
  cover : I → Rate
  noise : I → Rate

namespace Survey

variable (D : Survey I)

def effective (i : I) : Rate :=
  ⟨D.freq i * (D.cover i).val, mul_nonneg (D.prob.1 i) (D.cover i).property.1,
    (mul_le_of_le_one_right (D.prob.1 i) (D.cover i).property.2).trans
      (mem_Icc_of_mem_stdSimplex D.prob i).2⟩

def localTest (i : I) := signal (D.cover i) (D.noise i)

def reduced (i : I) := signal (D.effective i) (D.noise i)

def data : Channel (I → Bool) (I × Reply) where
  law θ a := D.freq a.1 * (D.localTest a.1).law (θ a.1) a.2
  prob := by
    intro θ
    refine ⟨fun a => mul_nonneg (D.prob.1 _) (((D.localTest _).prob _).1 _), ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, fun i => ((D.localTest i).prob (θ i)).2, mul_one, D.prob.2]

lemma data_run (f : I × Reply → (I → Bool) → ℝ) (θ : I → Bool) :
    D.data.run f θ = ∑ j, D.freq j * ∑ y, (D.localTest j).law (θ j) y * f (j,y) θ := by
  rw [Channel.run, Fintype.sum_prod_type]
  simp only [data, mul_sum, mul_assoc]

/-- At deployment each context gets its own feasible action, scored with test frequencies μ. -/
def tasks (μ : I → ℝ) (F : I → Menu Bool) : Menu (I → Bool) where
  carrier := (fun (g : I → Bool → ℝ) (θ : I → Bool) => ∑ i, μ i * g i (θ i)) ''
    {g | ∀ i, g i ∈ (F i).carrier}
  inhabited := by
    choose g hg using fun i => (F i).inhabited
    exact ⟨_, g, hg, rfl⟩
  compact := (isCompact_pi_infinite (s := fun i => (F i).carrier) fun i => (F i).compact).image
    (by fun_prop)
  convex := by
    rintro _ ⟨g,hg,rfl⟩ _ ⟨k,hk,rfl⟩ a b ha hb hab
    refine ⟨a • g + b • k, fun i => (F i).convex (hg i) (hk i) ha hb hab, ?_⟩
    funext θ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

variable [DecidableEq I]

private lemma collapse (i : I) (x y : ℝ) :
    (∑ j, D.freq j * (if j = i then x else y)) = D.freq i * x + (1-D.freq i) * y := by
  have h (j : I) : D.freq j * (if j = i then x else y) =
      (if j = i then D.freq j * (x-y) else 0) + D.freq j * y := by split <;> ring
  simp_rw [h]
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), ← sum_mul, D.prob.2]
  ring

private lemma coarsen (i : I) (θ : I → Bool) (f : Reply → Bool → ℝ) :
    D.data.run (fun a t => f (if a.1 = i then a.2 else none) (t i)) θ =
      (D.reduced i).run f (θ i) := by
  rw [data_run]
  have he (j : I) : (∑ y, (D.localTest j).law (θ j) y * f (if j = i then y else none) (θ i)) =
      if j = i then (D.localTest i).run f (θ i) else f none (θ i) := by
    by_cases h : j = i
    · subst j; simp only [ite_true, Channel.run]
    · simp only [h, if_false, ← sum_mul, ((D.localTest j).prob (θ j)).2, one_mul]
  simp only [he]
  rw [collapse]
  simp only [localTest, reduced, signal_run, effective]
  ring

/-- Construct a joint learner by discarding off-target comparisons for each decision. -/
theorem lift (μ : I → ℝ) (F : I → Menu Bool) (n : ℕ) (x : I → Bool → ℝ)
    (hx : ∀ i, x i ∈ ((D.reduced i).passive (F i) n).carrier) :
    (fun θ => ∑ i, μ i * x i (θ i)) ∈ (D.data.passive (tasks μ F) n).carrier := by
  induction n generalizing x with
  | zero => exact ⟨x,hx,rfl⟩
  | succ n ih =>
    have h (i : I) : ∃ f : Reply → Bool → ℝ,
        (∀ y, f y ∈ ((D.reduced i).passive (F i) n).carrier) ∧ (D.reduced i).run f = x i := hx i
    choose f hf he using h
    let g := fun (a : I × Reply) (i : I) => f i (if a.1 = i then a.2 else none)
    refine ⟨fun a θ => ∑ i, μ i * g a i (θ i), fun a => ih (g a) fun i => hf i _, ?_⟩
    funext θ
    rw [Channel.run]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have e := D.coarsen i θ (f i)
    rw [he, Channel.run] at e
    calc
      _ = μ i * ∑ a, D.data.law θ a * g a i (θ i) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = _ := congrArg (μ i * ·) e

/-- Restrict a full procedure to two worlds differing in bit i. Off-target observations have
identical laws in that pair, even though the responses can reveal other hidden bits. -/
private lemma pair_step (F : Menu Bool) (i : I) (n : ℕ) (θ : I → Bool)
    (g : I × Reply → (I → Bool) → ℝ)
    (ih : ∀ a x y, x * g a (update θ i true) + y * g a (update θ i false) ≤
      V F (D.effective i) (D.noise i) n x y) (x y : ℝ) :
    x * D.data.run g (update θ i true) + y * D.data.run g (update θ i false) ≤
      V F (D.effective i) (D.noise i) (n+1) x y := by
  let t := update θ i true
  let f := update θ i false
  let σ := (D.noise i).val
  let c := (D.cover i).val
  let v := V F (D.effective i) (D.noise i) n
  let u := (1-c) * v x y + c * (v ((1-σ)*x) (σ*y) + v (σ*x) ((1-σ)*y))
  let e (j : I) (w : I → Bool) := ∑ a, (D.localTest j).law (w j) a * g (j,a) w
  have bound (j : I) : x * e j t + y * e j f ≤ if j = i then u else v x y := by
    by_cases hj : j = i
    · subst j; rw [if_pos rfl]
      have h₀ := mul_le_mul_of_nonneg_left (ih (i,none) x y) (sub_nonneg.mpr (D.cover i).property.2)
      have h₁ := mul_le_mul_of_nonneg_left (ih (i,some true) ((1-σ)*x) (σ*y)) (D.cover i).property.1
      have h₂ := mul_le_mul_of_nonneg_left (ih (i,some false) (σ*x) ((1-σ)*y)) (D.cover i).property.1
      simp only [e, t, f, update_self, u, c, v, σ, localTest, signal, Fintype.sum_option,
        Fintype.sum_bool, tri, vec_true, vec_false] at *
      linarith
    · rw [if_neg hj]
      have ht : t j = θ j := update_of_ne hj _ _
      have hf : f j = θ j := update_of_ne hj _ _
      simp only [e, ht, hf, mul_sum, ← sum_add_distrib]
      calc
        _ ≤ ∑ a, (D.localTest j).law (θ j) a * v x y := by
          apply sum_le_sum
          intro a _
          exact le_trans (le_of_eq (by dsimp [t,f]; ring))
            (mul_le_mul_of_nonneg_left (ih (j,a) x y) (((D.localTest j).prob (θ j)).1 a))
        _ = _ := by rw [← sum_mul, ((D.localTest j).prob (θ j)).2, one_mul]
  rw [data_run, data_run]
  change x * (∑ j, D.freq j * e j t) + y * (∑ j, D.freq j * e j f) ≤ _
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ j, D.freq j * (if j = i then u else v x y) := by
      apply sum_le_sum
      intro j _
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (bound j) (D.prob.1 j))
    _ = _ := by rw [collapse, V_step]; dsimp [u,c,σ,v,effective]; ring

private lemma decompose (μ : I → ℝ) (F : I → Menu Bool) (n : ℕ) {z : (I → Bool) → ℝ}
    (hz : z ∈ (D.data.passive (tasks μ F) n).carrier) :
    ∃ g : I → (I → Bool) → ℝ, (∀ θ, z θ = ∑ i, μ i * g i θ) ∧
      ∀ i θ x y, x * g i (update θ i true) + y * g i (update θ i false) ≤
        V (F i) (D.effective i) (D.noise i) n x y := by
  induction n generalizing z with
  | zero =>
    obtain ⟨a, ha, rfl⟩ := hz
    refine ⟨fun i θ => a i (θ i), fun _ => rfl, fun i θ x y => ?_⟩
    simp only [update_self, V_zero, ← vec_dot]
    exact (F i).le_value _ (ha i)
  | succ n ih =>
    obtain ⟨a, ha, rfl⟩ := hz
    choose g h₁ h₂ using fun b => ih (ha b)
    refine ⟨fun i => D.data.run (fun b => g b i), fun θ => ?_, fun i θ =>
      D.pair_step (F i) i n θ _ (fun b => h₂ b i θ)⟩
    simp only [Channel.run, h₁, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma pair_sum (i : I) (g : (I → Bool) → ℝ) (v : ℝ)
    (h : ∀ θ, 1/2 * g (update θ i true) + 1/2 * g (update θ i false) ≤ v) :
    (∑ θ, g θ) ≤ ∑ _θ : I → Bool, v := by
  let swap := fun θ : I → Bool => update θ i (!(θ i))
  have hs : Involutive swap := by intro θ; simp [swap, update_idem]
  have e := Equiv.sum_comp (hs.toPerm swap) g
  change (∑ θ, g (swap θ)) = ∑ θ, g θ at e
  have hp (θ : I → Bool) : 1/2 * g θ + 1/2 * g (swap θ) ≤ v := by
    have he : update θ i (θ i) = θ := update_eq_self i θ
    specialize h θ
    unfold swap
    cases ht : θ i <;> rw [ht] at he <;> simp only [he, Bool.not_true, Bool.not_false] at * <;> linarith
  have hh := sum_le_sum (s := univ) fun θ _ => hp θ
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, e] at hh
  linarith

/-- Exact minimax value for arbitrary, potentially different, train and test prompt frequencies.
The upper bound quantifies over joint learners with access to all n comparisons. -/
theorem exact (μ : I → ℝ) (hμ : μ ∈ simplex I) (F : I → Menu Bool) (hF : ∀ i, Fair (F i)) (n : ℕ) :
    (D.data.passive (tasks μ F) n).Exact
      (∑ i, μ i * optimum (F i) (D.effective i) (D.noise i) n) := by
  let v (i : I) := optimum (F i) (D.effective i) (D.noise i) n
  constructor
  · have h (i : I) : (fun _ => v i) ∈ ((D.reduced i).passive (F i) n).carrier :=
      ((hF i).passive (D.effective i) (D.noise i) n).constant (Menu.best_mem _ half)
    exact ⟨_, D.lift μ F n _ h, fun _ => le_rfl⟩
  · intro z hz
    obtain ⟨g,hg,h⟩ := D.decompose μ F n hz
    have hsum : (∑ θ, z θ) ≤ ∑ _θ : I → Bool, ∑ i, μ i * v i := by
      simp_rw [hg]
      rw [sum_comm, sum_comm (s := (univ : Finset (I → Bool)))]
      apply sum_le_sum
      intro i _
      rw [← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (pair_sum i (g i) (v i) fun θ => h i θ _ _) (hμ.1 i)
    obtain ⟨θ, -, he⟩ := exists_le_of_sum_le univ_nonempty hsum
    exact ⟨θ, he⟩

end Survey
end Goodhart
