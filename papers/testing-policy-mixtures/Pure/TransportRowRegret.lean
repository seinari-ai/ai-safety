import Pure.TransportRowPolicy
import Pure.TransportPotential

/-! Categorical row regret: the paid quantity is the conditional error
probability for the observed symbol. The comparator uses its exact mean. -/
namespace TransportGame.Categorical
open Finset Real Mirror
open scoped Classical
noncomputable section
variable {Ω X D : Type} [Fintype X] [Fintype D] [Nonempty X] [Nonempty D]

private theorem update {η γ : ℝ} {v u : Cell X D → ℝ} (a : Cell X D) (hv : v ∈ (rows X D).carrier)
    (pos : interior v) (hu : u ∈ (rows X D).carrier) (he : 0 < η) (hg : 0 < γ) :
    η*(errorBit v a - fee η γ v u a) ≤
      potential u v - potential u ((rows X D).step η v (estimate γ v a)) := by
  let x := 1/(radius v a+γ)
  have rp := radius_pos hv pos a
  have xp : 0 ≤ x := by unfold x; positivity
  have e : (radius v a+γ)*x = 1 := mul_one_div_cancel (by positivity)
  have h := le_radius hv a
  have vx : v a * x ≤ 1 := by nlinarith
  have s : v a * √(v a) * x ^ 2 ≤ √(radius v a)*x := by
    calc
      _ = (√(v a)*x)*(v a*x) := by ring
      _ ≤ √(v a)*x := mul_le_of_le_one_right (by positivity) vx
      _ ≤ _ := mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) xp
  have l : ∀ i, 0 ≤ estimate γ v a i := by intro i; unfold estimate; split; exact xp; exact le_rfl
  have z := (rows X D).step_bound pos hu he l
  have left : ∑ i, (v i-u i)*estimate γ v a i = (v a-u a)*x := by simp [estimate,x,mul_ite]
  have right : ∑ i, v i * √(v i) * (estimate γ v a i)^2 = v a * √(v a) * x^2 := by
    simp [estimate,x,ite_pow,mul_ite]
  rw [left,right] at z
  have diff : errorBit v a - fee η γ v u a ≤ (v a-u a)*x - η*√(radius v a)*x := by
    have d : errorBit v a * radius v a = v a := div_mul_cancel₀ _ rp.ne'
    have t := mul_le_of_le_one_right hg.le (error_mem hv pos a).2
    have b : errorBit v a ≤ (v a + γ)*x := by
      calc
        _ = (errorBit v a * (radius v a + γ))*x := by rw [mul_assoc,e,mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [mul_add,d]; linarith) xp
    rw [show fee η γ v u a = (u a+γ+η*√(radius v a))*x by unfold fee x; ring]
    linarith only [b]
  linarith only [z,mul_le_mul_of_nonneg_left s (sq_nonneg η),mul_le_mul_of_nonneg_left diff he.le]

theorem pathwise {η γ : ℝ} (a : Ω → Cell X D) (M : List Ω → Cell X D → ℝ) (u : Cell X D → ℝ)
    (hu : u ∈ (rows X D).carrier) (he : 0 < η) (hg : 0 < γ) (h : List Ω) :
    total (fun s o => errorBit (policy η γ a s) (a o) - mean u (M s)) h ≤
      2 * √(Fintype.card (Cell X D):ℝ)/η +
      total (fun s o => fee η γ (policy η γ a s) u (a o) - mean u (M s)) h := by
  refine telescope (V := fun s => potential u (policy η γ a s)) he (initial hu.1)
    (fun s => potential_nonneg hu.1 (policy_mem _ _ _ s).2) (fun s o => ?_) h
  simp only [policy,sub_sub_sub_cancel_right]
  exact update _ (policy_mem _ _ _ s).1 (policy_mem _ _ _ s).2 hu he hg

theorem regret_tail [Fintype Ω] {η γ R : ℝ} (T : ℕ) (w : List Ω → Ω → ℝ) (a : Ω → Cell X D)
    (M : List Ω → Cell X D → ℝ) (u : Cell X D → ℝ) (hw : ∀ h, w h ∈ stdSimplex ℝ Ω)
    (hm : ∀ h, channel (M h)) (hu : u ∈ (rows X D).carrier)
    (he : η ∈ Set.Ioc (0:ℝ) 1) (hg : γ ∈ Set.Ioc (0:ℝ) 1)
    (mom : ∀ h (f : Cell X D → ℝ), ∑ o, w h o * f (a o) =
      ∑ i, block (policy η γ a h) i.1 * M h i * f i) :
    tree w (fun h => if R ≤ total (fun h o => errorBit (policy η γ a h) (a o) - mean u (M h)) h
      then 1 else 0) T [] ≤ exp (γ/3 * (2 * √(Fintype.card (Cell X D) : ℝ)/η +
        T * (Fintype.card (Cell X D) * γ + η * √(Fintype.card (Cell X D) : ℝ)) - R)) :=
  potential_tail T (fun h => (hw h).1) hg.1 (pathwise a M u hu he.1 hg.1)
    (fun h => fee_mgf a (hw h) (policy_mem η γ a h).1 (policy_mem η γ a h).2 (hm h) hu he hg (mom h))

#print axioms pathwise
#print axioms regret_tail
end
end TransportGame.Categorical
