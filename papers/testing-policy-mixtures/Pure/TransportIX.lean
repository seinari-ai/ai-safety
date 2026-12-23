import Pure.TransportTree
import Mathlib.Analysis.Convex.StdSimplex

/-! One implicit-exploration exponential pays jointly for the comparator,
regularizer stability and estimator bias. The basic inequality is the
EXP3-IX exponential argument (Neu 2015, Lemma 1), applied to a predictable
weight incorporating the square-root regularizer. -/
namespace TransportGame
open Finset Real
noncomputable section
variable {Ω A : Type} [Fintype Ω] [Fintype A]

theorem ix_scalar {p γ x : ℝ} (hp : 0 < p) (hg : 0 < γ) (hx : 0 ≤ x) (le : x ≤ γ) :
    exp (x / (p + γ)) ≤ 1 + x / p := by
  have h : 0 < p + γ := by positivity
  have a : p / (p + x) ≤ -(x / (p + γ)) + 1 := by
    have e : p / (p + x) = -(x / (p + x)) + 1 := by field_simp; ring
    rw [e]; gcongr
  have b := a.trans (add_one_le_exp _)
  rw [exp_neg, le_inv_comm₀ (by positivity) (by positivity)] at b
  exact b.trans_eq (by rw [inv_div]; field_simp)

theorem mass_le {p : A → ℝ} (hp : p ∈ stdSimplex ℝ A) (i : A) : p i ≤ 1 :=
  (single_le_sum (f := p) (fun j _ => hp.1 j) (mem_univ i)).trans_eq hp.2

theorem sqrt_sum {p : A → ℝ} (hp : p ∈ stdSimplex ℝ A) :
    ∑ i, √(p i) ≤ √(Fintype.card A : ℝ) := by
  simpa [hp.2] using Real.sum_sqrt_mul_sqrt_le (g := fun _ => (1:ℝ)) univ hp.1 (fun _ => zero_le_one)

/-- The exponential majorant is affine in the observed loss. This lets a
random menu be integrated before centering, including zero-mass menus. -/
theorem charge_linear {η γ : ℝ} {p m u : A → ℝ}
    (hp : p ∈ stdSimplex ℝ A) (pos : ∀ i, 0 < p i) (hm : ∀ i, m i ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ stdSimplex ℝ A) (he : η ∈ Set.Ioc (0:ℝ) 1) (hg : γ ∈ Set.Ioc (0:ℝ) 1) :
    ∃ f : A → ℝ, (∀ i x, x ∈ Set.Icc (0:ℝ) 1 → exp (γ/3 * charge η γ p u i x) ≤ 1 + x * f i) ∧
      (∑ i, p i * m i * f i) ≤ γ/3 * ((∑ i, u i * m i) + (Fintype.card A * γ + η * √(Fintype.card A : ℝ))) := by
  let a := fun i => u i + γ + η * √(p i)
  have hg' := hg.1; have he' := he.1
  have low (i) : 0 ≤ a i := by unfold a; have := hu.1 i; positivity
  have high (i) : a i ≤ 3 := by
    have h := mul_le_one₀ he.2 (sqrt_nonneg _) (Real.sqrt_le_one.mpr (mass_le hp i))
    unfold a; linarith [mass_le hu i,hg.2]
  let f := fun i => γ/3 * a i / p i
  refine ⟨f,?_,?_⟩
  · intro i x hx
    have h := mul_le_of_le_one_right (low i) hx.2
    have aux : γ/3 * (a i * x) ≤ γ := by
      nlinarith [high i]
    have l := mul_nonneg (low i) hx.1
    have e := ix_scalar (pos i) hg' (by positivity) aux
    unfold f charge a at *; convert e using 2 <;> ring
  calc
    _ ≤ ∑ i, γ/3 * (u i * m i + (γ + η * √(p i))) := by
      refine sum_le_sum fun i _ => ?_
      have eq : p i * m i * f i = γ/3 * (u i * m i + (γ + η * √(p i)) * m i) := by
        unfold f a; have := pos i; field_simp; ring
      rw [eq]; gcongr; exact mul_le_of_le_one_right (by positivity) (hm i).2
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
      gcongr; exact sqrt_sum hp

theorem charge_mgf {η γ : ℝ} {w : Ω → ℝ} {p m u : A → ℝ} (arm : Ω → A) (loss : Ω → ℝ)
    (hw : w ∈ stdSimplex ℝ Ω) (hp : p ∈ stdSimplex ℝ A) (pos : ∀ i, 0 < p i)
    (hl : ∀ o, loss o ∈ Set.Icc (0:ℝ) 1) (hm : ∀ i, m i ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ stdSimplex ℝ A) (he : η ∈ Set.Ioc (0:ℝ) 1) (hg : γ ∈ Set.Ioc (0:ℝ) 1)
    (mom : ∀ f : A → ℝ, ∑ o, w o * loss o * f (arm o) = ∑ i, p i * m i * f i) :
    ∑ o, w o * exp (γ/3 * (charge η γ p u (arm o) (loss o) - ∑ i, u i * m i)) ≤
      exp (γ/3 * (Fintype.card A * γ + η * √(Fintype.card A : ℝ))) := by
  obtain ⟨f,each,bound⟩ := charge_linear hp pos hm hu he hg
  have calc_mom : ∑ o, w o * exp (γ/3 * charge η γ p u (arm o) (loss o)) ≤
      1 + γ/3 * ((∑ i, u i * m i) + (Fintype.card A * γ + η * √(Fintype.card A : ℝ))) := by
    calc
      _ ≤ ∑ o, w o * (1 + loss o * f (arm o)) := sum_le_sum fun o _ =>
        mul_le_mul_of_nonneg_left (each _ _ (hl o)) (hw.1 o)
      _ = 1 + ∑ i, p i * m i * f i := by simp only [mul_add,mul_one,← mul_assoc,sum_add_distrib,hw.2,mom f]
      _ ≤ _ := add_le_add_right bound _
  simp only [mul_sub (γ/3),exp_sub,← mul_assoc (w _),div_eq_mul_inv _ (exp _),← sum_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _),← exp_add]
  refine calc_mom.trans (le_trans ?_ (add_one_le_exp _)); exact le_of_eq (by ring)

/-- Backwards induction integrates an exponential under an adaptive finite law.
The endpoint may be any bounded-above payoff dominated by the exponential. -/
theorem tree_exp {w : List Ω → Ω → ℝ} {g : List Ω → Ω → ℝ} {f : List Ω → ℝ} {a b c : ℝ}
    (hw : ∀ h o, 0 ≤ w h o) (step : ∀ h, ∑ o, w h o * exp (a * g h o) ≤ exp (a*b))
    (last : ∀ h, f h ≤ exp (a * (total g h - c))) (n : ℕ) (h : List Ω) :
    tree w f n h ≤ exp (a * (total g h + n*b - c)) := by
  induction n generalizing h with
  | zero => simpa [tree] using last h
  | succ n ih =>
    let x := exp (a * (total g h + n*b - c))
    rw [tree]
    calc
      _ ≤ ∑ o, w h o * (exp (a * g h o) * x) := by
        refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ((ih _).trans_eq ?_) (hw _ _)
        unfold x; rw [← exp_add,total]; congr 1; ring
      _ = (∑ o, w h o * exp (a * g h o)) * x := by simp only [sum_mul,mul_assoc]
      _ ≤ exp (a*b) * x := mul_le_mul_of_nonneg_right (step h) (exp_pos _).le
      _ = _ := by unfold x; rw [← exp_add]; congr 1; push_cast; ring

#print axioms charge_mgf
#print axioms tree_exp
end
end TransportGame
