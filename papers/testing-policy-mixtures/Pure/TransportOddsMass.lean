import Pure.TransportOddsMix
import Pure.TransportExtract

/-! Repair atypically heavy latent panels before normalization. The total
heavy mass pays directly for the change in a bounded test. -/
namespace TransportGame.Pool.Odds
open Finset Real Tape
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {s t ε α : ℝ} {n h : ℕ}

def weight (t : ℝ) (x : Option Bool) := if x = none then t else 0

def load (t : ℝ) (u : I → Option Bool) := ∑ i, weight t (u i)

def fix (t : ℝ) (u : I → Option Bool) := if load t u ≤ 1/2 then u else fun _ : I => some false

theorem fixed (u : I → Option Bool) : load t (fix t u) ≤ 1/2 := by
  unfold fix; split
  · assumption
  · simp [load,weight]

variable (hs : 0 < s) (st : s ≤ t) (len : (Fintype.card I:ℝ)*s = 1) (he : 0 < ε) (le : ε ≤ 1/4)
include hs st len in
theorem total_mem {u : I → Option Bool} (ok : load t u ≤ 1/2) (b : Bool) :
    Tape.total (panel s t ε b u) ∈ Set.Icc (1:ℝ) (3/2) := by
  have low (i : I) : s ≤ panel s t ε b u i true + panel s t ε b u i false := by
    unfold panel; cases u i <;> simp only [bin,bias_sum] <;> linarith
  have hi (i : I) : panel s t ε b u i true + panel s t ε b u i false ≤ s + weight t (u i) := by
    unfold panel; cases u i <;> simp [bin,bias_sum,weight]; linarith
  have a := sum_le_sum (s := univ) (fun i _ => low i)
  have c := sum_le_sum (s := univ) (fun i _ => hi i)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,len] at a c
  unfold Tape.total; rw [sum_add_distrib]; unfold load at ok; constructor <;> linarith

include hs st len he in
theorem far {u : I → Option Bool} (ok : load t u ≤ 1/2) :
    ε ≤ Categorical.tv (norm (panel s t ε false u)) (norm (panel s t ε true u)) := by
  let p := panel s t ε false u; let q := panel s t ε true u
  have eq : Tape.total q = Tape.total p := by
    refine sum_congr rfl fun i _ => ?_; unfold q p panel; cases u i <;> simp only [bin,bias_sum]
  have z : Tape.total p ∈ Set.Icc (1:ℝ) (3/2) := total_mem hs st len ok false
  have hp : 0 < Tape.total p := by linarith [z.1]
  have step (i : I) : 6*ε*(s-weight t (u i)) ≤ |p i true-q i true| + |p i false-q i false| := by
    unfold p q panel
    rcases u i with _|(_|_) <;> simp [bin,weight,bias]
    · nlinarith
    all_goals
      have q := le_abs_self (s*(1+3*ε)/2-s*(1+-(3*ε))/2)
      rw [abs_sub_comm (s*(1+-(3*ε))/2) (s*(1+3*ε)/2)]
      linarith only [q]
  change ε ≤ Categorical.tv (norm p) (norm q)
  simp only [Categorical.tv,Tape.norm,eq,← sub_div,abs_div,abs_of_pos hp,Fintype.sum_prod_type,Fintype.sum_bool,
    ← add_div]
  simp only [div_eq_mul_inv,← sum_mul]
  have v := sum_le_sum (s := univ) fun i _ => step i
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,len] at v
  unfold load at ok
  rw [← div_eq_mul_inv,← div_eq_mul_inv,le_div_iff₀ (by norm_num),le_div_iff₀ hp]
  linarith only [v,mul_le_mul_of_nonneg_left ok he.le,mul_le_mul_of_nonneg_left z.2 he.le]

variable [DecidableEq I]

theorem expected_load (a : 0 < α) (b : α ≤ 1) :
    avg (joint (fun _ : I => prior α)) (load t) = Fintype.card I * (α*t) := by
  unfold load; rw [avg_sum]
  have e (i : I) := marginal (P := fun _ : I => prior α) (fun _ => prior_mem a b) i (weight t)
  simp only [e,sum_const,card_univ,nsmul_eq_mul]; simp [avg,weight,prior]

end
end TransportGame.Pool.Odds
