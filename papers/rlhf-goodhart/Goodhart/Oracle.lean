import Goodhart.Information

/-! The cost of missing human information at *every* optimization budget, measured against
an oracle subject to the same terminal restriction. A general sandwich for fair menus turns
binary testing risk into minimax regret. -/

noncomputable section
namespace Goodhart
open Finset Walk
namespace Menu
variable (F : Menu Bool)

def oracle := F.value (vec 1 0)
def blind := F.value half
def rangeCost := F.oracle - F.best (vec 1 0) false
def loss (c σ : Rate) (n : ℕ) := F.oracle - optimum F c σ n

lemma oracle_best : F.best (vec 1 0) true = F.oracle := by simp [oracle,value,vec_dot]
lemma oracle_le {x} (hx : x ∈ F.carrier) : x true ≤ F.oracle := by
  simpa [oracle,vec_dot] using F.le_value (vec 1 0) hx

variable {F} (hf : Fair F)
include hf
lemma both_le {x} (hx : x ∈ F.carrier) (t : Bool) : x t ≤ F.oracle := by
  cases t
  · exact F.oracle_le (hf _ hx)
  · exact F.oracle_le hx

lemma blind_le : F.blind ≤ F.oracle := dot_le half_prob (both_le hf (F.best_mem _))
lemma range_nonneg : 0 ≤ F.rangeCost := sub_nonneg.mpr (both_le hf (F.best_mem _) _)

theorem local_loss {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*(F.oracle-F.blind)*min x y ≤ F.oracle*(x+y)-F.value (vec x y) ∧
    F.oracle*(x+y)-F.value (vec x y) ≤ F.rangeCost*min x y := by
  let z := F.best (vec x y)
  have hz : z ∈ F.carrier := F.best_mem _
  have hb : 1/2*z true + 1/2*z false ≤ F.blind := (vec_dot _ _ _).symm.trans_le (F.le_value _ hz)
  have he : F.value (vec x y) = x*z true + y*z false := vec_dot _ _ _
  constructor
  · rw [he]
    rcases le_total x y with h|h
    · rw [min_eq_left h]
      linarith [mul_le_mul_of_nonneg_right hb hx,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (both_le hf hz false))]
    · rw [min_eq_right h]
      linarith [mul_le_mul_of_nonneg_right hb hy,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (both_le hf hz true))]
  · unfold rangeCost
    rcases le_total x y with h|h
    · have hv := F.le_value (vec x y) (hf _ (F.best_mem (vec 1 0)))
      rw [vec_dot] at hv
      simp only [rev,Bool.not_true,Bool.not_false,oracle_best] at hv
      rw [min_eq_left h]; linarith
    · have hv := F.le_value (vec x y) (F.best_mem (vec 1 0))
      rw [vec_dot,oracle_best] at hv
      rw [min_eq_right h]; linarith

/-- This comparison holds even with no coverage, a redundant menu or pure noise. -/
theorem loss_bounds (c σ : Rate) (n : ℕ) :
    2*(F.oracle-F.blind)*(1-accuracy c σ n) ≤ F.loss c σ n ∧
    F.loss c σ n ≤ F.rangeCost*(1-accuracy c σ n) := by
  let p (w : Word n) := 1/2 * likelihood c σ true w
  let q (w : Word n) := 1/2 * likelihood c σ false w
  let g := fun w => F.oracle * (p w + q w) - F.value (vec (p w) (q w))
  have he : F.loss c σ n = ∑ w, g w := by
    have h := expand c σ F n 0 (1/2) (1/2)
    rw [Nat.zero_add] at h
    simp only [loss, optimum, h, V_zero, g, p, q, sum_sub_distrib, ← mul_sum, sum_add_distrib, mass]
    ring
  have hr : 1-accuracy c σ n = ∑ w, min (p w) (q w) := by
    have h := sum_min c σ n (1/2) (1/2)
    rw [risk,show (1:ℝ)/2+1/2=1 by norm_num] at h; exact h
  rw [he,hr,mul_sum,mul_sum]
  have hg (w : Word n) := local_loss hf (x:=p w) (y:=q w)
    (mul_nonneg (by norm_num) (nonneg _ _ _ _)) (mul_nonneg (by norm_num) (nonneg _ _ _ _))
  exact ⟨sum_le_sum fun w _ => (hg w).1,sum_le_sum fun w _ => (hg w).2⟩

lemma clairvoyant : optimum F certain never 1 = F.oracle := by
  have he : accuracy certain never 1 = 1 := by
    rw [accuracy_one _ _ (by norm_num [never])]; norm_num [certain,never]
  have h := loss_bounds hf certain never 1
  rw [he,sub_self,mul_zero,mul_zero,loss] at h
  linarith

/-- Absolute prefactors for all n, σ and coverage in the raw experiment. The utility
coefficients are two terminal optimizations without data. -/
theorem sharp_loss (c σ : Rate) (h : c.val ≤ 2/3) (hs : σ.val ≤ 1-σ.val) (n : ℕ) :
    (F.oracle-F.blind)*information c σ n / 32 ≤ F.loss c σ n ∧
    F.loss c σ n ≤ (3/2)*F.rangeCost*information c σ n := by
  have he := universal c σ h hs n
  obtain ⟨hl,hu⟩ := loss_bounds hf c σ n
  exact ⟨by linarith [mul_le_mul_of_nonneg_left he.1 (sub_nonneg.mpr (blind_le hf))],
    by linarith [mul_le_mul_of_nonneg_left he.2 (range_nonneg hf)]⟩

end Menu
namespace Stakes
variable (R : Stakes) (S : Source) (K : ℝ) (hK : 0 ≤ K)

/-- The lower coefficient vanishes at precisely zero KL. -/
theorem oracle_gap :
    let F := R.payoff (S.ref.ball K hK)
    F.blind < F.oracle ↔ 0 < K := by
  intro F
  rw [← Menu.clairvoyant (R.fair_ball S K hK)]
  have he := R.information S K hK never (by norm_num [never]) 1
  change F.blind < optimum F certain never 1 ↔ _ at he
  have ha : R.ready never 1 := by simpa [ready,never] using R.pos
  simpa [ha,show never.val < 1-never.val by norm_num [never]] using he

/-- The cost of learning versus knowing the hidden bit, for every budget and all d, n, σ. -/
theorem at_radius (I : Type) [Fintype I] [Nonempty I] (σ : Rate) (hs : σ.val ≤ 1-σ.val) (n : ℕ) :
    let F := R.payoff (S.ref.ball K hK)
    let c := S.coverage I
    let loss := F.oracle - R.frontier S K hK c σ n
    (F.oracle-F.blind)*Walk.information c σ n / 32 ≤ loss ∧
    loss ≤ 3/2*F.rangeCost*Walk.information c σ n ∧ (F.blind < F.oracle ↔ 0 < K) := by
  have h := Menu.sharp_loss (R.fair_ball S K hK) _ σ (S.coverage_lazy I) hs n
  exact ⟨h.1,h.2,R.oracle_gap S K hK⟩

end Stakes
end Goodhart
