import TargetReports.Knot

/-! # A finite atlas of ordered cuts

Each cut sees a prefix of the components. With one more component than
cuts their masses are fixed. With two more components, split the first
band into two laws with distinct means. -/

noncomputable section
open Module MeasureTheory
open scoped Classical
namespace ConvexReports.Targets.Cuts
variable {n : ℕ}

def cdf (p : Vector (Fin n)) (j : Fin n) := ∑ i, if i ≤ j then p i else 0

theorem zero (p : Vector (Fin (n+1))) : cdf p 0 = p 0 := by simp [cdf]

theorem last (p : Law (Fin (n+1))) : cdf p.val (Fin.last n) = 1 := by
  simpa [cdf,Fin.le_last] using p.property.2

theorem step (p : Vector (Fin (n+1))) (j : Fin n) :
    cdf p j.succ = cdf p j.castSucc + p j.succ := by
  have he (i : Fin (n+1)) : (if i ≤ j.succ then p i else 0) =
      (if i ≤ j.castSucc then p i else 0) + (if i = j.succ then p i else 0) := by
    have h1 : j.castSucc.val = j.val := rfl
    have h2 : j.succ.val = j.val+1 := rfl
    split_ifs <;> first | omega | simp
  simp [cdf,he,Finset.sum_add_distrib]

theorem construct {u : Vector (Fin n)} (h₁ : StrictMono u) (h₂ : ∀ j, 0 < u j) (h₃ : ∀ j, u j < 1) :
    ∃ p : Law (Fin (n+1)), (∀ i, 0 < p.val i) ∧ ∀ j, cdf p.val j.castSucc = u j := by
  let v : Vector (Fin (n+1)) := Fin.snoc u 1
  have hv : StrictMono v := by
    intro a b h
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact (lt_irrefl _ h).elim
      | cast i => simpa [v] using h₃ i
    | cast j =>
      induction a using Fin.lastCases with
      | last => exact (not_lt.mpr (Fin.le_last _) h).elim
      | cast i => simpa [v] using h₁ (show i < j from h)
  have hv₀ (i) : 0 < v i := by
    induction i using Fin.lastCases with
    | last => simp [v]
    | cast j => simpa [v] using h₂ j
  let P : Vector (Fin (n+1)) := Fin.cons (v 0) fun i => v i.succ - v i.castSucc
  have hp (i) : 0 < P i := by
    induction i using Fin.cases with
    | zero => exact hv₀ _
    | succ j => simpa [P] using sub_pos.mpr (hv (Fin.castSucc_lt_succ (i := j)))
  have hc (i) : cdf P i = v i := by
    induction i using Fin.induction with
    | zero => rw [zero]; rfl
    | succ j ih => rw [step,ih]; simp [P]
  have ht : ∑ i, P i = 1 := by simpa [cdf,Fin.le_last,v] using hc (Fin.last n)
  exact ⟨⟨P,fun i => (hp i).le,ht⟩,hp,fun i => by simpa [v] using hc i.castSucc⟩

theorem identify {p u : Law (Fin (n+1))} (h : ∀ j : Fin n, cdf u.val j.castSucc = cdf p.val j.castSucc) :
    u = p := by
  have hh (j) : cdf u.val j = cdf p.val j := by
    induction j using Fin.lastCases with
    | last => rw [last,last]
    | cast j => exact h j
  ext i
  induction i using Fin.cases with
  | zero => simpa [zero] using hh 0
  | succ j => simpa [step,h j] using hh j.succ

theorem split {p u : Law (Fin (n+2))} {r : Vector (Fin (n+2))}
    (hr : r 0 ≠ r (Fin.succ 0)) (h : ∀ j : Fin n,
      cdf u.val j.succ.castSucc = cdf p.val j.succ.castSucc)
    (he : (∑ i, u.val i * r i) = ∑ i, p.val i * r i) : u = p := by
  have hh (j : Fin (n+1)) : cdf u.val j.succ = cdf p.val j.succ := by
    induction j using Fin.lastCases with
    | last => rw [Fin.succ_last,last,last]
    | cast j => simpa [Fin.castSucc_succ] using h j
  have hu (i : Fin n) : u.val i.succ.succ = p.val i.succ.succ := by
    have hj := hh i.succ
    rw [step,step,h i] at hj
    exact add_left_cancel hj
  have hs := hh 0
  rw [step,step,Fin.castSucc_zero,zero,zero] at hs
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => p.val i * r i),
    Fin.sum_univ_succ (fun i => p.val i.succ * r i.succ)] at he
  simp_rw [hu] at he
  have he₀ : u.val 0 = p.val 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hr)
    linarith [congrArg (· * r (Fin.succ 0)) hs]
  apply identify
  intro i
  induction i using Fin.cases with
  | zero => simp [zero,he₀]
  | succ j => exact h j

/-- Each component lives strictly on the prescribed side of each cut. -/
def Separates (M : Experiment (Fin n)) (j : Fin n) (x : ℝ) :=
  ∀ i, ∀ᵐ y ∂M.law i, (i ≤ j → y < x) ∧ (j < i → x < y)

namespace Separates
variable {M : Experiment (Fin n)} {j : Fin n} {x : ℝ}

theorem ne (h : Separates M j x) (i) : ∀ᵐ y ∂M.law i, y ≠ x := by
  filter_upwards [h i] with y hy
  exact (le_or_gt i j).elim (fun e => (hy.1 e).ne) (fun e => (hy.2 e).ne')

theorem mass (h : Separates M j x) (p : Law (Fin n)) : Knot.mass (M.mix p) x = cdf p.val j := by
  rw [M.mass]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Knot.mass,← integral_indicator_one measurableSet_Iio]
  have eq : (Set.Iio x).indicator (1 : ℝ → ℝ) =ᵐ[M.law i] fun _ => if i ≤ j then 1 else 0 := by
    filter_upwards [h i] with y hy
    rcases le_or_gt i j with he|he
    · simp [he,hy.1 he]
    simp [not_le.mpr he,not_lt.mpr (hy.2 he).le]
  rw [integral_congr_ae eq]; simp

theorem below (h : Separates M j x) {i : Fin n} (hi : i ≤ j) (a : ℝ) :
    Shortfall.pin a (M.law i) x = a⁻¹ * (x - ∫ y, y ∂M.law i) - x := by
  have eq : (fun y => Shortfall.hinge a y (x,1)) =ᵐ[M.law i] fun y => a⁻¹ * (x-y) - x := by
    filter_upwards [h i] with y hy
    simp [Shortfall.hinge,max_eq_left (sub_nonneg.mpr (hy.1 hi).le)]
  unfold Shortfall.pin Shortfall.base
  have ih : Integrable (fun y => x-y) (M.law i) := (integrable_const _).sub (M.moment i)
  rw [integral_congr_ae eq,integral_sub (ih.const_mul _)
    (integrable_const x),integral_const_mul,integral_sub (integrable_const x) (M.moment i)]
  simp

end Separates
end ConvexReports.Targets.Cuts
