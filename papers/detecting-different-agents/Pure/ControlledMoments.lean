import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Split a finite difference at an arbitrary positive index.  Its two
normalized halves are signed spectra with the desired first unequal moment. -/
namespace Controlled.Sharp
open Finset

structure Spectrum (d : ℕ) where
  c : Fin d → ℚ
  pole : Fin d → ℚ
  total : ∑ i, c i = 1

def Spectrum.moment {d} (a : Spectrum d) (k : ℕ) := ∑ i, a.c i * a.pole i ^ k

def weight (L j : ℕ) : ℚ := (-1)^j * L.choose j

theorem alternating {L k : ℕ} (h : k ≤ L) :
    ∑ j ∈ range (L+1), weight L j * (j : ℚ)^k =
    if k = L then (-1 : ℚ)^L * L.factorial else 0 := by
  have top := fwdDiff_iter_eq_sum_shift (1 : ℚ) (fun x => x ^ k) L 0
  simp only [zero_add,nsmul_eq_mul,mul_one,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one,Int.cast_natCast] at top
  have eq : ∑ j ∈ range (L+1), weight L j * (j : ℚ)^k =
      (-1 : ℚ)^L * ((fwdDiff 1)^[L] (fun x : ℚ => x ^ k) 0) := by
    rw [top,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have e : (-1 : ℚ)^L * (-1 : ℚ)^(L-j) = (-1 : ℚ)^j := by
      rw [← pow_add,show L+(L-j) = j+2*(L-j) by have := mem_range.mp hj; omega,pow_add,pow_mul]
      norm_num
    unfold weight; rw [← e]; ring
  rw [eq]
  split
  · subst k; simp [fwdDiff_iter_eq_factorial]
  · simp [fwdDiff_iter_pow_eq_zero_of_lt (show k < L by omega)]

private theorem partial_ne {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∑ j ∈ range n, weight (n + m - 1) j ≠ 0 := by
  obtain _|n := n
  · omega
  obtain _|m := m
  · omega
  have eq := Int.alternating_sum_range_choose_eq_choose (m := n) (n := n+m)
  have e : ∑ j ∈ range (n+1), weight (n+m+1) j = (-1 : ℚ)^n * (n+m).choose n := by
    unfold weight; exact_mod_cast eq
  rw [show n.succ + m.succ - 1 = n + m + 1 by omega,e]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (Nat.choose_pos (by omega : n ≤ n+m)).ne')

theorem spectra {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ a : Spectrum n, ∃ b : Spectrum m,
      (∀ k, k < n + m - 1 → a.moment k = b.moment k) ∧
       a.moment (n+m-1) ≠ b.moment (n+m-1) := by
  let L := n+m-1
  let w := weight L
  let z := ∑ j ∈ range n, w j
  have nz : z ≠ 0 := partial_ne hn hm
  have split (k) (hk : k ≤ L) :
      (∑ i : Fin n, w i.val * (i.val : ℚ)^k) + (∑ j : Fin m, w (n+j.val) * ((n+j.val : ℕ) : ℚ)^k) =
      if k = L then (-1 : ℚ)^L * L.factorial else 0 := by
    have e := alternating hk
    rw [show L+1 = n+m by unfold L; omega,sum_range_add] at e
    rw [← Fin.sum_univ_eq_sum_range _ n,← Fin.sum_univ_eq_sum_range _ m] at e
    exact e
  have left : ∑ i : Fin n, w i.val = z := Fin.sum_univ_eq_sum_range _ n
  have right : ∑ i : Fin m, w (n+i.val) = -z := by
    have e := split 0 (Nat.zero_le _)
    simp only [pow_zero,mul_one,if_neg (show 0 ≠ L by unfold L; omega),left] at e
    exact eq_neg_of_add_eq_zero_right e
  let a : Spectrum n := ⟨fun i => w i.val / z,fun i => i.val,by simp only [div_eq_mul_inv]; rw [← sum_mul,left,mul_inv_cancel₀ nz]⟩
  let b : Spectrum m := ⟨fun i => -w (n+i.val) / z,fun i => ((n+i.val : ℕ) : ℚ),by
    simp only [div_eq_mul_inv]; rw [← sum_mul,sum_neg_distrib,right,neg_neg,mul_inv_cancel₀ nz]⟩
  have gap (k) (hk : k ≤ L) : (a.moment k - b.moment k) * z =
      if k = L then (-1 : ℚ)^L * L.factorial else 0 := by
    simp only [Spectrum.moment,a,b,sub_mul,sum_mul]
    rw [← split k hk,sub_eq_add_neg,← sum_neg_distrib]
    congr 1 <;> apply sum_congr rfl <;> intros <;> field_simp
  refine ⟨a,b,fun k hk => ?_,fun e => ?_⟩
  · have g := gap k hk.le
    rw [if_neg (show k ≠ L from hk.ne)] at g
    exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_right nz)
  · have g := gap L le_rfl
    rw [if_pos rfl,show a.moment L = b.moment L from e,sub_self,zero_mul] at g
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (Nat.factorial_pos L).ne') g.symm

#print axioms spectra
end Controlled.Sharp
