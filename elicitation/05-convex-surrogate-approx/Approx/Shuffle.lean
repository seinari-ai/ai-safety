import Approx.Exchange
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Isolating a rectangle by exchanging two equal-size batches

Average over shuffles of the first pair of batches and of the middle.
The cross-end coefficient vanishes. The within-block off-diagonal
coefficient costs at most twice the coefficient with the middle removed.
-/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace ConvexReports.Approx.Arrange
open Ball

variable {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    {U : Mat X} {D : ℝ} {k l : ℕ}

theorem avg_abs [Nonempty A] {f : A → ℝ} (h : ∀ i, |f i| ≤ D) : |𝔼 i, f i| ≤ D :=
  abs_le.mpr ⟨le_expect univ_nonempty fun i _ => (abs_le.mp (h i)).1,
    expect_le univ_nonempty fun i _ => (abs_le.mp (h i)).2⟩

theorem uniform [DecidableEq A] (f : A → ℝ) (i : A) : (𝔼 p : Equiv.Perm A, f (p i)) = 𝔼 j, f j := by
  have : Nonempty A := ⟨i⟩
  have he (j : A) : (𝔼 p : Equiv.Perm A, f (p i)) = 𝔼 p : Equiv.Perm A, f (p j) := by
    refine Fintype.expect_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun p => ?_
    change f (p i) = f (p (Equiv.swap i j j)); rw [Equiv.swap_apply_right]
  rw [← Fintype.expect_const (ι := A) (𝔼 p : Equiv.Perm A, f (p i))]
  conv_lhs => enter [2,j]; rw [he j]
  rw [expect_comm]
  simp_rw [show ∀ p : Equiv.Perm A, (𝔼 j, f (p j)) = 𝔼 j, f j from
    fun p => Fintype.expect_equiv p _ _ (fun _ => rfl),Fintype.expect_const]

theorem distinct [DecidableEq A] (f : A → A → ℝ) {i j r s : A} (h : i ≠ j) (h' : r ≠ s) :
    (𝔼 p : Equiv.Perm A, f (p i) (p j)) = 𝔼 p : Equiv.Perm A, f (p r) (p s) := by
  let pair (a b : A) (hab : a ≠ b) : Bool ↪ A := ⟨fun u => if u then a else b,by
    rintro (_|_) (_|_) <;> simp [hab,Ne.symm hab]⟩
  obtain ⟨q,hq⟩ := extend (pair r s h') (pair i j h)
  have hr : q r = i := hq true
  have hs : q s = j := hq false
  refine Fintype.expect_equiv (Equiv.mulRight q) _ _ fun p => ?_
  change _ = f (p (q r)) (p (q s)); rw [hr,hs]

theorem avg_weight (k : ℕ) : (∑ i : Fin k, w i.val) = (harmonic k:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range w, harmonic]
  simp [w,one_div]

def middle (k l : ℕ) := (𝔼 j : Fin l, w (k+j.val)) - 𝔼 i : Fin k, w (k+l+i.val)

def batch (k t : ℕ) (i j : Fin k) := 𝔼 p : Equiv.Perm (Fin k), gain (k+t) (max (p i).val (p j).val)

def inside (V : Mat (Fin k)) (t : ℕ) := ∑ i, ∑ j, V i j * batch k t i j

def submat (U : Mat X) (a c : Fin k ↪ X) : Mat (Fin k) := fun i j => U (a i) (a j) - U (c i) (c j)

def contrast (U : Mat X) (a c : A ↪ X) (b : B ↪ X) := ∑ i, ∑ j, (U (a i) (b j) - U (c i) (b j))

theorem shuffle (a c : Fin k ↪ X) (b : Fin l ↪ X)
    (hac : ∀ i j, a i ≠ c j) (hab : ∀ i j, a i ≠ b j) (hcb : ∀ i j, c i ≠ b j)
    (ht : twin U) (h : spread U D) :
    |inside (submat U a c) l + 2 * contrast U a c b * middle k l| ≤ D := by
  have he := avg_abs fun p => avg_abs fun q => exchange a c b hac hab hcb p q ht h
  have hi (i : Fin k) : (𝔼 p : Equiv.Perm (Fin k), w (k+l+(p i).val)) =
      𝔼 j : Fin k, w (k+l+j.val) := uniform (fun j : Fin k => w (k+l+j.val)) i
  have hj (j : Fin l) : (𝔼 q : Equiv.Perm (Fin l), w (k+(q j).val)) =
      𝔼 i : Fin l, w (k+i.val) := uniform (fun i : Fin l => w (k+i.val)) j
  simp only [expect_add_distrib,expect_sum_comm,← mul_expect,expect_sub_distrib,
    Fintype.expect_const,hi,hj,sub_self,mul_zero,sum_const_zero,add_zero] at he
  simpa only [inside,submat,contrast,middle,batch,mul_assoc,sum_mul] using he

theorem gain_le (i : ℕ) (hi : i < k) :
    0 ≤ gain (k+l) i ∧ gain (k+l) i ≤ 2 * gain k i := by
  have h₁ : w (k+l+i) ≤ w i := by unfold w; gcongr; omega
  have h₂ : 2*w (k+i) ≤ w i := by
    have he : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
    unfold w; push_cast; field_simp; linarith
  have h₃ : 0 ≤ w (k+l+i) := by unfold w; positivity
  unfold gain; constructor <;> linarith

theorem normalized (k l : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 2 ∧ ∀ i j, i ≠ j → batch k l i j = c * batch k 0 i j := by
  by_cases hh : ∃ i j : Fin k, i ≠ j
  · obtain ⟨i,j,hij⟩ := hh
    have h (t : ℕ) (r s : Fin k) (hrs : r ≠ s) : batch k t r s = batch k t i j :=
      distinct (fun (u v : Fin k) => gain (k+t) (max u.val v.val)) hrs hij
    have hb (p : Equiv.Perm (Fin k)) := gain_le (l := l) _
      (max_lt (p i).isLt (p j).isLt)
    have hp : 0 ≤ batch k l i j := le_expect univ_nonempty fun p _ => (hb p).1
    have hc : batch k l i j ≤ 2 * batch k 0 i j := by
      rw [batch,batch,Nat.add_zero,mul_expect]; exact expect_le_expect fun p _ => (hb p).2
    have hz : 0 ≤ batch k 0 i j := by linarith
    by_cases he : batch k 0 i j = 0
    · refine ⟨0,le_rfl,by norm_num,fun r s hrs => ?_⟩
      rw [h _ _ _ hrs,h 0 _ _ hrs]; linarith
    refine ⟨_,div_nonneg hp hz,(div_le_iff₀ (hz.lt_of_ne (Ne.symm he))).mpr hc,fun r s hrs => ?_⟩
    rw [h _ _ _ hrs,h 0 _ _ hrs,div_mul_cancel₀ _ he]
  exact ⟨0,le_rfl,by norm_num,fun i j hij => (hh ⟨i,j,hij⟩).elim⟩

end ConvexReports.Approx.Arrange
