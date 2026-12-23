import Approx.Correction

/-!
# From a moment inequality to rigidity in mean absolute error

Choose an independent subspace for each approximation problem, allow
unbounded approximants, and require no regularity of the error. The proof
works for any integer half-moment r and any sign matrix.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx

variable {I Y : Type*} [Fintype I] [Fintype Y] {r : ℕ} {t M D : ℝ}
    {W : Submodule ℝ (Vector I)}

def moments (x : Y → Vector I) (r : ℕ) (M : ℝ) :=
  ∀ c : Vector I, (∑ y, (∑ i, c i * x y i)^(2*r)) ≤ (Fintype.card Y : ℝ) * (M * sq c)^r

namespace Correction

def adjust (p : Correction W t) (x : Vector I) (i : I) := ∑ j, p.C i j * x j

theorem point (p : Correction W t) {w x : Vector I} (hw : w ∈ W) (hx : ∀ i, |x i| = 1)
    (r : ℕ) : ∑ i, p.D i ≤ (Fintype.card I:ℝ)/2 + 2*∑ i, |x i - w i| +
      (Fintype.card I:ℝ) * 4^r * ∑ i, (p.adjust x i)^(2*r) := by
  by_cases he : ∀ i, |p.adjust x i| ≤ 1/2
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (sum_nonneg fun i _ => by
      rw [pow_mul]; positivity))
    have bound (i : I) : p.D i - w i * (p.D i * x i - p.adjust x i) ≤
        1/2 + 2 * |x i - w i| := by
      have hs : (x i)^2 = 1 := by rw [← sq_abs,hx,one_pow]
      have h₁ : |p.D i * x i - p.adjust x i| ≤ 2 := by
        apply (abs_sub _ _).trans
        rw [abs_mul,hx,abs_of_pos (p.range i).1]
        linarith [(p.range i).2,he i]
      have h₂ : x i * p.adjust x i ≤ 1/2 := by
        apply (le_abs_self _).trans
        rw [abs_mul,hx,one_mul]; exact he i
      have h₃ := (le_abs_self ((x i-w i)*(p.D i*x i-p.adjust x i))).trans
        ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)))
      linarith only [h₂,h₃,congrArg (p.D i * ·) hs]
    have h := sum_le_sum (s := univ) fun i _ => bound i
    unfold adjust at h
    rw [sum_sub_distrib,p.kills _ hw x,sub_zero,sum_add_distrib,sum_const,card_univ,
      nsmul_eq_mul,← mul_sum] at h
    linarith
  push Not at he
  obtain ⟨i,hi⟩ := he
  have h₀ : (1:ℝ) ≤ 4*(p.adjust x i)^2 := by nlinarith [sq_abs (p.adjust x i)]
  have h₁ : (1:ℝ) ≤ 4^r * ∑ j, (p.adjust x j)^(2*r) := by
    refine (one_le_pow₀ (n := r) h₀).trans ?_
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => (p.adjust x j)^(2*r))
      (fun j _ => by rw [pow_mul]; positivity) (mem_univ i)) (by positivity)
  have h₂ : ∑ i, p.D i ≤ (Fintype.card I:ℝ) := by
    simpa using sum_le_sum (s := univ) (fun i _ => (p.range i).2)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [mul_assoc]
  exact h₂.trans (le_mul_of_one_le_right (by positivity) h₁)

theorem total (p : Correction W t) (hM : 0 ≤ M) {x w : Y → Vector I}
    (hx : ∀ y i, |x y i| = 1) (hw : ∀ y, w y ∈ W) (h : moments x r M)
    (herr : ∀ i, (∑ y, |x y i - w y i|) ≤ (Fintype.card Y:ℝ)/16) :
    (Fintype.card Y:ℝ) * ∑ i, p.D i ≤ (Fintype.card Y:ℝ) * (Fintype.card I:ℝ) *
      (5/8 + (Fintype.card I:ℝ)*(4*M*t)^r) := by
  have ha : ∑ i, ∑ y, |x y i - w y i| ≤ (Fintype.card I:ℝ) * ((Fintype.card Y:ℝ)/16) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => herr i)
  have hm (i : I) : ∑ y, (p.adjust (x y) i)^(2*r) ≤ (Fintype.card Y:ℝ) * (M*t)^r :=
    (h (p.C i)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg hM (sq_nonneg' _)) (mul_le_mul_of_nonneg_left (p.cost i) hM) _) (by positivity))
  have hb := sum_le_sum (s := univ) fun i _ => hm i
  rw [sum_const,card_univ,nsmul_eq_mul] at hb
  have hs := sum_le_sum (s := univ) fun y _ => p.point (hw y) (hx y) r
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum,← mul_sum,sum_comm (f := fun y i => |x y i - w y i|),
    sum_comm (f := fun y i => (p.adjust (x y) i)^(2*r))] at hs
  apply hs.trans
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by norm_num)))
    (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq ?_
  rw [mul_assoc (4:ℝ) M t,mul_pow]; ring

end Correction

/-- Dimension barrier. Write `m = card I`; then `m^(1-1/r) ≤ 128·8^(1/r)·M·D`.
The statement uses integer powers throughout. -/
theorem rigidity [Nonempty Y] (hD : 0 < D) (hd : (finrank ℝ W:ℝ) ≤ D)
    (hM : 0 ≤ M) {x w : Y → Vector I} (hx : ∀ y i, |x y i| = 1) (hw : ∀ y, w y ∈ W)
    (h : moments x r M) (hr : 0 < r)
    (herr : ∀ i, (∑ y, |x y i - w y i|) ≤ (Fintype.card Y:ℝ)/16) :
    (Fintype.card I:ℝ)^r ≤ 8 * Fintype.card I * (128*M*D)^r := by
  let m : ℝ := Fintype.card I
  have hn : 0 < (Fintype.card Y:ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : 0 ≤ m := by unfold m; positivity
  rcases hm.eq_or_lt with hz|hm
  · change m^r ≤ 8*m*(128*M*D)^r
    rw [← hz,zero_pow hr.ne',mul_zero,zero_mul]
  let t := 32*D/m
  have ht : 0 < t := by unfold t; positivity
  let p := correct W ht
  have hh : 7/8*m ≤ ∑ i, p.D i := by
    have he := p.mass.trans (mul_le_mul_of_nonneg_left hd (by norm_num))
    change 32*D/m * (m-∑ i, p.D i) ≤ 4*D at he
    rw [div_mul_eq_mul_div,div_le_iff₀ hm] at he
    apply le_of_mul_le_mul_left _ hD
    linarith
  have he := p.total hM hx hw h herr
  rw [mul_assoc (Fintype.card Y:ℝ)] at he
  have h₁ : 1/4 ≤ m * (4*M*t)^r := by
    have h₂ := hh.trans (le_of_mul_le_mul_left he hn)
    change 7/8*m ≤ m * (5/8 + m * (4*M*t)^r) at h₂
    rw [mul_comm (7/8:ℝ)] at h₂
    linarith [le_of_mul_le_mul_left h₂ hm]
  have h₂ : 4*M*t = 128*M*D/m := by unfold t; ring
  rw [h₂,div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hm _)] at h₁
  change m^r ≤ 8*m*(128*M*D)^r
  linarith [show 0 ≤ m^r by positivity]

end ConvexReports.Approx
