import Approx.Overlap

/-! # The slope of the best interval at each height

All other labels have fixed signs when the interval meets a chosen label.
These signs give a global supporting bound. Either endpoint then realizes
its minimum, if the chosen label straddles the target quantile.
-/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx.Relative
open Targets Gate

variable {m : ℕ} {Y : Type*} [Fintype Y] {e : Y → ℝ} {p : Law Y}

def ray (e : Y → ℝ) (i a : Y) (x h : ℝ) :=
  (if e a < e i then x-e a else -(x-e a)) +
  if a=i then max |x-e i| h + (x-e i) else 0

def envelope (p : Law Y) (e : Y → ℝ) (i : Y) (j : J m) (x h : ℝ) :=
  ∑ a, p.val a * (ray e i a x h + (1-2*q j)*(x-e a) + (h-1)^2/2)

omit [Fintype Y] in
theorem below (e : Y → ℝ) (i a : Y) (x h : ℝ) : ray e i a x h ≤ max |x-e a| h := by
  by_cases ha : a = i
  · subst a; rw [ray,if_neg (lt_irrefl _),if_pos rfl]; linarith
  rw [ray,if_neg ha,add_zero]
  split
  · exact (le_abs_self _).trans (le_max_left _ _)
  exact (neg_le_abs _).trans (le_max_left _ _)

omit [Fintype Y] in
theorem tight (he : Probe.Spaced e) (i a : Y) {x h : ℝ} (hx : |x-e i| ≤ h) (hh : h ≤ 3) :
    max |x-e a| h = ray e i a x h := by
  by_cases ha : a = i
  · subst a; rw [ray,if_neg (lt_irrefl _),if_pos rfl]; linarith
  rw [ray,if_neg ha,add_zero]
  have h := he a i ha
  obtain ⟨hu,hv⟩ := abs_le.mp hx
  split
  · next hs =>
    rw [abs_of_nonpos (sub_nonpos.mpr hs.le)] at h
    rw [abs_of_nonneg (by linarith),max_eq_left (by linarith)]
  next hs =>
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hs))] at h
    rw [abs_of_nonpos (by linarith),max_eq_left (by linarith)]

theorem base (p : Law Y) (e : Y → ℝ) (i : Y) (j : J m) (x h : ℝ) :
    envelope p e i j x h = envelope p e i j (e i) 0 +
      (2*(left p e i-q j)+p.val i)*(x-e i) + p.val i * max |x-e i| h + ((h-1)^2-1)/2 := by
  let f (a) := 2*(if e a < e i then p.val a else 0)*(x-e i) -
    2*p.val a*q j*(x-e i) + (if a=i then p.val a * (x-e i + max |x-e i| h) else 0) +
    p.val a * (((h-1)^2-1)/2)
  have hh (a : Y) : p.val a * (ray e i a x h + (1-2*q j)*(x-e a) + (h-1)^2/2) =
      p.val a * (ray e i a (e i) 0 + (1-2*q j)*(e i-e a) + ((0:ℝ)-1)^2/2) + f a := by
    simp only [ray,f,sub_self,abs_zero,max_self]; split_ifs <;> ring
  rw [envelope,envelope]
  simp_rw [hh]
  simp only [f,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,Fintype.sum_ite_eq',
    p.property.2,left]
  ring

def line (p : Law Y) (e : Y → ℝ) (i : Y) (j : J m) (h : ℝ) :=
  envelope p e i j (e i) 0 + gap p e i j * h + ((h-1)^2-1)/2

theorem ends (he : Probe.Spaced e) (p : Law Y) (i : Y) (j : J m) {h : ℝ}
    (hl : 0 ≤ h) (hu : h ≤ 3) : ∃ x, risk (probes e j) p.val (x,h) = line p e i j h := by
  have ht (x : ℝ) (hx : |x-e i| = h) : risk (probes e j) p.val (x,h) = envelope p e i j x h := by
    simp only [risk,probes,cell,tight he i _ hx.le hu,envelope]
  rcases le_total (q j - left p e i) (left p e i + p.val i - q j) with hs|hs
  · refine ⟨e i-h,?_⟩
    have hx : |e i-h-e i| = h := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hl]
    rw [ht _ hx,base,hx,max_self,line,gap,min_eq_left hs]; ring
  refine ⟨e i+h,?_⟩
  have hx : |e i+h-e i| = h := by rw [add_sub_cancel_left,abs_of_nonneg hl]
  rw [ht _ hx,base,hx,max_self,line,gap,min_eq_right hs]; ring

/-- A positive slope forces the optimizing interval to meet the label. -/
theorem support (p : Law Y) (e : Y → ℝ) (i : Y) (j : J m) {x h : ℝ}
    :
    line p e i j h + gap p e i j * (max |x-e i| h-h) ≤ risk (probes e j) p.val (x,h) := by
  have hl : envelope p e i j x h ≤ risk (probes e j) p.val (x,h) := by
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (p.property.1 a)
    exact add_le_add_left (add_le_add_left (below e i a x h) _) _
  apply le_trans _ hl
  rw [base,line]
  have ha := min_le_left (q j - left p e i) (left p e i + p.val i - q j)
  have hb := min_le_right (q j - left p e i) (left p e i + p.val i - q j)
  let z := max |x-e i| h
  let s := 2*(left p e i-q j)+p.val i
  have ha' : gap p e i j ≤ p.val i - s := by unfold gap s; linarith
  have hb' : gap p e i j ≤ p.val i + s := by unfold gap s; linarith
  have hw : 0 ≤ z := (abs_nonneg _).trans (le_max_left _ _)
  have hc : gap p e i j * z ≤ s*(x-e i) + p.val i*z := by
    obtain ⟨hu,hv⟩ := abs_le.mp (show |x-e i| ≤ z from le_max_left _ _)
    rcases le_total 0 s with hs|hs
    · linarith [mul_le_mul_of_nonneg_right ha' hw,mul_le_mul_of_nonneg_left hu hs]
    linarith [mul_le_mul_of_nonneg_right hb' hw,mul_le_mul_of_nonpos_left hv hs]
  unfold z s at hc; linarith

end ConvexReports.Approx.Relative
