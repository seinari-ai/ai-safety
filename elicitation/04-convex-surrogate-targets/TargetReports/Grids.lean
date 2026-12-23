import TargetReports.Gate
import TargetReports.Scalar

/-! # A quantile grid with a learned test at every point

A label of mass at least τ captures one grid point whenever (m+1)τ > 1.
The mass estimate there is exact. Every other estimate is a lower bound.
The optimal coordinate count follows from the chord obstruction on a face. -/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Targets.Gate

variable {Y : Type*} [Fintype Y] {e : Y → ℝ} {D j c δ τ : ℝ} {p : Law Y} {m : ℕ}

def left (p : Law Y) (e : Y → ℝ) (i : Y) := ∑ y, if e y < e i then p.val y else 0

theorem left_bounds (p : Law Y) (e : Y → ℝ) (i : Y) :
    0 ≤ left p e i ∧ left p e i + p.val i ≤ 1 := by
  refine ⟨sum_nonneg fun y _ => ite_nonneg (p.property.1 _) le_rfl,?_⟩
  have h (y) : (if e y < e i then p.val y else 0) + (if y = i then p.val y else 0) ≤ p.val y := by
    by_cases hy : y=i
    · simp [hy]
    simp only [if_neg hy,add_zero]; split
    · exact le_rfl
    exact p.property.1 _
  simpa only [left,sum_add_distrib,Fintype.sum_ite_eq',p.property.2] using
    sum_le_sum (s := univ) (fun y _ => h y)

/-- For a candidate location i, use both one-sided slopes of its pinball
risk. The auxiliary maximum can gain at most the location error. -/
theorem pin_bound (hD : 0 ≤ D) (hc : 0 ≤ c) (p : Law Y) (e : Y → ℝ) (i : Y) (x h j : ℝ) :
    let d := x-e i
    c*((D*left p e i - j)*d + D*p.val i*max d 0) - |d| ≤
      risk (loss e D j c) p.val (x,h) - risk (loss e D j c) p.val (e i,h) := by
  let d := x-e i
  have base (a) : (if e a < e i then d else 0) + (if a = i then max d 0 else 0) ≤
      max (x-e a) 0 - max (e i-e a) 0 := by
    by_cases ha : a = i
    · simp [ha,d]
    rw [if_neg ha,add_zero]
    split
    · next ht =>
      rw [max_eq_left (sub_nonneg.mpr ht.le)]
      unfold d; linarith [le_max_left (x-e a) (0 : ℝ)]
    · next ht => rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt ht)),sub_zero]; exact le_max_right _ _
  have hm (a) : max |e i-e a| h ≤ max |x-e a| h + |d| := by
    have hh := abs_sub_le (e i) x (e a)
    rw [abs_sub_comm (e i) x] at hh
    unfold d
    exact max_le (by linarith [le_max_left |x-e a| h])
      (by linarith [le_max_right |x-e a| h,abs_nonneg (x-e i)])
  let f := loss e D j c
  have bound (a) : c*((D*(if e a < e i then p.val a else 0) - j*p.val a)*d +
      D*(if a=i then p.val a else 0)*max d 0) - p.val a*|d| ≤
      p.val a*f a (x,h) - p.val a*f a (e i,h) := by
    have hb := mul_le_mul_of_nonneg_left (base a)
      (mul_nonneg (p.property.1 a) (mul_nonneg hc hD))
    have hw := mul_le_mul_of_nonneg_left (hm a) (p.property.1 a)
    simp only [f,loss,cost,pin]
    split_ifs at hb ⊢ <;> simp only [d] at hb hw ⊢ <;> linarith
  have hs := sum_le_sum (s := univ) (fun a _ => bound a)
  simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,Fintype.sum_ite_eq',
    p.property.2,mul_one,one_mul] at hs
  exact hs

/-- If the quantile is δ inside the atom, `cδ>1` makes the minimizer
coincide exactly with the code. -/
theorem hit (he : Probe.Spaced e) (hD : 0 ≤ D) (hc : 0 ≤ c) (hd : 1 < c*δ)
    (i : Y) (hl : D*left p e i + δ ≤ j) (hr : j + δ ≤ D*(left p e i+p.val i))
    {z : Pair} (hb : Best (loss e D j c) p.val z) : estimate (e i) z = p.val i := by
  obtain ⟨x,h⟩ := z
  have hq := (pin_bound hD hc p e i x h j).trans (sub_nonpos.mpr (hb (e i,h)))
  have hx : x = e i := by
    by_contra hn
    have hk : δ * |x-e i| ≤ (D*left p e i-j)*(x-e i) + D*p.val i*max (x-e i) 0 := by
      rcases le_total 0 (x-e i) with hle|hle
      · rw [abs_of_nonneg hle,max_eq_left hle]
        linarith [mul_le_mul_of_nonneg_right hr hle]
      rw [abs_of_nonpos hle,max_eq_right hle]
      linarith [mul_le_mul_of_nonpos_right hl hle]
    linarith [mul_le_mul_of_nonneg_left hk hc,mul_lt_mul_of_pos_right hd
      (abs_pos.mpr (sub_ne_zero.mpr hn))]
  subst x
  have hh := fit he i (by simp : |e i-e i| ≤ 1) (.inr rfl) hb
  simp only [estimate,hh,max_eq_left (sub_nonneg.mpr (prob p i)),sub_self,abs_zero]
  ring

/-- The point is chosen in the trimmed probability interval. This is where
the strict cost condition is used. -/
theorem grid {a b : ℝ} (ha : 0 ≤ a) (hb : a+b ≤ 1) (hb' : τ ≤ b)
    (h : 1 < (m+1:ℝ)*τ) :
    let N := (m+1:ℝ)
    let w := (N*τ-1)/2
    ∃ r : Fin m, N*a+w ≤ (r.val:ℝ)+1 ∧ (r.val:ℝ)+1+w ≤ N*(a+b) := by
  intro n w
  have hn : 0 < n := by unfold n; positivity
  have hw : 0 < w := half_pos (sub_pos.mpr h)
  let t := n*a+w
  have ht := add_pos_of_nonneg_of_pos (mul_nonneg hn.le ha) hw
  have hc : t+1+w ≤ n*(a+b) := by unfold t w; linarith [mul_le_mul_of_nonneg_left hb' hn.le]
  have hl : t ≤ (m:ℝ) := by
    have hg : n*(a+b) ≤ n := by simpa using mul_le_mul_of_nonneg_left hb hn.le
    linarith [show n=(m:ℝ)+1 by rfl]
  have h₁ : 0 < ⌈t⌉₊ := Nat.ceil_pos.mpr ht
  have h₂ : ⌈t⌉₊ ≤ m := Nat.ceil_le.mpr hl
  let r : Fin m := ⟨⌈t⌉₊-1,by omega⟩
  have hr : (r.val:ℝ)+1 = ⌈t⌉₊ := by exact_mod_cast (show r.val+1=⌈t⌉₊ by unfold r; simp; omega)
  rw [show n*a+w=t from rfl]
  exact ⟨r,by rw [hr]; exact Nat.le_ceil _,by rw [hr]; linarith [Nat.ceil_lt_add_one ht.le]⟩

def readout (e : Y → ℝ) (τ : ℝ) (z : Fin m → Pair) : Option (Fin m × Y) → ℝ
  | none => τ
  | some (j,i) => estimate (e i) (z j)

def gates (e : Y → ℝ) (m : ℕ) (c : ℝ) (j : Fin m) := loss e (m+1) (j.val+1) c

theorem wins (he : Probe.Spaced e) (h : 1 < (m+1:ℝ)*τ) (hc : 0 ≤ c)
    (hc' : 1 < c*(((m+1:ℝ)*τ-1)/2)) {z : Fin m → Pair}
    (hb : Best (bundle (gates e m c)) p.val z)
    (a : Option (Fin m × Y)) (ha : a ∈ winners (readout e τ z)) :
    a.map Prod.snd ∈ Reject.goal τ p := by
  have hD : 0 ≤ (m+1:ℝ) := by positivity
  have hu : readout e τ z a ≤ Reject.score τ p.val (a.map Prod.snd) := by
    rcases a with _ | ⟨j,i⟩
    · exact le_rfl
    exact under he (bundle_best hb j) i
  have ht : τ ≤ readout e τ z a := ha none
  intro b; apply le_trans _ hu
  cases b with
  | none => exact ht
  | some i =>
    change p.val i ≤ _
    rcases le_total (p.val i) τ with hle|hge
    · exact hle.trans ht
    obtain ⟨hl,hr⟩ := left_bounds p e i
    obtain ⟨r,hl',hr'⟩ := grid hl hr hge h
    exact (hit he hD hc hc' i hl' hr' (bundle_best hb r)).symm.trans_le (ha (some (r,i)))

/-- An upper bound for each grid size, with no dependence on alphabet size. -/
theorem upper (h : 1 < (m+1:ℝ)*τ) :
    BothVia obs (Reject.goal (Y := Y) τ) (Coord (2*m)) := by
  let w := ((m+1:ℝ)*τ-1)/2
  have hw : 0 < w := half_pos (sub_pos.mpr h)
  let c := 2/w
  have hc : 0 ≤ c := (div_pos two_pos hw).le
  have hc' : 1 < c*w := by rw [show c*w=2 from div_mul_cancel₀ _ hw.ne']; norm_num
  let e := Probe.code (Y := Y)
  let L := gates e m c
  have hD : 0 ≤ (m+1:ℝ) := by positivity
  have hh (p : Law Y) (j : Fin m) (z : Pair) :
      0 ≤ risk (L j) p.val z ∧ ‖z‖ ≤ risk (L j) p.val z + bound p e :=
    bounded p e (show 0 ≤ (j.val:ℝ)+1 by positivity) (by exact_mod_cast Nat.add_le_add_right j.isLt.le 1) hc z
  have he : finrank ℝ (Coord (2*m)) = finrank ℝ (Fin m → Pair) := by
    simp [Pair,finrank_pi_fintype,finrank_prod,mul_comm]
  apply transport _ (LinearEquiv.ofFinrankEq _ _ he)
  refine compact_scores (L := bundle L) (bundle_convex fun j i => convex hD hc _ _)
    (fun p => ?_) (readout e τ) (fun a => ?_) (Option.map Prod.snd)
    (fun _ _ hb => wins Probe.spaced h hc hc' hb)
  · refine ⟨risk (bundle L) p.val 0 + 1 + bound p e,fun z hz => ?_⟩
    have hb : 0 ≤ bound p e := sum_nonneg fun i _ => mul_nonneg (p.property.1 _) (by positivity)
    exact (bundle_bound (fun j u => (hh p j u).1) _ hb (fun j u => (hh p j u).2) z).trans
      (add_le_add_left hz _)
  rcases a with _ | ⟨j,i⟩
  · exact continuous_const
  exact (continuous_estimate _).comp (continuous_apply j)

/-- Full phase strips for the rejection dimension. -/
theorem sharp (hm : 2*m+1 ≤ Fintype.card Y) (hl : 1 < (m+1:ℝ)*τ)
    (hr : τ*(2*m+1:ℝ) < 2) : Exact obs (Reject.goal (Y := Y) τ) (2*m) := by
  refine ⟨upper hl,fun k h => ?_⟩
  have ht := Reject.lower (by omega) hm (by push_cast; exact hr) h
  simpa [dim_coord] using ht

/-- Below half cost, recover the exact two-dimensional result with a
quadratic gate and arbitrary nonempty convex domains in the converse. -/
theorem cheap (hy : 3 ≤ Fintype.card Y) (hτ : 1/2 < τ) (hτ' : τ < 1) :
    Exact obs (Reject.goal (Y := Y) τ) 2 := by
  refine ⟨upper (m := 1) (by push_cast; linarith),fun k h => ?_⟩
  simpa [dim_coord] using Reject.two_le hτ' hy h

end ConvexReports.Targets.Gate
