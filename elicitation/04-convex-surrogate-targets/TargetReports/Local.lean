import TargetReports.Grids
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # A quantile probe with exact mass recovery arbitrarily close to a cut

Use a quadratic arc of supporting slopes. Its height signal is the mass
of the straddling atom times a known factor. There is no required slack
between the test quantile and either end of that atom's CDF interval. -/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Targets.Arc
open Gate (Pair left left_bounds)

variable {Y : Type*} [Fintype Y] {e : Y → ℝ} {p : Law Y} {q s r : ℝ} {z : Pair} {i : Y}

def bump (s : ℝ) := s*(1-s)

def plane (q y : ℝ) (z : Pair) (s : ℝ) := (s-q)*(z.1-y) + (1+z.2)*bump s

def peak (q y : ℝ) (z : Pair) := sSup (plane q y z '' Set.Icc 0 1)

def loss (e : Y → ℝ) (q : ℝ) (i : Y) (z : Pair) := peak q (e i) z + z.2^2/2

theorem le_peak (q y : ℝ) (z : Pair) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    plane q y z s ≤ peak q y z := by
  have h : Continuous (plane q y z) := by unfold plane bump; fun_prop
  exact le_csSup (isCompact_Icc.image h).bddAbove (Set.mem_image_of_mem _ hs)

theorem peak_le {q y c : ℝ} (h : ∀ t ∈ Set.Icc (0:ℝ) 1, plane q y z t ≤ c) :
    peak q y z ≤ c := by
  refine csSup_le ⟨_,0,⟨le_rfl,zero_le_one⟩,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩; exact h t ht

omit [Fintype Y] in
theorem convex (e : Y → ℝ) (q : ℝ) : ConvexLoss (loss e q) := by
  refine fun i => ⟨convex_univ,fun u _ v _ a b ha hb hab => ?_⟩
  let w := a • u + b • v
  have hp : peak q (e i) w ≤ a * peak q (e i) u + b * peak q (e i) v := by
    refine peak_le fun t ht => le_trans (le_of_eq ?_) (add_le_add
      (mul_le_mul_of_nonneg_left (le_peak q (e i) u ht) ha)
      (mul_le_mul_of_nonneg_left (le_peak q (e i) v ht) hb))
    simp only [plane,w,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rw [show b=1-a by linarith]; ring
  have hd : a*u.2^2+b*v.2^2 - w.2^2 = a*b*(u.2-v.2)^2 := by
    simp only [w,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    rw [show b=1-a by linarith]; ring
  change peak q (e i) w + w.2^2/2 ≤ a * loss e q i u + b * loss e q i v
  unfold loss; linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u.2-v.2))]

theorem bump_bounds (hs : s ∈ Set.Icc (0:ℝ) 1) : 0 ≤ bump s ∧ bump s ≤ 1/4 := by
  unfold bump
  exact ⟨mul_nonneg hs.1 (sub_nonneg.mpr hs.2),by nlinarith [sq_nonneg (s-1/2)]⟩

/-- A fractional atom completing the required probability mass. -/
structure Cut (p : Law Y) (e : Y → ℝ) (q : ℝ) (i : Y) (s : ℝ) : Prop where
  pos : 0 < p.val i
  unit : s ∈ Set.Icc (0:ℝ) 1
  total : left p e i + p.val i*s = q

theorem mk_cut (hl : left p e i < q) (hr : q ≤ left p e i + p.val i) :
    ∃ s, Cut p e q i s := by
  have hp : 0 < p.val i := by linarith
  refine ⟨(q-left p e i)/p.val i,hp,⟨div_nonneg (sub_nonneg.mpr hl.le) hp.le,
    (div_le_iff₀ hp).mpr (by linarith)⟩,?_⟩
  rw [mul_div_cancel₀ _ hp.ne']; ring

theorem exists_cut (p : Law Y) (e : Y → ℝ) (he : Probe.Spaced e) (hq : 0 < q) (hq' : q ≤ 1) :
    ∃ i s, Cut p e q i s := by
  have hi (i j : Y) (h : e i = e j) : i = j := by
    by_contra hn
    have hh := he i j hn
    norm_num [h] at hh
  let A := univ.filter (fun i => left p e i < q)
  have ha : A.Nonempty := by
    have hY : Nonempty Y := by
      by_contra! hn
      have h := p.property.2
      simp at h
    obtain ⟨i,_,hs⟩ := univ.exists_min_image e univ_nonempty
    refine ⟨i,mem_filter.mpr ⟨mem_univ i,?_⟩⟩
    simpa [left,fun j => not_lt.mpr (hs j (mem_univ j))] using hq
  obtain ⟨i,hi',hmax⟩ := A.exists_max_image e ha
  refine ⟨i,mk_cut (mem_filter.mp hi').2 ?_⟩
  have hd (j) : (if e j < e i then p.val j else 0) + (if j=i then p.val j else 0) =
      if e j ≤ e i then p.val j else 0 := by
    rcases lt_trichotomy (e j) (e i) with h|h|h
    · simp [h,h.le,show j ≠ i from fun heq => h.ne (congrArg _ heq)]
    · simp [hi j i h]
    · simp [not_lt.mpr h.le,not_le.mpr h,show j ≠ i from fun heq => h.ne' (congrArg _ heq)]
  have hd' : left p e i + p.val i = ∑ j, if e j ≤ e i then p.val j else 0 := by
    simp_rw [← hd, sum_add_distrib, Fintype.sum_ite_eq']; rfl
  rw [hd']
  let B := univ.filter (fun j => e i < e j)
  by_cases hb : B.Nonempty
  · obtain ⟨k,hk,hle⟩ := B.exists_min_image e hb
    have hk' : q ≤ left p e k := le_of_not_gt fun hn => (mem_filter.mp hk).2.not_ge
      (hmax k (mem_filter.mpr ⟨mem_univ _,hn⟩))
    apply hk'.trans_eq
    refine sum_congr rfl fun j _ => ?_
    have hh : e j < e k ↔ e j ≤ e i := ⟨fun h => le_of_not_gt fun h' =>
      h.not_ge (hle _ (mem_filter.mpr ⟨mem_univ _,h'⟩)), fun h => h.trans_lt (mem_filter.mp hk).2⟩
    simp only [hh]
  have h (j) : e j ≤ e i := le_of_not_gt fun hn => hb ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  simpa [h,p.property.2] using hq'

namespace Cut

variable (c : Cut p e q i s)

def frac (e : Y → ℝ) (i : Y) (s : ℝ) (y : Y) :=
  (if e y < e i then 1 else 0) + (if y=i then s else 0)

def ht (p : Law Y) (i : Y) (s : ℝ) := -(p.val i * bump s)

def site (p : Law Y) (e : Y → ℝ) (i : Y) (s : ℝ) : Pair :=
  (e i + (2*s-1)*(1+ht p i s),ht p i s)

include c

theorem height : -(1/4) ≤ ht p i s ∧ ht p i s ≤ 0 := by
  obtain ⟨h,h'⟩ := bump_bounds c.unit
  exact ⟨neg_le_neg (by simpa using mul_le_mul (Gate.prob p i) h' h zero_le_one),
    neg_nonpos.mpr (mul_nonneg c.pos.le h)⟩

theorem near : |(site p e i s).1 - e i| ≤ 1 := by
  have hb : |2*s-1| ≤ 1 := abs_le.mpr ⟨by linarith [c.unit.1],by linarith [c.unit.2]⟩
  simp only [site,add_sub_cancel_left,abs_mul]
  have hh : |1+ht p i s| ≤ 1 := abs_le.mpr ⟨by linarith [c.height.1],by linarith [c.height.2]⟩
  exact (mul_le_mul hb hh (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem in_unit (y : Y) : frac e i s y ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : y=i
  · simpa [frac,h] using c.unit
  simp only [frac,if_neg h,add_zero]; split <;> simp

theorem active (he : Probe.Spaced e) (y : Y) :
    peak q (e y) (site p e i s) = plane q (e y) (site p e i s) (frac e i s y) := by
  refine le_antisymm (peak_le fun t ht' => ?_) (le_peak _ _ _ (c.in_unit _))
  have hh := c.height
  by_cases h : y=i
  · subst y
    simp only [frac,lt_self_iff_false,if_false,if_true,zero_add,plane,bump,site]
    linarith [mul_nonneg (show 0 ≤ 1+ht p i s by linarith [hh.1]) (sq_nonneg (t-s))]
  have hb := abs_le.mp (c.near (e := e))
  have hfar := le_abs.mp (he y i h)
  simp only [frac,if_neg h,add_zero,plane,bump,show (site p e i s).2 = ht p i s by rfl]
  rcases hfar with hfar|hfar
  · rw [if_neg (show ¬e y < e i by linarith)]
    linarith [mul_nonneg ht'.1 (show 0 ≤ e y - (site p e i s).1 - (1+ht p i s) by
      linarith [hb.2,hh.2]),mul_nonneg (show 0 ≤ 1+ht p i s by linarith [hh.1]) (sq_nonneg t)]
  rw [if_pos (show e y < e i by linarith)]
  linarith [mul_nonneg (sub_nonneg.mpr ht'.2) (show 0 ≤ (site p e i s).1 - e y - (1+ht p i s) by
    linarith [hb.1,hh.2]),mul_nonneg (show 0 ≤ 1+ht p i s by linarith [hh.1]) (sq_nonneg (1-t))]

theorem sum_frac : ∑ y, p.val y * frac e i s y = q := by
  have h (y : Y) : p.val y * frac e i s y = (if e y < e i then p.val y else 0) +
      (if y=i then p.val y*s else 0) := by
    unfold frac; split_ifs <;> ring
  simpa only [h,sum_add_distrib,Fintype.sum_ite_eq',left] using c.total

omit c in
theorem sum_bump : ∑ y, p.val y * bump (frac e i s y) = -ht p i s := by
  have h (y : Y) : p.val y * bump (frac e i s y) = (if y=i then p.val y * bump s else 0) := by
    by_cases h : y=i
    · simp [h,frac]
    simp only [frac,if_neg h,add_zero]; split <;> simp [bump]
  simp_rw [h,Fintype.sum_ite_eq',ht,neg_neg]

/-- The selected planes have zero expected first slope. The height slope
is cancelled by the derivative of the quadratic exactly at `ht`. -/
theorem balance (z : Pair) :
    let v := site p e i s
    (∑ y, p.val y * (plane q (e y) z (frac e i s y) + z.2^2/2)) =
      (∑ y, p.val y * (plane q (e y) v (frac e i s y) + v.2^2/2)) + (z.2-ht p i s)^2/2 := by
  intro v
  have h (y : Y) : p.val y * (plane q (e y) z (frac e i s y) + z.2^2/2) =
      p.val y * (plane q (e y) v (frac e i s y) + v.2^2/2) +
      p.val y * frac e i s y * (z.1-v.1) + p.val y * bump (frac e i s y) * (z.2-v.2) +
      p.val y * ((z.2^2-v.2^2)/2 - q*(z.1-v.1)) := by unfold plane; ring
  simp_rw [h,sum_add_distrib,← sum_mul,c.sum_frac,sum_bump,p.property.2]
  rw [show v.2 = ht p i s by rfl]; ring

/-- At any optimum all positive-weight planes are active, including the
plane of the fractional atom. -/
theorem optimal (he : Probe.Spaced e) : Best (loss e q) p.val (site p e i s) ∧
    ∀ z, Best (loss e q) p.val z → z.2 = ht p i s ∧ peak q (e i) z = plane q (e i) z s := by
  let v := site p e i s
  let G (z : Pair) (y : Y) := p.val y * (plane q (e y) z (frac e i s y) + z.2^2/2)
  have h (z : Pair) (y : Y) (_ : y ∈ univ) : G z y ≤ p.val y * loss e q y z :=
    mul_le_mul_of_nonneg_left (add_le_add_left (le_peak _ _ _ (c.in_unit y)) _) (p.property.1 y)
  have hv : (∑ y, G v y) = risk (loss e q) p.val v := by
    simp only [G,risk,loss,v,c.active he]
  have hc (z : Pair) : risk (loss e q) p.val v + (z.2-ht p i s)^2/2 = ∑ y, G z y := by
    rw [← hv]; exact (c.balance z).symm
  constructor
  · intro z; exact (le_add_of_nonneg_right (by positivity : 0 ≤ (z.2-ht p i s)^2/2)).trans
      ((hc z).trans_le (sum_le_sum (h z)))
  intro z hz
  have hl := (sum_le_sum (h z)).trans (hz v)
  have heq : z.2 = ht p i s := by nlinarith [hc z,sq_nonneg (z.2-ht p i s)]
  have hsum : (∑ y, G z y) = risk (loss e q) p.val z := by
    apply le_antisymm (sum_le_sum (h z))
    rw [← hc,heq]; simpa [risk] using hz v
  have hi := mul_left_cancel₀ c.pos.ne' ((sum_eq_sum_iff_of_le (h z)).mp hsum i (mem_univ _))
  exact ⟨heq,by simpa [loss,frac] using (add_right_cancel hi).symm⟩

/-- Differentiability is needed for an interior supporting slope only. -/
theorem identify (he : Probe.Spaced e) (hz : Best (loss e q) p.val z)
    (h₁ : 0 < s) (h₂ : s < 1) : z = site p e i s := by
  obtain ⟨ht',ha⟩ := (c.optimal he).2 z hz
  have hm : IsMaxOn (plane q (e i) z) (Set.Icc (0:ℝ) 1) s := fun _ h =>
    (le_peak _ _ z h).trans_eq ha
  have hd := ((hasDerivAt_id' s).sub_const q).mul_const (z.1-e i)
  have hd' := ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1)).const_mul (1+z.2)
  have hn := (hm.isLocalMax (Icc_mem_nhds h₁ h₂)).hasDerivAt_eq_zero (hd.add hd')
  refine Prod.ext ?_ ht'
  change z.1 = e i + (2*s-1)*(1+ht p i s)
  rw [← ht']; linarith

end Cut
end ConvexReports.Targets.Arc
