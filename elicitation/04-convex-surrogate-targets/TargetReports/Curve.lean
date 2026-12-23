import TargetReports.Transfers

/-! # Concave value curve, generic slopes, and cutoff growth

Comparing global charts across means and cutoffs shows that the normalized
optimal value depends only on the low mean and is strictly concave. At
every generic mean (all but countably many reals), the low slope is
independent of the cutoff, bounded above for negative means, and the
intercept grows at least linearly with the cutoff. -/

noncomputable section
open Set Module Filter Topology
open scoped Classical
namespace ConvexReports.Targets.Plane

variable {a m m' q q' r : ℝ} {L : Loss ℝ E} {ψ : E → ℝ}

def Test.val (h : Test a L ψ) (m q : ℝ) (z : Chart) : ℝ :=
  h.coefA m z * m + h.coefB m z + ((1 - a) / a) * h.coefC q z

theorem Test.val_le_aux (h : Test a L ψ) (hm : m < q) (hm' : m' < q') (hmq' : m < q')
    {z z' : Chart} (hz : Global a m q L z) (hz' : Global a m' q' L z') :
    h.val m q z ≤ h.val m' q' z' + h.coefA m' z' * (m - m') ∧
      (h.val m q z = h.val m' q' z' + h.coefA m' z' * (m - m') → m = m') := by
  let x₀ := m - 1
  let x₁ := (m + min q q') / 2
  let x₂ := max q q' + 1
  have h₀ : x₀ < m := by dsimp [x₀]; linarith
  have h₁ : m < x₁ := by dsimp [x₁]; linarith [lt_min hm hmq']
  have hq0 : x₁ < min q q' := by dsimp [x₁]; linarith [lt_min hm hmq']
  have hq : x₁ < q := hq0.trans_le (min_le_left _ _)
  have hq' : x₁ < q' := hq0.trans_le (min_le_right _ _)
  have h₂ : q < x₂ := by dsimp [x₂]; linarith [le_max_left q q']
  have h₂' : q' < x₂ := by dsimp [x₂]; linarith [le_max_right q q']
  let y₀ := triY x₀ x₁ x₂
  let p₀ := triLaw h.pos h.lt h₀ h₁
  have hy₀ : ∀ k, y₀ k ≠ q := triY_ne ((h₀.trans h₁).trans hq) hq h₂
  have hs₀ : stat a m q y₀ p₀.val = 0 := triLaw_stat h.pos h.lt h₀ h₁ hq h₂
  have hbest : Best (L ∘ y₀) p₀.val z.1 := hz.best hy₀ hs₀
  have hrisk (u : Chart) (m1 q1 : ℝ) (hm1 : m1 < q1) (hu : Global a m1 q1 L u)
      (hx₀ : x₀ < q1) (hx₁ : x₁ < q1) (hx₂ : q1 < x₂) :
      risk (L ∘ y₀) p₀.val u.1 =
        (p₀.val 0 * h.lBase x₀ + p₀.val 1 * h.lBase x₁ + p₀.val 2 * h.hBase x₂) +
          a * (h.val m1 q1 u + h.coefA m1 u * (m - m1)) := by
    have hd : x₁ - x₀ ≠ 0 := (sub_pos.mpr (h₀.trans h₁)).ne'
    have hL0 := h.low_eq hm1 hu hx₀
    have hL1 := h.low_eq hm1 hu hx₁
    have hL2 := h.high_eq hm1 hu hx₂
    have ha0 : a ≠ 0 := h.pos.ne'
    simp only [risk,Fin.sum_univ_three,Function.comp_apply,y₀,triY,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,hL0,hL1,hL2,
      p₀,triLaw,Test.val]
    field_simp; ring
  have hR1 := hrisk z m q hm hz ((h₀.trans h₁).trans hq) hq h₂
  have hR2 := hrisk z' m' q' hm' hz' ((h₀.trans h₁).trans hq') hq' h₂'
  have hle : risk (L ∘ y₀) p₀.val z.1 ≤ risk (L ∘ y₀) p₀.val z'.1 := hbest z'.1
  rw [hR1,hR2,sub_self,mul_zero,add_zero] at hle
  have ha := h.pos
  refine ⟨by nlinarith,fun heq => ?_⟩
  have hbest' : Best (L ∘ y₀) p₀.val z'.1 := by
    intro w
    have hr_eq : risk (L ∘ y₀) p₀.val z'.1 = risk (L ∘ y₀) p₀.val z.1 := by
      rw [hR1,hR2,sub_self,mul_zero,add_zero,heq]
    rw [hr_eq]; exact hbest w
  have hd1 : ψ z'.1 = -m := (h.best hbest').trans ((spec h.pos h.lt hy₀).mp hs₀).1
  have hd2 : ψ z'.1 = -m' := hz'.decode h hm'
  linarith

theorem Test.val_le (h : Test a L ψ) (hm : m < q) (hm' : m' < q') (hmq' : m < q')
    {z z' : Chart} (hz : Global a m q L z) (hz' : Global a m' q' L z') :
    h.val m q z ≤ h.val m' q' z' + h.coefA m' z' * (m - m') :=
  (h.val_le_aux hm hm' hmq' hz hz').1

theorem Test.val_lt (h : Test a L ψ) (hm : m < q) (hm' : m' < q') (hmq' : m < q')
    (hne : m ≠ m') {z z' : Chart} (hz : Global a m q L z) (hz' : Global a m' q' L z') :
    h.val m q z < h.val m' q' z' + h.coefA m' z' * (m - m') := by
  obtain ⟨hle,heq⟩ := h.val_le_aux hm hm' hmq' hz hz'
  exact lt_of_le_of_ne hle fun hc => hne (heq hc)

def Test.V (h : Test a L ψ) (m : ℝ) : ℝ := h.val m (m + 1) (h.chart (lt_add_one m))

theorem Test.val_eq (h : Test a L ψ) (hmq : m < q) {z : Chart} (hz : Global a m q L z) :
    h.val m q z = h.V m := by
  unfold Test.V
  have h1 := h.val_le hmq (lt_add_one m) (lt_add_one m) hz (h.chart_global (lt_add_one m))
  have h2 := h.val_le (lt_add_one m) hmq hmq (h.chart_global (lt_add_one m)) hz
  linarith

theorem Test.slope_lt_coefA (h : Test a L ψ) (hmq : m < q) (hmm' : m < m') (hm'q : m' < q)
    {z : Chart} (hz : Global a m q L z) :
    (h.V m' - h.V m) / (m' - m) < h.coefA m z := by
  have hlt := h.val_lt (lt_add_one m') hmq hm'q hmm'.ne' (h.chart_global (lt_add_one m')) hz
  rw [h.val_eq (lt_add_one m') (h.chart_global (lt_add_one m')),h.val_eq hmq hz] at hlt
  exact (div_lt_iff₀ (sub_pos.mpr hmm')).mpr (by linarith)

theorem Test.coefA_lt_slope (h : Test a L ψ) (hmq : m < q) (hmm' : m' < m)
    {z : Chart} (hz : Global a m q L z) :
    h.coefA m z < (h.V m - h.V m') / (m - m') := by
  have hlt := h.val_lt (lt_add_one m') hmq (hmm'.trans hmq) hmm'.ne (h.chart_global (lt_add_one m')) hz
  rw [h.val_eq (lt_add_one m') (h.chart_global (lt_add_one m')),h.val_eq hmq hz] at hlt
  exact (lt_div_iff₀ (sub_pos.mpr hmm')).mpr (by linarith)

theorem Test.V_slope_lt (h : Test a L ψ) {m₁ m₂ m₃ : ℝ} (h12 : m₁ < m₂) (h23 : m₂ < m₃) :
    (h.V m₃ - h.V m₂) / (m₃ - m₂) < (h.V m₂ - h.V m₁) / (m₂ - m₁) := by
  have hq : m₂ < m₃ + 1 := by linarith
  have hz := h.chart_global hq
  exact (h.slope_lt_coefA hq h23 (lt_add_one m₃) hz).trans (h.coefA_lt_slope hq h12 hz)

def Test.Good (h : Test a L ψ) (m : ℝ) : Prop :=
  ∀ q₁ q₂ z₁ z₂, m < q₁ → m < q₂ → Global a m q₁ L z₁ → Global a m q₂ L z₂ →
    h.coefA m z₁ = h.coefA m z₂

def Test.A0 (h : Test a L ψ) (m : ℝ) : ℝ := h.coefA m (h.chart (lt_add_one m))

theorem Test.Good.coefA_eq (h : Test a L ψ) (hg : h.Good m) (hmq : m < q)
    {z : Chart} (hz : Global a m q L z) : h.coefA m z = h.A0 m :=
  hg q (m + 1) z (h.chart (lt_add_one m)) hmq (lt_add_one m) hz (h.chart_global (lt_add_one m))

theorem Test.Good.A0_lt (h : Test a L ψ) (hg : h.Good m) (hmm' : m < m') :
    h.A0 m' < h.A0 m := by
  have hq : m < m' + 1 := by linarith
  have h1 := h.slope_lt_coefA hq hmm' (lt_add_one m') (h.chart_global hq)
  have h2 := h.coefA_lt_slope (lt_add_one m') hmm' (h.chart_global (lt_add_one m'))
  rw [hg.coefA_eq h hq (h.chart_global hq)] at h1
  exact h2.trans h1

theorem Test.V_secant_lt (h : Test a L ψ) {m₁ m₂ m₃ : ℝ} (h12 : m₁ < m₂) (h23 : m₂ < m₃) :
    (h.V m₃ - h.V m₁) / (m₃ - m₁) < (h.V m₂ - h.V m₁) / (m₂ - m₁) := by
  have hs := h.V_slope_lt h12 h23
  have d12 : 0 < m₂ - m₁ := sub_pos.mpr h12
  have d23 : 0 < m₃ - m₂ := sub_pos.mpr h23
  have d13 : 0 < m₃ - m₁ := sub_pos.mpr (h12.trans h23)
  rw [div_lt_div_iff₀ d23 d12] at hs
  rw [div_lt_div_iff₀ d13 d12]
  nlinarith

theorem Test.exists_good (h : Test a L ψ) {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    ∃ m, r₁ < m ∧ m < r₂ ∧ h.Good m := by
  let sR (x : ℝ) := sSup ((fun t => (h.V t - h.V x) / (t - x)) '' Ioi x)
  let sL (x : ℝ) := sInf ((fun t => (h.V x - h.V t) / (x - t)) '' Iio x)
  have hbound (x q : ℝ) (hxq : x < q) (z : Chart) (hz : Global a x q L z) :
      sR x ≤ h.coefA x z ∧ h.coefA x z ≤ sL x := by
    constructor
    · refine csSup_le ⟨_,⟨x + 1,by simp,rfl⟩⟩ ?_
      rintro _ ⟨t,ht,rfl⟩
      rcases lt_or_ge t q with htq|htq
      · exact (h.slope_lt_coefA hxq ht htq hz).le
      · let t' := (x + q) / 2
        have hxt' : x < t' := by dsimp [t']; linarith
        have ht'q : t' < q := by dsimp [t']; linarith
        exact ((h.V_secant_lt hxt' (ht'q.trans_le htq)).trans (h.slope_lt_coefA hxq hxt' ht'q hz)).le
    · refine le_csInf ⟨_,⟨x - 1,by simp,rfl⟩⟩ ?_
      rintro _ ⟨t,ht,rfl⟩
      exact (h.coefA_lt_slope hxq ht hz).le
  have hmono {x y : ℝ} (hxy : x < y) : sL y ≤ (h.V y - h.V x) / (y - x) ∧
      (h.V y - h.V x) / (y - x) ≤ sR x := by
    have hbb : BddBelow ((fun t => (h.V y - h.V t) / (y - t)) '' Iio y) := by
      refine ⟨h.coefA y (h.chart (lt_add_one y)),?_⟩
      rintro _ ⟨t,ht,rfl⟩
      exact (h.coefA_lt_slope (lt_add_one y) ht (h.chart_global (lt_add_one y))).le
    have hba : BddAbove ((fun t => (h.V t - h.V x) / (t - x)) '' Ioi x) := by
      refine ⟨h.coefA x (h.chart (lt_add_one x)),?_⟩
      rintro _ ⟨t,ht,rfl⟩
      rcases lt_or_ge t (x + 1) with ht1|ht1
      · exact (h.slope_lt_coefA (lt_add_one x) ht ht1 (h.chart_global (lt_add_one x))).le
      · exact ((h.V_secant_lt (by linarith : x < x + 1/2) (by linarith : x + 1/2 < t)).trans
          (h.slope_lt_coefA (lt_add_one x) (by linarith) (by linarith) (h.chart_global (lt_add_one x)))).le
    exact ⟨csInf_le hbb ⟨x,hxy,rfl⟩, le_csSup hba ⟨y,hxy,rfl⟩⟩
  by_contra! hbad
  have hgap (x : ℝ) (hx : x ∈ Ioo r₁ r₂) : sR x < sL x := by
    have hng := hbad x hx.1 hx.2
    unfold Test.Good at hng; push Not at hng
    obtain ⟨q₁,q₂,z₁,z₂,hq₁,hq₂,hz₁,hz₂,hne⟩ := hng
    have hb1 := hbound x q₁ hq₁ z₁ hz₁
    have hb2 := hbound x q₂ hq₂ z₂ hz₂
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact hb1.1.trans_lt (hlt.trans_le hb2.2)
    · exact hb2.1.trans_lt (hgt.trans_le hb1.2)
  have hrat (x : Ioo r₁ r₂) : ∃ q : ℚ, sR x.1 < (q : ℝ) ∧ (q : ℝ) < sL x.1 :=
    exists_rat_btwn (hgap x.1 x.2)
  choose qf hqf using hrat
  have hinj : Function.Injective qf := by
    intro x₁ x₂ heq
    by_contra hne
    have hval : x₁.1 ≠ x₂.1 := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval with hlt|hgt
    · have hm := hmono hlt
      have h1 := (hqf x₁).1
      have h2 := (hqf x₂).2
      rw [heq] at h1
      linarith [hm.1,hm.2]
    · have hm := hmono hgt
      have h1 := (hqf x₂).1
      have h2 := (hqf x₁).2
      rw [heq] at h2
      linarith [hm.1,hm.2]
  have hcnt : (Ioo r₁ r₂).Countable := by
    have : Countable (Ioo r₁ r₂) := hinj.countable
    exact Set.to_countable _
  have hv0 : MeasureTheory.volume (Ioo r₁ r₂) = 0 := hcnt.measure_zero _
  rw [Real.volume_Ioo] at hv0
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr)).ne' hv0

def Test.K (h : Test a L ψ) (y : ℝ) : ℝ := h.hBase y - h.lBase y

theorem Test.bracket_le (h : Test a L ψ) (hg : h.Good m) (hmy : m < y) (hyr : y < r)
    {zr : Chart} (hzr : Global a m r L zr) :
    h.K y - h.A0 m * y ≤ h.coefB m zr - h.coefC r zr := by
  let q := (m + y) / 2
  have hmq : m < q := by dsimp [q]; linarith
  have hqy : q < y := by dsimp [q]; linarith
  let zq := h.chart hmq
  have hzq := h.chart_global hmq
  let x₀ := m - 1
  let x₁ := (m + q) / 2
  have h₀ : x₀ < m := by dsimp [x₀]; linarith
  have h₁ : m < x₁ := by dsimp [x₁]; linarith
  have hx₁q : x₁ < q := by dsimp [x₁]; linarith
  let y₀ := triY x₀ x₁ y
  let p₀ := triLaw h.pos h.lt h₀ h₁
  have hy₀ : ∀ k, y₀ k ≠ q := triY_ne ((h₀.trans h₁).trans hx₁q) hx₁q hqy
  have hs₀ : stat a m q y₀ p₀.val = 0 := triLaw_stat h.pos h.lt h₀ h₁ hx₁q hqy
  have hle : risk (L ∘ y₀) p₀.val zq.1 ≤ risk (L ∘ y₀) p₀.val zr.1 := hzq.best hy₀ hs₀ zr.1
  have hAq : h.coefA m zq = h.A0 m := hg.coefA_eq h hmq hzq
  have hAr : h.coefA m zr = h.A0 m := hg.coefA_eq h (hmy.trans hyr) hzr
  have hVq : h.val m q zq = h.V m := h.val_eq hmq hzq
  have hVr : h.val m r zr = h.V m := h.val_eq (hmy.trans hyr) hzr
  have hLq0 := h.low_eq hmq hzq ((h₀.trans h₁).trans hx₁q)
  have hLq1 := h.low_eq hmq hzq hx₁q
  have hLq2 := h.high_eq hmq hzq hqy
  have hLr0 := h.low_eq (hmy.trans hyr) hzr (((h₀.trans h₁).trans hx₁q).trans (hqy.trans hyr))
  have hLr1 := h.low_eq (hmy.trans hyr) hzr (hx₁q.trans (hqy.trans hyr))
  have hLr2 := h.low_eq (hmy.trans hyr) hzr hyr
  have hd : x₁ - x₀ ≠ 0 := (sub_pos.mpr (h₀.trans h₁)).ne'
  have ha0 : a ≠ 0 := h.pos.ne'
  have ha1 : 0 < 1 - a := sub_pos.mpr h.lt
  have hbal : a * h.coefB m zq + (1 - a) * h.coefC q zq = a * h.coefB m zr + (1 - a) * h.coefC r zr := by
    have hv : h.val m q zq = h.val m r zr := hVq.trans hVr.symm
    unfold Test.val at hv
    rw [hAq,hAr] at hv
    have := congrArg (a * ·) hv
    field_simp at this
    linarith
  simp only [risk,Fin.sum_univ_three,Function.comp_apply,y₀,triY,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,p₀,triLaw] at hle
  rw [hLq0,hLq1,hLq2,hLr0,hLr1,hLr2,hAq,hAr] at hle
  have hdiff : (1 - a) * (h.hBase y - h.lBase y - h.A0 m * y) ≤
      (1 - a) * (h.coefB m zr - h.coefC r zr) := by
    have hsum_x : a * (1 - (m - x₀) / (x₁ - x₀)) * x₀ + a * ((m - x₀) / (x₁ - x₀)) * x₁ = a * m := by
      field_simp; ring
    linarith [hle,hbal,hsum_x]
  unfold Test.K
  exact le_of_mul_le_mul_left hdiff ha1

theorem Test.le_bracket (h : Test a L ψ) (hg : h.Good m) (hmq : m < q) (hqy : q < y)
    {zq : Chart} (hzq : Global a m q L zq) :
    h.coefB m zq - h.coefC q zq ≤ h.K y - h.A0 m * y := by
  let r := y + 1
  have hmr : m < r := by dsimp [r]; linarith
  have hyr : y < r := lt_add_one y
  let zr := h.chart hmr
  have hzr := h.chart_global hmr
  let x₀ := m - 1
  let x₂ := r + 1
  have h₀ : x₀ < m := by dsimp [x₀]; linarith
  have h₁ : m < y := hmq.trans hqy
  have h₂ : r < x₂ := lt_add_one r
  let y₀ := triY x₀ y x₂
  let p₀ := triLaw h.pos h.lt h₀ h₁
  have hy₀ : ∀ k, y₀ k ≠ r := triY_ne ((h₀.trans h₁).trans hyr) hyr h₂
  have hs₀ : stat a m r y₀ p₀.val = 0 := triLaw_stat h.pos h.lt h₀ h₁ hyr h₂
  have hle : risk (L ∘ y₀) p₀.val zr.1 ≤ risk (L ∘ y₀) p₀.val zq.1 := hzr.best hy₀ hs₀ zq.1
  have hAq : h.coefA m zq = h.A0 m := hg.coefA_eq h hmq hzq
  have hAr : h.coefA m zr = h.A0 m := hg.coefA_eq h hmr hzr
  have hVq : h.val m q zq = h.V m := h.val_eq hmq hzq
  have hVr : h.val m r zr = h.V m := h.val_eq hmr hzr
  have hLr0 := h.low_eq hmr hzr ((h₀.trans h₁).trans hyr)
  have hLr1 := h.low_eq hmr hzr hyr
  have hLr2 := h.high_eq hmr hzr h₂
  have hLq0 := h.low_eq hmq hzq (h₀.trans hmq)
  have hLq1 := h.high_eq hmq hzq hqy
  have hLq2 := h.high_eq hmq hzq ((hqy.trans hyr).trans h₂)
  have hd : y - x₀ ≠ 0 := (sub_pos.mpr (h₀.trans h₁)).ne'
  have ha0 : a ≠ 0 := h.pos.ne'
  have hbal : a * h.coefB m zr + (1 - a) * h.coefC r zr = a * h.coefB m zq + (1 - a) * h.coefC q zq := by
    have hv : h.val m r zr = h.val m q zq := hVr.trans hVq.symm
    unfold Test.val at hv
    rw [hAq,hAr] at hv
    have := congrArg (a * ·) hv
    field_simp at this
    linarith
  let t := (m - x₀) / (y - x₀)
  have hat : 0 < a * t := mul_pos h.pos (div_pos (sub_pos.mpr h₀) (sub_pos.mpr (h₀.trans h₁)))
  simp only [risk,Fin.sum_univ_three,Function.comp_apply,y₀,triY,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,p₀,triLaw] at hle
  rw [hLq0,hLq1,hLq2,hLr0,hLr1,hLr2,hAq,hAr] at hle
  have hdiff : (a * t) * (h.coefB m zq - h.coefC q zq) ≤
      (a * t) * (h.hBase y - h.lBase y - h.A0 m * y) := by
    dsimp [t]
    have hsum_x : a * (1 - (m - x₀) / (y - x₀)) * x₀ + a * ((m - x₀) / (y - x₀)) * y = a * m := by
      field_simp; ring
    linarith [hle,hbal,hsum_x]
  unfold Test.K
  exact le_of_mul_le_mul_left hdiff hat

theorem Test.K_sub_mono (h : Test a L ψ) (hg : h.Good m) {y₁ y₂ : ℝ} (h1 : m < y₁) (h12 : y₁ < y₂) :
    h.K y₁ - h.A0 m * y₁ ≤ h.K y₂ - h.A0 m * y₂ := by
  let q := (y₁ + y₂) / 2
  have hmq : m < q := by dsimp [q]; linarith
  have h1q : y₁ < q := by dsimp [q]; linarith
  have hq2 : q < y₂ := by dsimp [q]; linarith
  exact (h.bracket_le hg h1 h1q (h.chart_global hmq)).trans
    (h.le_bracket hg hmq hq2 (h.chart_global hmq))

theorem Test.A0_le_K (h : Test a L ψ) (hg : h.Good m) (hm0 : m < 0) :
    h.A0 m ≤ h.K 1 - h.K 0 := by
  have hle := h.K_sub_mono hg hm0 zero_lt_one
  linarith

theorem Test.coefB_growth (h : Test a L ψ) (hg : h.Good m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q r zq zr, m < q → q < r → Global a m q L zq → Global a m r L zr →
      δ * (r - q) ≤ h.coefB m zr - h.coefB m zq := by
  obtain ⟨m₁,_,hm₁m,hg₁⟩ := h.exists_good (by linarith : m - 2 < m - 1)
  have hm₁lt : m₁ < m := by linarith
  have hA : 0 < h.A0 m₁ - h.A0 m := sub_pos.mpr (hg₁.A0_lt h hm₁lt)
  refine ⟨(1 - a) * (h.A0 m₁ - h.A0 m) / 3, by positivity [sub_pos.mpr h.lt],
    fun q r zq zr hmq hqr hzq hzr => ?_⟩
  let y₁ := (2 * q + r) / 3
  let y₂ := (q + 2 * r) / 3
  have hqy₁ : q < y₁ := by dsimp [y₁]; linarith
  have hy₁y₂ : y₁ < y₂ := by dsimp [y₁,y₂]; linarith
  have hy₂r : y₂ < r := by dsimp [y₂]; linarith
  have hb1 := h.le_bracket hg hmq hqy₁ hzq
  have hb2 := h.bracket_le hg (hmq.trans (hqy₁.trans hy₁y₂)) hy₂r hzr
  have hm1 := h.K_sub_mono hg₁ (hm₁lt.trans (hmq.trans hqy₁)) hy₁y₂
  have hdiff : (h.A0 m₁ - h.A0 m) * (y₂ - y₁) ≤
      (h.coefB m zr - h.coefC r zr) - (h.coefB m zq - h.coefC q zq) := by nlinarith
  have hAq : h.coefA m zq = h.A0 m := hg.coefA_eq h hmq hzq
  have hAr : h.coefA m zr = h.A0 m := hg.coefA_eq h (hmq.trans hqr) hzr
  have hv : h.val m q zq = h.val m r zr :=
    (h.val_eq hmq hzq).trans (h.val_eq (hmq.trans hqr) hzr).symm
  unfold Test.val at hv
  rw [hAq,hAr] at hv
  have ha0 : a ≠ 0 := h.pos.ne'
  have hBC : h.coefB m zr - h.coefB m zq =
      (1 - a) * ((h.coefB m zr - h.coefC r zr) - (h.coefB m zq - h.coefC q zq)) := by
    have := congrArg (a * ·) hv
    field_simp at this
    linarith
  have hy12 : y₂ - y₁ = (r - q) / 3 := by dsimp [y₁,y₂]; ring
  have ha1 : 0 < 1 - a := sub_pos.mpr h.lt
  rw [hy12] at hdiff
  rw [hBC]
  nlinarith [hdiff,ha1]

end ConvexReports.Targets.Plane
