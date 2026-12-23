import TargetReports.Direction

/-! # Full-plane impossibility for expected shortfall

Combining the common ray direction on an unbounded-below set of generic
means with convexity across transverse slices forces the low slope to be
affine in the transverse coordinate, hence bounded on a compact interval.
The paired low-high supporting functional at cutoff 1 then yields affine
minorants of a fixed finite convex slice whose slope grows linearly with
the negative mean, contradicting finiteness at one fixed point. Together
with `Baseline.three`, this pins the exact full-space convex surrogate
dimension of expected shortfall on all integrable real laws to 3. -/

noncomputable section
open Set Module Filter Topology MeasureTheory
open scoped Classical
namespace ConvexReports.Targets.Plane

variable {a : ℝ} {L : Loss ℝ E} {ψ : E → ℝ}

theorem Test.impossible (h : Test a L ψ) : False := by
  obtain ⟨v,hv_unb⟩ := h.unbounded_dir
  let InS (m : ℝ) : Prop := h.Good m ∧ h.dir m = v
  obtain ⟨m₀,_,hm₀S⟩ := hv_unb 0
  let zStar := h.chart (lt_add_one m₀)
  have hzStar := h.chart_global (lt_add_one m₀)
  let e : E := (hzStar.iso h (lt_add_one m₀)).symm (0, 1)
  have he_eval : zStar.2.1 e = 0 ∧ zStar.2.2 e = 1 := by
    have heq := (hzStar.iso h (lt_add_one m₀)).apply_symm_apply (0, 1)
    change (zStar.2.1 e, zStar.2.2 e) = (0, 1) at heq
    exact Prod.mk.inj heq
  have hv_eval : (1 - a) * zStar.2.1 v = 1 ∧ zStar.2.2 v = 0 := by
    rw [← hm₀S.2]; exact h.dir_z0 m₀
  let xc (w : E) : ℝ := (1 - a) * zStar.2.1 w
  let tc (w : E) : ℝ := zStar.2.2 w
  have ha1 : 1 - a ≠ 0 := (sub_pos.mpr h.lt).ne'
  have decomp (w : E) : w = xc w • v + tc w • e := by
    apply (hzStar.iso h (lt_add_one m₀)).injective
    change (zStar.2.1 w, zStar.2.2 w) =
      (zStar.2.1 (xc w • v + tc w • e), zStar.2.2 (xc w • v + tc w • e))
    ext
    · simp only [map_add,map_smul,smul_eq_mul,he_eval.1,mul_zero,add_zero,xc]
      apply mul_left_cancel₀ ha1
      calc (1 - a) * zStar.2.1 w = (1 - a) * zStar.2.1 w * ((1 - a) * zStar.2.1 v) := by rw [hv_eval.1,mul_one]
        _ = (1 - a) * ((1 - a) * zStar.2.1 w * zStar.2.1 v) := by ring
    · simp only [map_add,map_smul,smul_eq_mul,hv_eval.2,mul_zero,zero_add,he_eval.2,mul_one,tc]
  let u0 (m : ℝ) : E := (h.chart (lt_add_one m)).1 - h.coefB m (h.chart (lt_add_one m)) • v
  let τ (m : ℝ) : ℝ := tc (u0 m)
  let x0 (m : ℝ) : ℝ := xc (u0 m)
  have chart_pos {m q : ℝ} (hm : InS m) (hmq : m < q) {z : Chart} (hz : Global a m q L z) :
      z.1 = (x0 m + h.coefB m z) • v + τ m • e := by
    have hray := h.ray_eq hm.1 hmq hz
    rw [hm.2] at hray
    have hu : z.1 = u0 m + h.coefB m z • v := by
      dsimp only [u0]
      calc z.1 = (h.chart (lt_add_one m)).1 + (z.1 - (h.chart (lt_add_one m)).1) := by abel
        _ = (h.chart (lt_add_one m)).1 + (h.coefB m z - h.coefB m (h.chart (lt_add_one m))) • v := by rw [hray]
        _ = ((h.chart (lt_add_one m)).1 - h.coefB m (h.chart (lt_add_one m)) • v) + h.coefB m z • v := by
            rw [sub_smul]; abel
    calc z.1 = u0 m + h.coefB m z • v := hu
      _ = (x0 m • v + τ m • e) + h.coefB m z • v := by rw [← decomp (u0 m)]
      _ = (x0 m + h.coefB m z) • v + τ m • e := by rw [add_smul]; abel
  have tail_flat {m : ℝ} (hm : InS m) (y : ℝ) :
      ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
        L y (t • v + τ m • e) - t = h.lBase y + h.A0 m * y - x0 m := by
    let q₀ := max m y + 1
    have hmq₀ : m < q₀ := by dsimp [q₀]; linarith [le_max_left m y]
    have hyq₀ : y < q₀ := by dsimp [q₀]; linarith [le_max_right m y]
    let z₀ := h.chart hmq₀
    have hz₀ := h.chart_global hmq₀
    let T := x0 m + h.coefB m z₀
    refine ⟨T,fun t ht => ?_⟩
    have hlow : h.lBase y + h.A0 m * y - x0 m ≤ L y (t • v + τ m • e) - t := by
      have htouch := hz₀ y hyq₀.ne (t • v + τ m • e)
      have hdiff : (t • v + τ m • e) - z₀.1 = (t - T) • v := by
        rw [chart_pos hm hmq₀ hz₀,sub_smul]; dsimp [T]; abel
      have hde := h.dir_eval hm.1 hmq₀ hz₀
      rw [hm.2] at hde
      have hcost : cost a m q₀ y z₀ ((t • v + τ m • e) - z₀.1) = t - T := by
        rw [hdiff]; unfold cost
        simp only [col,if_pos hyq₀,map_smul,smul_eq_mul]
        dsimp only [z₀]
        rw [hde.2,mul_zero,mul_zero,add_zero]
        calc (1 - a) * ((t - T) * (h.chart hmq₀).2.1 v)
            = (t - T) * ((1 - a) * (h.chart hmq₀).2.1 v) := by ring
          _ = t - T := by rw [hde.1,mul_one]
      have hL0 := h.low_eq hmq₀ hz₀ hyq₀
      rw [hm.1.coefA_eq h hmq₀ hz₀] at hL0
      rw [hcost,hL0] at htouch
      dsimp [T,z₀] at htouch; linarith
    have hupp : L y (t • v + τ m • e) - t ≤ h.lBase y + h.A0 m * y - x0 m := by
      rcases eq_or_lt_of_le ht with rfl|htgt
      · have hL0 := h.low_eq hmq₀ hz₀ hyq₀
        rw [hm.1.coefA_eq h hmq₀ hz₀] at hL0
        rw [← chart_pos hm hmq₀ hz₀]
        dsimp only [z₀,T]; rw [hL0]; linarith
      obtain ⟨δ,hδ,hgr⟩ := h.coefB_growth hm.1
      let q₁ := q₀ + (t - T) / δ + 1
      have hq₀₁ : q₀ < q₁ := by dsimp [q₁]; linarith [div_pos (sub_pos.mpr htgt) hδ]
      have hmq₁ : m < q₁ := hmq₀.trans hq₀₁
      let z₁ := h.chart hmq₁
      have hz₁ := h.chart_global hmq₁
      let T₁ := x0 m + h.coefB m z₁
      have hT₁ : t < T₁ := by
        have hb := hgr q₀ q₁ z₀ z₁ hmq₀ hq₀₁ hz₀ hz₁
        have hqdiff : q₁ - q₀ = (t - T) / δ + 1 := by dsimp [q₁]; ring
        rw [hqdiff,mul_add,mul_div_cancel₀ _ hδ.ne',mul_one] at hb
        dsimp [T,T₁]; linarith
      let θ := (t - T) / (T₁ - T)
      have hden : 0 < T₁ - T := sub_pos.mpr (htgt.trans hT₁)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_pos.mpr htgt).le hden.le
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
      have hcomb : (1 - θ) • z₀.1 + θ • z₁.1 = t • v + τ m • e := by
        rw [chart_pos hm hmq₀ hz₀,chart_pos hm hmq₁ hz₁]
        have hT_eq : (1 - θ) * T + θ * T₁ = t := by
          dsimp [θ]; field_simp [hden.ne']; ring
        have hτ_eq : (1 - θ) * τ m + θ * τ m = τ m := by ring
        calc (1 - θ) • (T • v + τ m • e) + θ • (T₁ • v + τ m • e)
            = ((1 - θ) * T + θ * T₁) • v + ((1 - θ) * τ m + θ * τ m) • e := by
              simp only [smul_add,smul_smul,add_smul]; abel
          _ = t • v + τ m • e := by rw [hT_eq,hτ_eq]
      have hconv := (h.convex y).2 (mem_univ z₀.1) (mem_univ z₁.1) hθ1 hθ0 (by ring)
      rw [hcomb] at hconv
      have hL0 := h.low_eq hmq₀ hz₀ hyq₀
      have hL1 := h.low_eq hmq₁ hz₁ (hyq₀.trans hq₀₁)
      rw [hm.1.coefA_eq h hmq₀ hz₀] at hL0
      rw [hm.1.coefA_eq h hmq₁ hz₁] at hL1
      rw [hL0,hL1] at hconv
      have hT_eq : (1 - θ) * T + θ * T₁ = t := by dsimp [θ]; field_simp [hden.ne']; ring
      dsimp [T,T₁] at hT_eq
      simp only [smul_eq_mul] at hconv
      nlinarith
    exact le_antisymm hupp hlow
  have tau_inj {m₁ m₂ : ℝ} (h1 : InS m₁) (h2 : InS m₂) (heq : τ m₁ = τ m₂) : m₁ = m₂ := by
    have hA (y : ℝ) : h.A0 m₁ * y - x0 m₁ = h.A0 m₂ * y - x0 m₂ := by
      obtain ⟨T₁,hT₁⟩ := tail_flat h1 y
      obtain ⟨T₂,hT₂⟩ := tail_flat h2 y
      let t := max T₁ T₂
      have e1 := hT₁ t (le_max_left _ _)
      have e2 := hT₂ t (le_max_right _ _)
      rw [heq] at e1
      linarith
    have h0 := hA 0
    have h1' := hA 1
    have hAeq : h.A0 m₁ = h.A0 m₂ := by linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact (h1.1.A0_lt h hlt).ne' hAeq
    · exact (h2.1.A0_lt h hgt).ne hAeq
  have A0_conv {m₁ m₂ m₃ lam : ℝ} (h1 : InS m₁) (h2 : InS m₂) (h3 : InS m₃)
      (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hτ : τ m₂ = (1 - lam) * τ m₁ + lam * τ m₃) :
      h.A0 m₂ = (1 - lam) * h.A0 m₁ + lam * h.A0 m₃ := by
    have hle (y : ℝ) : (h.A0 m₂ - ((1 - lam) * h.A0 m₁ + lam * h.A0 m₃)) * y ≤
        x0 m₂ - ((1 - lam) * x0 m₁ + lam * x0 m₃) := by
      obtain ⟨T₁,hT₁⟩ := tail_flat h1 y
      obtain ⟨T₂,hT₂⟩ := tail_flat h2 y
      obtain ⟨T₃,hT₃⟩ := tail_flat h3 y
      let t := max (max T₁ T₂) T₃
      have e1 := hT₁ t ((le_max_left T₁ T₂).trans (le_max_left _ _))
      have e2 := hT₂ t ((le_max_right T₁ T₂).trans (le_max_left _ _))
      have e3 := hT₃ t (le_max_right _ _)
      have hcomb : (1 - lam) • (t • v + τ m₁ • e) + lam • (t • v + τ m₃ • e) = t • v + τ m₂ • e := by
        calc (1 - lam) • (t • v + τ m₁ • e) + lam • (t • v + τ m₃ • e)
            = ((1 - lam) * t + lam * t) • v + ((1 - lam) * τ m₁ + lam * τ m₃) • e := by
              simp only [smul_add,smul_smul,add_smul]; abel
          _ = t • v + τ m₂ • e := by rw [← hτ]; congr 1; congr 1; ring
      have hcv := (h.convex y).2 (mem_univ (t • v + τ m₁ • e)) (mem_univ (t • v + τ m₃ • e))
        (sub_nonneg.mpr hlam1) hlam0 (by ring)
      rw [hcomb] at hcv
      simp only [smul_eq_mul] at hcv
      nlinarith
    let s := h.A0 m₂ - ((1 - lam) * h.A0 m₁ + lam * h.A0 m₃)
    let C := x0 m₂ - ((1 - lam) * x0 m₁ + lam * x0 m₃)
    have hs0 : s = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · have := hle ((|C| + 1) / s)
        rw [mul_div_cancel₀ _ hlt.ne] at this
        linarith [le_abs_self C]
      · have := hle ((|C| + 1) / s)
        rw [mul_div_cancel₀ _ hgt.ne'] at this
        linarith [le_abs_self C]
    linarith
  obtain ⟨mA,hmA0,hmAS⟩ := hv_unb 0
  obtain ⟨mB,hmBA,hmBS⟩ := hv_unb mA
  have hτ_ne : τ mB - τ mA ≠ 0 := sub_ne_zero.mpr fun heq => hmBA.ne (tau_inj hmBS hmAS heq)
  let α := (h.A0 mB - h.A0 mA) / (τ mB - τ mA)
  let β := h.A0 mA - α * τ mA
  have hα_ne : α ≠ 0 := div_ne_zero (sub_pos.mpr (hmBS.1.A0_lt h hmBA)).ne' hτ_ne
  have A0_affine {m : ℝ} (hm : InS m) : h.A0 m = α * τ m + β := by
    have hAB : h.A0 mA = α * τ mA + β ∧ h.A0 mB = α * τ mB + β := by
      refine ⟨by dsimp [β]; ring, ?_⟩
      dsimp [α,β]; field_simp [hτ_ne]; ring
    by_cases h1 : τ m = τ mA
    · rw [tau_inj hm hmAS h1]; exact hAB.1
    by_cases h2 : τ m = τ mB
    · rw [tau_inj hm hmBS h2]; exact hAB.2
    have hcol {x y z : ℝ} (hx : InS x) (hy : InS y) (hz : InS z) (hxy : τ x < τ y) (hyz : τ y < τ z) :
        (h.A0 y - h.A0 x) * (τ z - τ x) = (h.A0 z - h.A0 x) * (τ y - τ x) := by
      let lam := (τ y - τ x) / (τ z - τ x)
      have hd : 0 < τ z - τ x := sub_pos.mpr (hxy.trans hyz)
      have hlam0 : 0 ≤ lam := div_nonneg (sub_pos.mpr hxy).le hd.le
      have hlam1 : lam ≤ 1 := (div_le_one hd).mpr (by linarith)
      have hτe : τ y = (1 - lam) * τ x + lam * τ z := by dsimp [lam]; field_simp [hd.ne']; ring
      have hAe := A0_conv hx hy hz hlam0 hlam1 hτe
      dsimp [lam] at hAe
      have := congrArg ((τ z - τ x) * ·) hAe
      field_simp [hd.ne'] at this
      linarith
    rcases lt_or_gt_of_ne hτ_ne with hBA|hAB_lt
    · rcases lt_or_gt_of_ne h1 with hmA|hmA
      · rcases lt_or_gt_of_ne h2 with hmB|hmB
        · have hc := hcol hm hmBS hmAS hmB (by linarith)
          dsimp [α,β]; field_simp [hτ_ne]; nlinarith
        · have hc := hcol hmBS hm hmAS hmB hmA
          dsimp [α,β]; field_simp [hτ_ne]; nlinarith
      · have hc := hcol hmBS hmAS hm (by linarith) hmA
        dsimp [α,β]; field_simp [hτ_ne]; nlinarith
    · rcases lt_or_gt_of_ne h1 with hmA|hmA
      · have hc := hcol hm hmAS hmBS hmA (by linarith)
        dsimp [α,β]; field_simp [hτ_ne]; nlinarith
      · rcases lt_or_gt_of_ne h2 with hmB|hmB
        · have hc := hcol hmAS hm hmBS hmA hmB
          dsimp [α,β]; field_simp [hτ_ne]; nlinarith
        · have hc := hcol hmAS hmBS hm (by linarith) hmB
          dsimp [α,β]; field_simp [hτ_ne]; nlinarith
  obtain ⟨mHi,hmHi0,hmHiS⟩ := hv_unb 0
  have slope_e_eq {m : ℝ} (hm : InS m) (hmm : m < mHi) :
      (h.chart (by linarith : m < 1)).2.2 e = α := by
    have hm1 : m < 1 := by linarith
    let z := h.chart hm1
    have hz := h.chart_global hm1
    have hdir := h.dir_eval hm.1 hm1 hz
    rw [hm.2] at hdir
    have hineq {m' : ℝ} (hm' : InS m') (hm'1 : m' < 1) :
        0 ≤ (τ m' - τ m) * (z.2.2 e - α) := by
      let z' := h.chart hm'1
      have hz' := h.chart_global hm'1
      have hbound (y : ℝ) (hy : y < 1) :
          ((τ m' - τ m) * z.2.2 e - (h.A0 m' - h.A0 m)) * y ≤
            (x0 m - x0 m') - (τ m' - τ m) * ((1 - a) * z.2.1 e - m * z.2.2 e) := by
        have ht := hz y hy.ne z'.1
        have hdiff : z'.1 - z.1 = (x0 m' + h.coefB m' z' - (x0 m + h.coefB m z)) • v + (τ m' - τ m) • e := by
          rw [chart_pos hm hm1 hz,chart_pos hm' hm'1 hz',sub_smul,sub_smul]; abel
        have hcost : cost a m 1 y z (z'.1 - z.1) =
            (x0 m' + h.coefB m' z' - (x0 m + h.coefB m z)) +
              (τ m' - τ m) * ((1 - a) * z.2.1 e + (y - m) * z.2.2 e) := by
          rw [hdiff]; unfold cost
          simp only [col,if_pos hy,map_add,map_smul,smul_eq_mul]
          dsimp only [z]
          rw [hdir.2,mul_zero,zero_add]
          have h1v : (1 - a) * ((x0 m' + h.coefB m' z' - (x0 m + h.coefB m (h.chart hm1))) *
              (h.chart hm1).2.1 v) = x0 m' + h.coefB m' z' - (x0 m + h.coefB m (h.chart hm1)) := by
            calc _ = (x0 m' + h.coefB m' z' - (x0 m + h.coefB m (h.chart hm1))) *
                ((1 - a) * (h.chart hm1).2.1 v) := by ring
              _ = _ := by rw [hdir.1,mul_one]
          linarith
        have hL1 := h.low_eq hm1 hz hy
        have hL2 := h.low_eq hm'1 hz' hy
        rw [hm.1.coefA_eq h hm1 hz] at hL1
        rw [hm'.1.coefA_eq h hm'1 hz'] at hL2
        rw [hcost,hL1,hL2] at ht
        linarith
      let S := (τ m' - τ m) * z.2.2 e - (h.A0 m' - h.A0 m)
      let C := (x0 m - x0 m') - (τ m' - τ m) * ((1 - a) * z.2.1 e - m * z.2.2 e)
      have hS_nn : 0 ≤ S := by
        by_contra! hneg
        let y := min 0 ((|C| + 1) / S) - 1
        have hy1 : y < 1 := by dsimp [y]; linarith [min_le_left 0 ((|C| + 1) / S)]
        have hy2 : y < (|C| + 1) / S := by dsimp [y]; linarith [min_le_right 0 ((|C| + 1) / S)]
        have hmul : |C| + 1 < S * y := by
          have := mul_lt_mul_of_neg_left hy2 hneg
          rwa [mul_div_cancel₀ _ hneg.ne] at this
        linarith [hbound y hy1, le_abs_self C]
      have hAdiff : h.A0 m' - h.A0 m = α * (τ m' - τ m) := by
        rw [A0_affine hm',A0_affine hm]; ring
      dsimp [S] at hS_nn
      linarith
    obtain ⟨mLo,hmLo,hmLoS⟩ := hv_unb m
    have h1 := hineq hmHiS (by linarith)
    have h2 := hineq hmLoS (by linarith)
    have hA1 : α * (τ mHi - τ m) < 0 := by
      have := hm.1.A0_lt h hmm
      rw [A0_affine hmHiS,A0_affine hm] at this; linarith
    have hA2 : 0 < α * (τ mLo - τ m) := by
      have := hmLoS.1.A0_lt h hmLo
      rw [A0_affine hmLoS,A0_affine hm] at this; linarith
    rcases lt_or_gt_of_ne hα_ne with hαn|hαp
    · have ht1 : 0 < τ mHi - τ m := by nlinarith only [hαn,hA1]
      have ht2 : τ mLo - τ m < 0 := by nlinarith only [hαn,hA2]
      have hg1 : 0 ≤ z.2.2 e - α := nonneg_of_mul_nonneg_right h1 ht1
      have hg2 : z.2.2 e - α ≤ 0 := nonpos_of_mul_nonneg_right h2 ht2
      linarith only [hg1,hg2]
    · have ht1 : τ mHi - τ m < 0 := by nlinarith only [hαp,hA1]
      have ht2 : 0 < τ mLo - τ m := by nlinarith only [hαp,hA2]
      have hg1 : z.2.2 e - α ≤ 0 := nonpos_of_mul_nonneg_right h1 ht1
      have hg2 : 0 ≤ z.2.2 e - α := nonneg_of_mul_nonneg_right h2 ht2
      linarith only [hg1,hg2]
  let Amax := max |h.A0 mHi| |h.K 1 - h.K 0|
  let R := (Amax + |β|) / |α|
  have hαabs : 0 < |α| := abs_pos.mpr hα_ne
  have hτ_bdd {m : ℝ} (hm : InS m) (hmm : m < mHi) : |τ m| ≤ R := by
    have h1 : h.A0 mHi < h.A0 m := hm.1.A0_lt h hmm
    have h2 : h.A0 m ≤ h.K 1 - h.K 0 := h.A0_le_K hm.1 (hmm.trans hmHi0)
    have hAabs : |h.A0 m| ≤ Amax := by
      rw [abs_le]; constructor
      · linarith only [h1, neg_abs_le (h.A0 mHi), le_max_left |h.A0 mHi| |h.K 1 - h.K 0|]
      · linarith only [h2, le_abs_self (h.K 1 - h.K 0), le_max_right |h.A0 mHi| |h.K 1 - h.K 0|]
    have hτeq : |α| * |τ m| = |h.A0 m - β| := by
      rw [← abs_mul,show h.A0 m - β = α * τ m by linarith only [A0_affine hm]]
    rw [le_div_iff₀ hαabs,mul_comm,hτeq]
    calc |h.A0 m - β| ≤ |h.A0 m| + |β| := abs_sub _ _
      _ ≤ Amax + |β| := by linarith only [hAabs]
  let D (m : ℝ) : ℝ := a * h.lBase 0 + (1 - a) * h.hBase 2 + a * (h.V m - m * h.A0 m)
  let Φ (s : ℝ) : ℝ := a * L 0 (s • e) + (1 - a) * L 2 (s • e)
  have hD_inc {m : ℝ} (hm : InS m) (hmm : m < mHi) : D mHi < D m := by
    have hq_big : m < mHi + 1 := by linarith only [hmm]
    have hlt := h.val_lt (lt_add_one mHi) hq_big (lt_add_one mHi) hmm.ne'
      (h.chart_global (lt_add_one mHi)) (h.chart_global hq_big)
    rw [h.val_eq (lt_add_one mHi) (h.chart_global _),h.val_eq hq_big (h.chart_global _),
      hm.1.coefA_eq h hq_big (h.chart_global hq_big)] at hlt
    have hAgt : h.A0 mHi < h.A0 m := hm.1.A0_lt h hmm
    have hstep : 0 < (h.V m - m * h.A0 m) - (h.V mHi - mHi * h.A0 mHi) := by
      nlinarith only [hlt,hAgt,hmHi0]
    have ha := h.pos
    dsimp [D]; nlinarith only [hstep,ha]
  have hΦ_ge {m : ℝ} (hm : InS m) (hmm : m < mHi) (s : ℝ) :
      D m + (-a * m * α) * (s - τ m) ≤ Φ s := by
    have hm1 : m < 1 := by linarith only [hmm,hmHi0]
    let z := h.chart hm1
    have hz := h.chart_global hm1
    have hdir := h.dir_eval hm.1 hm1 hz
    rw [hm.2] at hdir
    have hse : z.2.2 e = α := slope_e_eq hm hmm
    have ht0 := hz 0 (by norm_num) (s • e)
    have ht2 := hz 2 (by norm_num) (s • e)
    have hcomb : a * (L 0 z.1 + cost a m 1 0 z (s • e - z.1)) +
        (1 - a) * (L 2 z.1 + cost a m 1 2 z (s • e - z.1)) ≤ Φ s := by
      have h1 := mul_le_mul_of_nonneg_left ht0 h.pos.le
      have h2 := mul_le_mul_of_nonneg_left ht2 (sub_pos.mpr h.lt).le
      dsimp [Φ]; linarith only [h1,h2]
    have hdiff : s • e - z.1 = (-(x0 m + h.coefB m z)) • v + (s - τ m) • e := by
      rw [chart_pos hm hm1 hz,neg_smul,sub_smul]; abel
    have hlin : a * cost a m 1 0 z (s • e - z.1) + (1 - a) * cost a m 1 2 z (s • e - z.1) =
        (-a * m * α) * (s - τ m) := by
      unfold cost
      simp only [col,if_pos (by norm_num : (0 : ℝ) < 1),if_neg (by norm_num : ¬ (2 : ℝ) < 1),
        zero_sub,zero_mul,add_zero]
      have hz2 : z.2.2 (s • e - z.1) = (s - τ m) * α := by
        rw [hdiff,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
        dsimp only [z]
        rw [hdir.2,hse,mul_zero,zero_add]
      rw [hz2]; ring
    have hval : a * L 0 z.1 + (1 - a) * L 2 z.1 = D m := by
      have hL0 := h.low_eq hm1 hz (by norm_num : (0 : ℝ) < 1)
      have hL2 := h.high_eq hm1 hz (by norm_num : (1 : ℝ) < 2)
      have hV := h.val_eq hm1 hz
      unfold Test.val at hV
      rw [hm.1.coefA_eq h hm1 hz] at hV
      have ha0 : a ≠ 0 := h.pos.ne'
      have hVmul : a * h.V m = a * (h.A0 m * m) + a * h.coefB m z + (1 - a) * h.coefC 1 z := by
        have := congrArg (a * ·) hV
        field_simp at this; linarith only [this]
      rw [hL0,hL2]; dsimp [D]; linarith only [hVmul]
    linarith only [hcomb,hlin,hval]
  let sStar := if 0 < α then R + 1 else -(R + 1)
  have hkill {m : ℝ} (hm : InS m) (hmm : m < mHi) :
      D mHi + a * |α| * (-m) ≤ Φ sStar := by
    have h1 := hΦ_ge hm hmm sStar
    have h2 := hD_inc hm hmm
    have h3 := abs_le.mp (hτ_bdd hm hmm)
    have hm0 : m < 0 := hmm.trans hmHi0
    have ha := h.pos
    have hterm : a * |α| * (-m) ≤ (-a * m * α) * (sStar - τ m) := by
      rcases lt_or_gt_of_ne hα_ne with hαn|hαp
      · have hs : sStar = -(R + 1) := if_neg (not_lt.mpr hαn.le)
        rw [hs,abs_of_neg hαn]
        have hpos : 0 < a * (-m) * (-α) := mul_pos (mul_pos ha (neg_pos.mpr hm0)) (neg_pos.mpr hαn)
        have hge : 1 ≤ -(-(R + 1) - τ m) := by linarith only [h3.1]
        have hprod := mul_le_mul_of_nonneg_left hge hpos.le
        linarith only [hprod]
      · have hs : sStar = R + 1 := if_pos hαp
        rw [hs,abs_of_pos hαp]
        have hpos : 0 < a * (-m) * α := mul_pos (mul_pos ha (neg_pos.mpr hm0)) hαp
        have hge : 1 ≤ R + 1 - τ m := by linarith only [h3.2]
        have hprod := mul_le_mul_of_nonneg_left hge hpos.le
        linarith only [hprod]
    linarith only [h1,h2,hterm]
  have hden : 0 < a * |α| := mul_pos h.pos hαabs
  obtain ⟨m,hm_lt,hmS⟩ := hv_unb (min mHi (-((Φ sStar - D mHi + 1) / (a * |α|))))
  have hmm : m < mHi := hm_lt.trans_le (min_le_left _ _)
  have hmbig : (Φ sStar - D mHi + 1) / (a * |α|) < -m := by
    have := hm_lt.trans_le (min_le_right _ _); linarith only [this]
  have hgt : Φ sStar - D mHi + 1 < a * |α| * (-m) := by
    have := (div_lt_iff₀ hden).mp hmbig; linarith only [this]
  linarith only [hkill hmS hmm,hgt]

/-- No finite convex surrogate on `ℝ^d` (`d ≤ 2`) identifies or calibrates `CVaR_a`
on all integrable real laws. -/
theorem full_space_impossible {a : ℝ} (ha : 0 < a) (hb : a < 1) {d : ℕ} (hd : d ≤ 2) :
    ¬ ∃ (L : Loss ℝ (Coord d)) (ψ : ↥(univ : Set (Coord d)) → ℝ),
      Observation.Valid Observation.allLaws univ L ∧
      (Observation.identified Observation.allLaws (Shortfall.cvar a) (Observation.riskAt univ L) ψ ∨
        Observation.calibrated Observation.allLaws (Shortfall.cvar a) (Observation.riskAt univ L) ψ) := by
  rintro ⟨L,ψ,⟨⟨_,_,hLconv⟩,_⟩,hcrit⟩
  let π : E →ₗ[ℝ] Coord d :=
    { toFun := fun w i => w (Fin.castLE hd i)
      map_add' := fun u v => rfl
      map_smul' := fun r u => rfl }
  have hsur : Function.Surjective π := by
    intro u
    refine ⟨fun j => if hj : j.1 < d then u ⟨j.1,hj⟩ else 0, ?_⟩
    ext i; simp [π,i.2]
  let L' : Loss ℝ E := fun y w => L y (π w)
  let ψ' : E → ℝ := fun w => ψ ⟨π w,mem_univ _⟩
  have hconv : ConvexLoss L' := by
    intro y
    refine ⟨convex_univ,fun u _ v _ c₁ c₂ hc₁ hc₂ hc => ?_⟩
    simpa only [L',map_add,map_smul] using (hLconv y).2 (mem_univ (π u)) (mem_univ (π v)) hc₁ hc₂ hc
  have htest : Test a L' ψ' := by
    apply of_real ha hb hconv
    rcases hcrit with hi|hc
    · left
      intro μ hμ
      obtain ⟨⟨u,hu⟩,hopt⟩ := hi μ hμ
      obtain ⟨w₀,hw₀⟩ := hsur u.1
      refine ⟨⟨w₀,fun w => ?_⟩,fun w hw => ?_⟩
      · simpa only [Observation.riskAt,L',hw₀] using hu ⟨π w,mem_univ _⟩
      · apply hopt ⟨π w,mem_univ _⟩
        intro z
        obtain ⟨w',hw'⟩ := hsur z.1
        simpa only [Observation.riskAt,L',hw'] using hw w'
    · right
      intro μ hμ
      obtain ⟨⟨B,hB⟩,hcal⟩ := hc μ hμ
      refine ⟨⟨B,?_⟩,fun ε hε => ?_⟩
      · rintro _ ⟨w,rfl⟩
        exact hB ⟨⟨π w,mem_univ _⟩,rfl⟩
      · obtain ⟨u,δ,hδ,hgap⟩ := hcal ε hε
        obtain ⟨w₀,hw₀⟩ := hsur u.1
        refine ⟨w₀,δ,hδ,fun w hmem => ?_⟩
        simpa only [Observation.riskAt,L',hw₀] using hgap ⟨π w,mem_univ _⟩ hmem
  exact htest.impossible

/-- Exact full-space convex surrogate dimension of `CVaR_a` on all integrable real laws is 3. -/
theorem full_space_exact {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    Observation.Fits Observation.allLaws (Shortfall.cvar a) (univ : Set (Baseline.Space (Vector (Fin 1)))) ∧
    finrank ℝ (Baseline.Space (Vector (Fin 1))) = 3 ∧
    ∀ d, (∃ (L : Loss ℝ (Coord d)) (ψ : ↥(univ : Set (Coord d)) → ℝ),
      Observation.Valid Observation.allLaws univ L ∧
      (Observation.identified Observation.allLaws (Shortfall.cvar a) (Observation.riskAt univ L) ψ ∨
        Observation.calibrated Observation.allLaws (Shortfall.cvar a) (Observation.riskAt univ L) ψ)) →
      3 ≤ d := by
  refine ⟨(Baseline.three ha hb).1,(Baseline.three ha hb).2,fun d h => ?_⟩
  by_contra! hlt
  exact full_space_impossible ha hb (Nat.lt_succ_iff.mp hlt) h

end ConvexReports.Targets.Plane
