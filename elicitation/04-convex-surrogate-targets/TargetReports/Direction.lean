import TargetReports.Curve

/-! # Ray parametrization and the two-direction bound

At every generic mean, moving the cutoff moves the optimal report along a
single line parameterized by the strictly growing low intercept. Because
low supporting slopes range over all arbitrarily negative outcomes, every
ray direction lies in a common half-space for every other generic chart's
second form. Pure two-dimensional linear algebra leaves at most two ray
directions, so one direction occurs at arbitrarily negative generic means. -/

noncomputable section
open Set Module Filter Topology
open scoped Classical
namespace ConvexReports.Targets.Plane

variable {a m n q q₁ q₂ : ℝ} {L : Loss ℝ E} {ψ : E → ℝ}

def Test.dir (h : Test a L ψ) (m : ℝ) : E :=
  ((h.chart_global (lt_add_one m)).iso h (lt_add_one m)).symm ((1 - a)⁻¹, 0)

theorem Test.dir_z0 (h : Test a L ψ) (m : ℝ) :
    (1 - a) * (h.chart (lt_add_one m)).2.1 (h.dir m) = 1 ∧
      (h.chart (lt_add_one m)).2.2 (h.dir m) = 0 := by
  have heq := ((h.chart_global (lt_add_one m)).iso h (lt_add_one m)).apply_symm_apply ((1 - a)⁻¹, 0)
  change ((h.chart (lt_add_one m)).2.1 (h.dir m), (h.chart (lt_add_one m)).2.2 (h.dir m)) =
    ((1 - a)⁻¹, 0) at heq
  obtain ⟨h1,h2⟩ := Prod.mk.inj heq
  have ha1 : 1 - a ≠ 0 := (sub_pos.mpr h.lt).ne'
  exact ⟨by rw [h1,mul_inv_cancel₀ ha1], h2⟩

theorem Test.chart_diff_eval (h : Test a L ψ) (hg : h.Good m) (hmq₁ : m < q₁) (hmq₂ : m < q₂)
    {z₁ z₂ : Chart} (hz₁ : Global a m q₁ L z₁) (hz₂ : Global a m q₂ L z₂) :
    (1 - a) * z₁.2.1 (z₂.1 - z₁.1) = h.coefB m z₂ - h.coefB m z₁ ∧
      z₁.2.2 (z₂.1 - z₁.1) = 0 := by
  let x₀ := m - 1
  let x₁ := (m + min q₁ q₂) / 2
  let x₂ := max q₁ q₂ + 1
  have h₀ : x₀ < m := by dsimp [x₀]; linarith
  have h₁ : m < x₁ := by dsimp [x₁]; linarith [lt_min hmq₁ hmq₂]
  have hqm : x₁ < min q₁ q₂ := by dsimp [x₁]; linarith [lt_min hmq₁ hmq₂]
  have hq1 : x₁ < q₁ := hqm.trans_le (min_le_left _ _)
  have hq2 : x₁ < q₂ := hqm.trans_le (min_le_right _ _)
  have h₂1 : q₁ < x₂ := by dsimp [x₂]; linarith [le_max_left q₁ q₂]
  have h₂2 : q₂ < x₂ := by dsimp [x₂]; linarith [le_max_right q₁ q₂]
  let y₀ := triY x₀ x₁ x₂
  let p₀ := triLaw h.pos h.lt h₀ h₁
  have hp₀ := triLaw_pos h.pos h.lt h₀ h₁
  have hy₁ : ∀ k, y₀ k ≠ q₁ := triY_ne ((h₀.trans h₁).trans hq1) hq1 h₂1
  have hy₂ : ∀ k, y₀ k ≠ q₂ := triY_ne ((h₀.trans h₁).trans hq2) hq2 h₂2
  have hs₁ : stat a m q₁ y₀ p₀.val = 0 := triLaw_stat h.pos h.lt h₀ h₁ hq1 h₂1
  have hs₂ : stat a m q₂ y₀ p₀.val = 0 := triLaw_stat h.pos h.lt h₀ h₁ hq2 h₂2
  have hreq : risk (L ∘ y₀) p₀.val z₁.1 = risk (L ∘ y₀) p₀.val z₂.1 :=
    le_antisymm (hz₁.best hy₁ hs₁ z₂.1) (hz₂.best hy₂ hs₂ z₁.1)
  have hlin : ∑ k : Fin 3, p₀.val k * cost a m q₁ (y₀ k) z₁ (z₂.1 - z₁.1) = 0 := by
    have hf1 : (∑ k, p₀.val k * (col a m q₁ (y₀ k)).1) = (stat a m q₁ y₀ p₀.val).1 := by
      simp [stat_apply,Prod.fst_sum]
    have hf2 : (∑ k, p₀.val k * (col a m q₁ (y₀ k)).2) = (stat a m q₁ y₀ p₀.val).2 := by
      simp [stat_apply,Prod.snd_sum]
    simp only [cost,mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul,hf1,hf2,hs₁]
    simp
  have hle (k : Fin 3) (_ : k ∈ Finset.univ) :
      p₀.val k * (L (y₀ k) z₁.1 + cost a m q₁ (y₀ k) z₁ (z₂.1 - z₁.1)) ≤
        p₀.val k * L (y₀ k) z₂.1 :=
    mul_le_mul_of_nonneg_left (hz₁ (y₀ k) (hy₁ k) z₂.1) (hp₀ k).le
  have hsum : ∑ k : Fin 3, p₀.val k * (L (y₀ k) z₁.1 + cost a m q₁ (y₀ k) z₁ (z₂.1 - z₁.1)) =
      ∑ k : Fin 3, p₀.val k * L (y₀ k) z₂.1 := by
    simp only [mul_add,Finset.sum_add_distrib,hlin,add_zero]
    exact hreq
  have ht (k : Fin 3) : L (y₀ k) z₁.1 + cost a m q₁ (y₀ k) z₁ (z₂.1 - z₁.1) = L (y₀ k) z₂.1 :=
    mul_left_cancel₀ (hp₀ k).ne' ((Finset.sum_eq_sum_iff_of_le hle).mp hsum k (Finset.mem_univ k))
  have ht0 := ht 0
  have ht1 := ht 1
  have hA1 := hg.coefA_eq h hmq₁ hz₁
  have hA2 := hg.coefA_eq h hmq₂ hz₂
  have hL01 := h.low_eq hmq₁ hz₁ ((h₀.trans h₁).trans hq1)
  have hL02 := h.low_eq hmq₂ hz₂ ((h₀.trans h₁).trans hq2)
  have hL11 := h.low_eq hmq₁ hz₁ hq1
  have hL12 := h.low_eq hmq₂ hz₂ hq2
  simp only [y₀,triY,Matrix.cons_val_zero,Matrix.cons_val_one,cost,col,
    if_pos ((h₀.trans h₁).trans hq1),if_pos hq1] at ht0 ht1
  rw [hL01,hL02,hA1,hA2] at ht0
  rw [hL11,hL12,hA1,hA2] at ht1
  have hx10 : x₁ - x₀ ≠ 0 := (sub_pos.mpr (h₀.trans h₁)).ne'
  have h2 : z₁.2.2 (z₂.1 - z₁.1) = 0 := by
    have hmul : (x₁ - x₀) * z₁.2.2 (z₂.1 - z₁.1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hx10
  exact ⟨by rw [h2] at ht0; linarith, h2⟩

theorem Test.ray_eq (h : Test a L ψ) (hg : h.Good m) (hmq : m < q)
    {z : Chart} (hz : Global a m q L z) :
    z.1 - (h.chart (lt_add_one m)).1 =
      (h.coefB m z - h.coefB m (h.chart (lt_add_one m))) • h.dir m := by
  let z₀ := h.chart (lt_add_one m)
  have hz₀ := h.chart_global (lt_add_one m)
  obtain ⟨h1,h2⟩ := h.chart_diff_eval hg (lt_add_one m) hmq hz₀ hz
  obtain ⟨hd1,hd2⟩ := h.dir_z0 m
  apply (hz₀.iso h (lt_add_one m)).injective
  have ha1 : 1 - a ≠ 0 := (sub_pos.mpr h.lt).ne'
  change (z₀.2.1 (z.1 - z₀.1), z₀.2.2 (z.1 - z₀.1)) =
    (z₀.2.1 ((h.coefB m z - h.coefB m z₀) • h.dir m),
      z₀.2.2 ((h.coefB m z - h.coefB m z₀) • h.dir m))
  ext
  · simp only [map_smul,smul_eq_mul]
    apply mul_left_cancel₀ ha1
    dsimp only [z₀]
    rw [h1,← mul_assoc,mul_comm (1 - a),mul_assoc,hd1,mul_one]
  · simp only [map_smul,smul_eq_mul]
    dsimp only [z₀]; rw [h2,hd2,mul_zero]

theorem Test.dir_eval (h : Test a L ψ) (hg : h.Good m) (hmq : m < q)
    {z : Chart} (hz : Global a m q L z) :
    (1 - a) * z.2.1 (h.dir m) = 1 ∧ z.2.2 (h.dir m) = 0 := by
  have hmq' : m < q + 1 := by linarith
  let z' := h.chart hmq'
  have hz' := h.chart_global hmq'
  obtain ⟨h1,h2⟩ := h.chart_diff_eval hg hmq hmq' hz hz'
  obtain ⟨δ,hδ,hgr⟩ := h.coefB_growth hg
  have hBpos : 0 < h.coefB m z' - h.coefB m z := by
    have := hgr q (q + 1) z z' hmq (lt_add_one q) hz hz'
    linarith
  have hdiff : z'.1 - z.1 = (h.coefB m z' - h.coefB m z) • h.dir m := by
    have hr1 := h.ray_eq hg hmq hz
    have hr2 := h.ray_eq hg hmq' hz'
    calc z'.1 - z.1 = (z'.1 - (h.chart (lt_add_one m)).1) - (z.1 - (h.chart (lt_add_one m)).1) := by abel
      _ = (h.coefB m z' - h.coefB m (h.chart (lt_add_one m))) • h.dir m -
            (h.coefB m z - h.coefB m (h.chart (lt_add_one m))) • h.dir m := by rw [hr1,hr2]
      _ = (h.coefB m z' - h.coefB m z) • h.dir m := by rw [← sub_smul]; congr 1; ring
  dsimp only [z'] at hdiff hBpos
  rw [hdiff,map_smul] at h1 h2
  simp only [smul_eq_mul] at h1 h2
  refine ⟨?_, (mul_eq_zero.mp h2).resolve_left hBpos.ne'⟩
  have hmul : (h.coefB m (h.chart hmq') - h.coefB m z) * ((1 - a) * z.2.1 (h.dir m)) =
      (h.coefB m (h.chart hmq') - h.coefB m z) * 1 := by linarith
  exact mul_left_cancel₀ hBpos.ne' hmul

theorem Test.support_dir_le (h : Test a L ψ) (hg : h.Good m) {y : ℝ} {w : E} {g : Dual ℝ E}
    (hsup : ∀ w', L y w + g (w' - w) ≤ L y w') : g (h.dir m) ≤ 1 := by
  by_contra! hgt
  obtain ⟨δ,hδ,hgr⟩ := h.coefB_growth hg
  let z₀ := h.chart (lt_add_one m)
  have hz₀ := h.chart_global (lt_add_one m)
  let C := h.lBase y + h.A0 m * y + h.coefB m z₀ - L y w - g (z₀.1 - w)
  let D := m + 1 + (|C| + 1) / (δ * (g (h.dir m) - 1))
  let q := max (max y (m + 1)) D + 1
  have hq_y : y < q := by dsimp [q]; linarith [le_max_left y (m + 1), le_max_left (max y (m + 1)) D]
  have hq_m1 : m + 1 < q := by dsimp [q]; linarith [le_max_right y (m + 1), le_max_left (max y (m + 1)) D]
  have hq_big : (|C| + 1) / (δ * (g (h.dir m) - 1)) < q - (m + 1) := by
    dsimp [q,D]; linarith [le_max_right (max y (m + 1)) D]
  have hmq : m < q := by linarith
  let zq := h.chart hmq
  have hzq := h.chart_global hmq
  have hB : δ * (q - (m + 1)) ≤ h.coefB m zq - h.coefB m z₀ :=
    hgr (m + 1) q z₀ zq (lt_add_one m) hq_m1 hz₀ hzq
  have h1 := hsup zq.1
  have hL := h.low_eq hmq hzq hq_y
  rw [hg.coefA_eq h hmq hzq] at hL
  have hray := h.ray_eq hg hmq hzq
  have hsub : zq.1 - w = (zq.1 - z₀.1) + (z₀.1 - w) := by abel
  rw [hsub,map_add,hray,map_smul,smul_eq_mul,hL] at h1
  have hprod : (h.coefB m zq - h.coefB m z₀) * (g (h.dir m) - 1) ≤ C := by dsimp [C]; linarith
  have hpos : 0 < δ * (g (h.dir m) - 1) := mul_pos hδ (sub_pos.mpr hgt)
  have hgt2 : |C| + 1 < (δ * (q - (m + 1))) * (g (h.dir m) - 1) := by
    have := (div_lt_iff₀ hpos).mp hq_big
    nlinarith
  have hle2 : (δ * (q - (m + 1))) * (g (h.dir m) - 1) ≤ (h.coefB m zq - h.coefB m z₀) * (g (h.dir m) - 1) :=
    mul_le_mul_of_nonneg_right hB (sub_pos.mpr hgt).le
  linarith [le_abs_self C]

theorem Test.dir_bounds (h : Test a L ψ) (n : ℝ) (hgm : h.Good m) :
    (1 - a) * (h.chart (lt_add_one n)).2.1 (h.dir m) ≤ 1 ∧
      0 ≤ (h.chart (lt_add_one n)).2.2 (h.dir m) := by
  let z := h.chart (lt_add_one n)
  have hz := h.chart_global (lt_add_one n)
  have hlow (y : ℝ) (hy : y < n + 1) :
      (1 - a) * z.2.1 (h.dir m) + (y - n) * z.2.2 (h.dir m) ≤ 1 := by
    let g : Dual ℝ E := (1 - a) • z.2.1.toLinearMap + (y - n) • z.2.2.toLinearMap
    have hsup : ∀ w', L y z.1 + g (w' - z.1) ≤ L y w' := fun w' => by
      have ht := hz y hy.ne w'
      simpa only [cost,col,if_pos hy,g,LinearMap.add_apply,LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe,smul_eq_mul] using ht
    simpa [g] using h.support_dir_le hgm hsup
  refine ⟨by simpa using hlow n (lt_add_one n), ?_⟩
  by_contra! hneg
  let yB := n + (2 - (1 - a) * z.2.1 (h.dir m)) / z.2.2 (h.dir m)
  let y := min n yB - 1
  have hy : y < n + 1 := by dsimp [y]; linarith [min_le_left n yB]
  have hy2 : y < yB := by dsimp [y]; linarith [min_le_right n yB]
  have hmul : (2 - (1 - a) * z.2.1 (h.dir m)) < (y - n) * z.2.2 (h.dir m) := by
    have hlt : y - n < (2 - (1 - a) * z.2.1 (h.dir m)) / z.2.2 (h.dir m) := by dsimp [yB] at hy2; linarith
    have := mul_lt_mul_of_neg_right hlt hneg
    rwa [div_mul_cancel₀ _ hneg.ne] at this
  linarith [hlow y hy]

theorem two_directions {v : Fin 3 → E} {g f : Fin 3 → Dual ℝ E}
    (hg0 : ∀ i, g i ≠ 0) (hgv : ∀ i, g i (v i) = 0) (hgnn : ∀ i j, 0 ≤ g i (v j))
    (hf1 : ∀ i, f i (v i) = 1) (hfl : ∀ i j, f i (v j) ≤ 1) :
    ∃ i j : Fin 3, i ≠ j ∧ v i = v j := by
  by_contra! hne
  have hv0 (i : Fin 3) : v i ≠ 0 := by
    intro h0; have := hf1 i; rw [h0,map_zero] at this; norm_num at this
  have hcol_neg {i j : Fin 3} (hij : i ≠ j) {r : ℝ} (hr : v i = r • v j) : r < 0 := by
    have hr0 : r ≠ 0 := by intro h0; rw [h0,zero_smul] at hr; exact hv0 i hr
    by_contra! hpos
    have hrp : 0 < r := lt_of_le_of_ne hpos hr0.symm
    have h1 : r ≤ 1 := by have := hfl j i; rw [hr,map_smul,smul_eq_mul,hf1 j,mul_one] at this; exact this
    have h2 : 1 ≤ r := by
      have hfi : 1 = r * f i (v j) := by have := hf1 i; rw [hr,map_smul,smul_eq_mul] at this; exact this.symm
      nlinarith [hfl i j]
    have hr1 : r = 1 := le_antisymm h1 h2
    rw [hr1,one_smul] at hr
    exact hne i j hij hr
  have hspan_zero {i j : Fin 3} (hnc : ∀ r : ℝ, v j ≠ r • v i) {φ : Dual ℝ E}
      (h1 : φ (v i) = 0) (h2 : φ (v j) = 0) : φ = 0 := by
    have hli : LinearIndependent ℝ ![v i, v j] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hc
      have hc1 : c 1 = 0 := by
        by_contra h10
        have heq : v j = (-(c 0 / c 1)) • v i := by
          have : c 1 • v j = (-c 0) • v i := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hc
          calc v j = (c 1)⁻¹ • (c 1 • v j) := by rw [smul_smul,inv_mul_cancel₀ h10,one_smul]
            _ = (c 1)⁻¹ • ((-c 0) • v i) := by rw [this]
            _ = (-(c 0 / c 1)) • v i := by rw [smul_smul]; congr 1; ring
        exact hnc _ heq
      have hc0 : c 0 = 0 := by
        rw [hc1,zero_smul,add_zero] at hc
        exact (smul_eq_zero.mp hc).resolve_right (hv0 i)
      intro k; fin_cases k; exact hc0; exact hc1
    have htop : Submodule.span ℝ (range ![v i, v j]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli]
      simp [E,Coord,Vector]
    apply LinearMap.ext; intro w
    change φ w = 0
    have hw : w ∈ Submodule.span ℝ (range ![v i, v j]) := htop ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ (map_zero φ) (fun x y _ _ hx hy => by rw [map_add,hx,hy,add_zero])
      (fun r x _ hx => by rw [map_smul,hx,smul_zero]) hw
    rintro _ ⟨k,rfl⟩
    fin_cases k; exact h1; exact h2
  have hnc (i j : Fin 3) (hij : i ≠ j) : ∀ r : ℝ, v i ≠ r • v j := by
    intro r hr
    have hrn := hcol_neg hij hr
    have hk_ex : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by fin_cases i <;> fin_cases j <;> decide
    obtain ⟨k,hki,hkj⟩ := hk_ex
    have hgkj : g k (v j) = 0 := by
      have h1 := hgnn k j
      have h2 := hgnn k i
      rw [hr,map_smul,smul_eq_mul] at h2
      nlinarith
    have hvk_col : ∃ s : ℝ, v k = s • v j := by
      by_contra! hnot
      exact hg0 k (hspan_zero hnot hgkj (hgv k))
    obtain ⟨s,hs⟩ := hvk_col
    have hsn := hcol_neg hkj hs
    have hki_eq : v k = (s / r) • v i := by
      rw [hr,smul_smul,div_mul_cancel₀ _ hrn.ne,hs]
    have hsr_neg := hcol_neg hki hki_eq
    have hsr_pos : 0 < s / r := div_pos_of_neg_of_neg hsn hrn
    linarith
  have hdep : ¬ LinearIndependent ℝ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp [E,Coord,Vector] at this
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c,hc_sum,i₀,hi₀⟩ := hdep
  have hsum3 : c 0 • v 0 + c 1 • v 1 + c 2 • v 2 = 0 := by
    simpa [Fin.sum_univ_three] using hc_sum
  have htwo {i j : Fin 3} (hij : i ≠ j) (h0 : c i • v i + c j • v j = 0)
      (hne' : c i ≠ 0 ∨ c j ≠ 0) : False := by
    have hci : c i ≠ 0 := by
      rcases hne' with h|h
      · exact h
      · intro h0'; rw [h0',zero_smul,zero_add] at h0
        exact h ((smul_eq_zero.mp h0).resolve_right (hv0 j))
    have hcol : v i = (-(c j / c i)) • v j := by
      have : c i • v i = (-c j) • v j := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
      calc v i = (c i)⁻¹ • (c i • v i) := by rw [smul_smul,inv_mul_cancel₀ hci,one_smul]
        _ = (c i)⁻¹ • ((-c j) • v j) := by rw [this]
        _ = (-(c j / c i)) • v j := by rw [smul_smul]; congr 1; ring
    exact hnc i j hij _ hcol
  have hall_ne (i : Fin 3) : c i ≠ 0 := by
    intro hci
    have hne_other : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
      fin_cases i₀; exact Or.inl hi₀; exact Or.inr (Or.inl hi₀); exact Or.inr (Or.inr hi₀)
    fin_cases i
    · change c 0 = 0 at hci; rw [hci,zero_smul,zero_add] at hsum3
      exact htwo (by decide) hsum3 (by tauto)
    · change c 1 = 0 at hci; rw [hci,zero_smul,add_zero] at hsum3
      exact htwo (by decide) hsum3 (by tauto)
    · change c 2 = 0 at hci; rw [hci,zero_smul,add_zero] at hsum3
      exact htwo (by decide) hsum3 (by tauto)
  have hkill {a1 a2 a3 : ℝ} {i j k : Fin 3} (hij : i ≠ j)
      (hs : a1 • v i + a2 • v j + a3 • v k = 0) (ha1 : 0 < a1) (ha2 : 0 < a2) : False := by
    have hap := congrArg (g k) hs
    simp only [map_add,map_smul,smul_eq_mul,hgv k,mul_zero,add_zero,map_zero] at hap
    exact hg0 k (hspan_zero (hnc j i hij.symm)
      (by nlinarith [hgnn k i, hgnn k j]) (by nlinarith [hgnn k i, hgnn k j]))
  have hneg3 : (-c 0) • v 0 + (-c 1) • v 1 + (-c 2) • v 2 = 0 := by
    simp only [neg_smul]; rw [← neg_add,← neg_add,hsum3,neg_zero]
  rcases lt_or_gt_of_ne (hall_ne 0) with h0|h0 <;>
  rcases lt_or_gt_of_ne (hall_ne 1) with h1|h1 <;>
  rcases lt_or_gt_of_ne (hall_ne 2) with h2|h2
  · exact hkill (i := 0) (j := 1) (k := 2) (by decide) hneg3 (neg_pos.mpr h0) (neg_pos.mpr h1)
  · exact hkill (i := 0) (j := 1) (k := 2) (by decide) hneg3 (neg_pos.mpr h0) (neg_pos.mpr h1)
  · exact hkill (i := 0) (j := 2) (k := 1) (by decide) (by rw [← hneg3]; abel) (neg_pos.mpr h0) (neg_pos.mpr h2)
  · exact hkill (i := 1) (j := 2) (k := 0) (by decide) (by rw [← hsum3]; abel) h1 h2
  · exact hkill (i := 1) (j := 2) (k := 0) (by decide) (by rw [← hneg3]; abel) (neg_pos.mpr h1) (neg_pos.mpr h2)
  · exact hkill (i := 0) (j := 2) (k := 1) (by decide) (by rw [← hsum3]; abel) h0 h2
  · exact hkill (i := 0) (j := 1) (k := 2) (by decide) hsum3 h0 h1
  · exact hkill (i := 0) (j := 1) (k := 2) (by decide) hsum3 h0 h1

theorem Test.unbounded_dir (h : Test a L ψ) :
    ∃ v : E, ∀ M : ℝ, ∃ m < M, h.Good m ∧ h.dir m = v := by
  by_contra! hbdd
  obtain ⟨m₀,_,_,hg₀⟩ := h.exists_good zero_lt_one
  obtain ⟨M₀,hM₀⟩ := hbdd (h.dir m₀)
  obtain ⟨m₁,_,hm₁,hg₁⟩ := h.exists_good (by linarith : M₀ - 2 < M₀ - 1)
  have hne01 : h.dir m₁ ≠ h.dir m₀ := fun heq => hM₀ m₁ (by linarith) hg₁ heq
  obtain ⟨M₁,hM₁⟩ := hbdd (h.dir m₁)
  obtain ⟨m₂,_,hm₂,hg₂⟩ := h.exists_good (by linarith : min M₀ M₁ - 2 < min M₀ M₁ - 1)
  have hne02 : h.dir m₂ ≠ h.dir m₀ := fun heq =>
    hM₀ m₂ (by linarith [min_le_left M₀ M₁]) hg₂ heq
  have hne12 : h.dir m₂ ≠ h.dir m₁ := fun heq =>
    hM₁ m₂ (by linarith [min_le_right M₀ M₁]) hg₂ heq
  let ms : Fin 3 → ℝ := ![m₀, m₁, m₂]
  have hgs : ∀ i : Fin 3, h.Good (ms i) := fun i => by fin_cases i; exact hg₀; exact hg₁; exact hg₂
  let g : Fin 3 → Dual ℝ E := fun i => (h.chart (lt_add_one (ms i))).2.2.toLinearMap
  let f : Fin 3 → Dual ℝ E := fun i => (1 - a) • (h.chart (lt_add_one (ms i))).2.1.toLinearMap
  have hg0 : ∀ i, g i ≠ 0 := by
    intro i h0
    have hclm : (0 : ℝ) • (h.chart (lt_add_one (ms i))).2.1 +
        (1 : ℝ) • (h.chart (lt_add_one (ms i))).2.2 = 0 := by
      ext w
      have := DFunLike.congr_fun h0 w
      simpa [g] using this
    exact one_ne_zero ((h.chart_global (lt_add_one (ms i))).indep h (lt_add_one _) hclm).2
  have hgv : ∀ i, g i (h.dir (ms i)) = 0 := fun i => (h.dir_z0 (ms i)).2
  have hgnn : ∀ i j, 0 ≤ g i (h.dir (ms j)) := fun i j => (h.dir_bounds (ms i) (hgs j)).2
  have hf1 : ∀ i, f i (h.dir (ms i)) = 1 := fun i => (h.dir_z0 (ms i)).1
  have hfl : ∀ i j, f i (h.dir (ms j)) ≤ 1 := fun i j => (h.dir_bounds (ms i) (hgs j)).1
  obtain ⟨i,j,hij,heq⟩ := two_directions hg0 hgv hgnn hf1 hfl
  fin_cases i <;> fin_cases j <;> simp_all [ms]

end ConvexReports.Targets.Plane
