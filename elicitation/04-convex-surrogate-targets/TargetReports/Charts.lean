import TargetReports.Contacts

/-! # Global contact charts

Compactness on a single three-point test law turns finite contact
certificates into one global chart supporting every outcome away from the
cut. Every global chart minimizes every compatible finite law, fixes the
decoded value, and has linearly independent slopes. -/

noncomputable section
open Set Module Filter Topology
open scoped Classical
namespace ConvexReports.Targets.Plane

variable {Y : Type} [Fintype Y] {a m q : ℝ} {y : Vector Y} {p : Law Y}
  {L : Loss ℝ E} {ψ : E → ℝ}

def triY (x₀ x₁ x₂ : ℝ) : Vector (Fin 3) := ![x₀, x₁, x₂]

theorem triY_ne {x₀ x₁ x₂ : ℝ} (h₀ : x₀ < q) (h₁ : x₁ < q) (h₂ : q < x₂) :
    ∀ k : Fin 3, triY x₀ x₁ x₂ k ≠ q := by
  intro k; fin_cases k
  · exact h₀.ne
  · exact h₁.ne
  · exact h₂.ne'

def triLaw (ha : 0 < a) (hb : a < 1) {x₀ x₁ : ℝ} (h₀ : x₀ < m) (h₁ : m < x₁) : Law (Fin 3) :=
  let t := (m - x₀) / (x₁ - x₀)
  have hd : 0 < x₁ - x₀ := sub_pos.mpr (h₀.trans h₁)
  have ht0 : 0 < t := div_pos (sub_pos.mpr h₀) hd
  have ht1 : t < 1 := (div_lt_one hd).mpr (by linarith)
  ⟨![a * (1 - t), a * t, 1 - a], fun k => by
    fin_cases k
    · exact (mul_pos ha (sub_pos.mpr ht1)).le
    · exact (mul_pos ha ht0).le
    · exact (sub_pos.mpr hb).le, by
    simp [Fin.sum_univ_three]; ring⟩

theorem triLaw_pos (ha : 0 < a) (hb : a < 1) {x₀ x₁ : ℝ} (h₀ : x₀ < m) (h₁ : m < x₁) :
    ∀ k, 0 < (triLaw ha hb h₀ h₁).val k := by
  intro k
  have hd : 0 < x₁ - x₀ := sub_pos.mpr (h₀.trans h₁)
  have ht0 : 0 < (m - x₀) / (x₁ - x₀) := div_pos (sub_pos.mpr h₀) hd
  have ht1 : (m - x₀) / (x₁ - x₀) < 1 := (div_lt_one hd).mpr (by linarith)
  fin_cases k
  · exact mul_pos ha (sub_pos.mpr ht1)
  · exact mul_pos ha ht0
  · exact sub_pos.mpr hb

theorem triLaw_stat (ha : 0 < a) (hb : a < 1) {x₀ x₁ x₂ : ℝ}
    (h₀ : x₀ < m) (h₁ : m < x₁) (hq : x₁ < q) (h₂ : q < x₂) :
    stat a m q (triY x₀ x₁ x₂) (triLaw ha hb h₀ h₁).val = 0 := by
  have hd : x₁ - x₀ ≠ 0 := (sub_pos.mpr (h₀.trans h₁)).ne'
  have h₀q : x₀ < q := (h₀.trans h₁).trans hq
  rw [stat_apply]
  ext <;> simp [Fin.sum_univ_three,triY,triLaw,col,h₀q,hq,not_lt.mpr h₂.le]
  · ring
  · field_simp; ring

theorem solve3 {x₀ x₁ x₂ : ℝ} (h₀ : x₀ < x₁) (h₁ : x₁ < q) (h₂ : q < x₂) (u v s : ℝ) :
    ∃ w : Vector (Fin 3), stat a m q (triY x₀ x₁ x₂) w = (u, v) ∧ ∑ k, w k = s := by
  have hd : x₁ - x₀ ≠ 0 := (sub_pos.mpr h₀).ne'
  have h₀q : x₀ < q := h₀.trans h₁
  let w₁ := (v - (x₀ - m) * (u + a * s)) / (x₁ - x₀)
  let w₀ := (u + a * s) - w₁
  let w₂ := (1 - a) * s - u
  refine ⟨![w₀, w₁, w₂], ?_, ?_⟩
  · rw [stat_apply]
    ext <;> simp [Fin.sum_univ_three,triY,col,h₀q,h₁,not_lt.mpr h₂.le,w₀,w₁,w₂]
    · ring
    · field_simp; ring
  · simp [Fin.sum_univ_three,w₀,w₁,w₂]; ring

theorem Touch.isClosed (h : Test a L ψ) (x : ℝ) : IsClosed {z : Chart | Touch a m q L x z} := by
  have heq : {z : Chart | Touch a m q L x z} =
      ⋂ w : E, {z : Chart | L x z.1 + cost a m q x z (w - z.1) ≤ L x w} := by
    ext z; simp [Touch]
  rw [heq]
  refine isClosed_iInter fun w => isClosed_le ?_ continuous_const
  have h1 : Continuous fun z : Chart => L x z.1 := (h.cont x).comp continuous_fst
  have h2 : Continuous fun z : Chart => z.2.1 (w - z.1) :=
    (continuous_fst.comp continuous_snd).clm_apply (continuous_const.sub continuous_fst)
  have h3 : Continuous fun z : Chart => z.2.2 (w - z.1) :=
    (continuous_snd.comp continuous_snd).clm_apply (continuous_const.sub continuous_fst)
  exact h1.add ((continuous_const.mul h2).add (continuous_const.mul h3))

theorem Touch.risk_le {z : Chart} (ht : ∀ k, Touch a m q L (y k) z)
    (hs : stat a m q y p.val = 0) : Best (L ∘ y) p.val z.1 := by
  intro w
  have hsum : ∑ k, p.val k * (L (y k) z.1 + cost a m q (y k) z (w - z.1)) ≤
      ∑ k, p.val k * L (y k) w :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ht k w) (p.property.1 k)
  have hlin : ∑ k, p.val k * cost a m q (y k) z (w - z.1) = 0 := by
    have h1 : (∑ k, p.val k * (col a m q (y k)).1) = (stat a m q y p.val).1 := by
      simp [stat_apply,Prod.fst_sum]
    have h2 : (∑ k, p.val k * (col a m q (y k)).2) = (stat a m q y p.val).2 := by
      simp [stat_apply,Prod.snd_sum]
    simp only [cost,mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul,h1,h2,hs]
    simp
  simp only [mul_add,Finset.sum_add_distrib,hlin,add_zero] at hsum
  exact hsum

theorem Test.global (h : Test a L ψ) (hmq : m < q) : ∃ z : Chart, Global a m q L z := by
  let x₀ := m - 1
  let x₁ := (m + q) / 2
  let x₂ := q + 1
  have h₀ : x₀ < m := by dsimp [x₀]; linarith
  have h₁ : m < x₁ := by dsimp [x₁]; linarith
  have hq : x₁ < q := by dsimp [x₁]; linarith
  have h₂ : q < x₂ := by dsimp [x₂]; linarith
  let y₀ := triY x₀ x₁ x₂
  let p₀ := triLaw h.pos h.lt h₀ h₁
  have hp₀ : ∀ k, 0 < p₀.val k := triLaw_pos h.pos h.lt h₀ h₁
  have hy₀ : ∀ k, y₀ k ≠ q := triY_ne ((h₀.trans h₁).trans hq) hq h₂
  have hs₀ : stat a m q y₀ p₀.val = 0 := triLaw_stat h.pos h.lt h₀ h₁ hq h₂
  let K : Set Chart := ⋂ k : Fin 3, {z : Chart | Touch a m q L (y₀ k) z}
  have hKc : IsClosed K := isClosed_iInter fun k => Touch.isClosed h (y₀ k)
  obtain ⟨F⟩ := flat_exists (L := L ∘ y₀) (fun i => h.convex _) p₀.property.1 ((h.correct y₀).finite p₀)
  have hr₀ := onto h.lt (q := q) (y := y₀) (i := (0 : Fin 3)) (j := (1 : Fin 3))
    (by simpa [y₀,triY] using h₀.trans h₁) (by simpa [y₀,triY] using hq) m
  obtain ⟨T,hT⟩ := Plane.factor _ _ (kernel h hy₀ hp₀ hs₀ F) hr₀
  have hsur : Function.Surjective F.plane.price := fun f => by
    obtain ⟨w,hw⟩ := hr₀ (T.symm f)
    exact ⟨w,by rw [hT,hw,T.apply_symm_apply]⟩
  have hcompU : IsCompact {u : E | risk (L ∘ y₀) p₀.val u ≤ risk (L ∘ y₀) p₀.val 0} :=
    h.compact hp₀ F hsur _
  obtain ⟨R,hR0,hRU⟩ := hcompU.isBounded.subset_closedBall_lt 0 0
  have hball : IsCompact (Metric.closedBall (0 : E) (R + 1)) := isCompact_closedBall 0 (R + 1)
  have hMb : ∀ k : Fin 3, ∃ M : ℝ, ∀ w ∈ Metric.closedBall (0 : E) (R + 1), |L (y₀ k) w| ≤ M := by
    intro k
    obtain ⟨M,hM⟩ := (hball.bddAbove_image ((h.cont (y₀ k)).abs.continuousOn))
    exact ⟨M,fun w hw => hM ⟨w,hw,rfl⟩⟩
  choose Mf hMf using hMb
  let M := max (max (Mf 0) (Mf 1)) (max (Mf 2) 0)
  have hM0 : 0 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM : ∀ k : Fin 3, ∀ w ∈ Metric.closedBall (0 : E) (R + 1), |L (y₀ k) w| ≤ M := by
    intro k w hw
    fin_cases k
    · exact (hMf 0 w hw).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hMf 1 w hw).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hMf 2 w hw).trans ((le_max_left _ _).trans (le_max_right _ _))
  let B := max R (2 * M / a)
  have hB0 : 0 ≤ B := hR0.le.trans (le_max_left _ _)
  have hKsub : K ⊆ Metric.closedBall (0 : Chart) B := by
    intro z hz
    have hzt : ∀ k, Touch a m q L (y₀ k) z := fun k => mem_iInter.mp hz k
    have hbest : Best (L ∘ y₀) p₀.val z.1 := Touch.risk_le hzt hs₀
    have huR : ‖z.1‖ ≤ R := by
      have hm := hRU (hbest 0)
      rwa [Metric.mem_closedBall,dist_zero_right] at hm
    have hstep (k : Fin 3) (d : E) (hd : ‖d‖ = 1) : cost a m q (y₀ k) z d ≤ 2 * M := by
      have h1 : z.1 ∈ Metric.closedBall (0 : E) (R + 1) := by
        rw [Metric.mem_closedBall,dist_zero_right]; linarith
      have h2 : z.1 + d ∈ Metric.closedBall (0 : E) (R + 1) := by
        rw [Metric.mem_closedBall,dist_zero_right]
        calc ‖z.1 + d‖ ≤ ‖z.1‖ + ‖d‖ := norm_add_le _ _
          _ ≤ R + 1 := by linarith
      have ht := hzt k (z.1 + d)
      rw [add_sub_cancel_left] at ht
      have ha1 := abs_le.mp (hM k _ h1)
      have ha2 := abs_le.mp (hM k _ h2)
      linarith
    have hf1 : ‖z.2.1‖ ≤ 2 * M / a := by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg (by linarith) h.pos.le) fun d hd => ?_
      have hp1 : cost a m q (y₀ 2) z d ≤ 2 * M := hstep 2 d hd
      have hn1 : cost a m q (y₀ 2) z (-d) ≤ 2 * M := hstep 2 (-d) (by simpa using hd)
      simp only [cost,y₀,triY,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,col,
        if_neg (not_lt.mpr h₂.le),zero_mul,add_zero,map_neg,mul_neg,neg_mul,neg_neg] at hp1 hn1
      rw [Real.norm_eq_abs,abs_le,le_div_iff₀ h.pos,neg_le,le_div_iff₀ h.pos]
      exact ⟨by linarith,by linarith⟩
    have hf2 : ‖z.2.2‖ ≤ 2 * M / a := by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg (by linarith) h.pos.le) fun d hd => ?_
      have hp0 : cost a m q (y₀ 0) z d ≤ 2 * M := hstep 0 d hd
      have hn0 : cost a m q (y₀ 0) z (-d) ≤ 2 * M := hstep 0 (-d) (by simpa using hd)
      have h₀q : x₀ < q := (h₀.trans h₁).trans hq
      have hfd : |z.2.1 d| ≤ 2 * M / a := by
        have := z.2.1.le_opNorm d
        rw [hd,mul_one,Real.norm_eq_abs] at this
        exact this.trans hf1
      have hfa := abs_le.mp hfd
      simp only [cost,y₀,triY,Matrix.cons_val_zero,col,if_pos h₀q,x₀,sub_sub_cancel_left,
        map_neg,mul_neg,neg_mul,neg_neg] at hp0 hn0
      have ha1 : 0 < 1 - a := sub_pos.mpr h.lt
      have hmul : (1 - a) * (2 * M / a) + 2 * M = 2 * M / a := by
        have := h.pos.ne'; field_simp; ring
      rw [Real.norm_eq_abs,abs_le]
      constructor
      · nlinarith [hfa.1,hfa.2]
      · nlinarith [hfa.1,hfa.2]
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
    exact max_le (huR.trans (le_max_left _ _))
      (max_le (hf1.trans (le_max_right _ _)) (hf2.trans (le_max_right _ _)))
  have hK : IsCompact K := (isCompact_closedBall (0 : Chart) B).of_isClosed_subset hKc hKsub
  have hfip : ∀ s : Finset {x : ℝ // x ≠ q},
      (K ∩ ⋂ x ∈ s, {z : Chart | Touch a m q L x.val z}).Nonempty := by
    intro s
    let U : Pair := ∑ x ∈ s, col a m q x.val
    obtain ⟨w₀,hw₀s,hw₀sum⟩ := solve3 (a := a) (m := m) (h₀.trans h₁) hq h₂ (-U.1) (-U.2) (-(s.card : ℝ))
    have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ k : Fin 3, 0 < p₀.val k + ε * w₀ k := by
      have hn : ∀ᶠ ε : ℝ in 𝓝 0, ∀ k : Fin 3, 0 < p₀.val k + ε * w₀ k := by
        refine eventually_all.mpr fun k => ?_
        have hc : Continuous (fun ε : ℝ => p₀.val k + ε * w₀ k) := by fun_prop
        exact (isOpen_lt continuous_const hc).mem_nhds (by simpa using hp₀ k)
      have hw : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
      exact (hw.and (hn.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨ε,hε0,hεp⟩ := hε
    let Y' := Fin 3 ⊕ {x // x ∈ s}
    let y' : Vector Y' := Sum.elim y₀ (fun x => x.val.val)
    let pv : Vector Y' := Sum.elim (fun k => p₀.val k + ε * w₀ k) (fun _ => ε)
    have hpv_pos : ∀ i, 0 < pv i := by
      rintro (k|x)
      · exact hεp k
      · exact hε0
    have hpv_sum : ∑ i, pv i = 1 := by
      rw [Fintype.sum_sum_type]
      simp only [pv,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib,← Finset.mul_sum,
        p₀.property.2,hw₀sum,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      ring
    let p' : Law Y' := ⟨pv,fun i => (hpv_pos i).le,hpv_sum⟩
    have hy' : ∀ i, y' i ≠ q := by
      rintro (k|x)
      · exact hy₀ k
      · exact x.val.property
    have hs' : stat a m q y' p'.val = 0 := by
      rw [stat_apply,Fintype.sum_sum_type]
      have hL1 : ∑ k : Fin 3, (p₀.val k + ε * w₀ k) • col a m q (y₀ k) =
          stat a m q y₀ p₀.val + ε • stat a m q y₀ w₀ := by
        rw [stat_apply,stat_apply,Finset.smul_sum,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [add_smul,smul_smul]
      have hL2 : ∑ x : {x // x ∈ s}, ε • col a m q x.val.val = ε • U := by
        rw [← Finset.smul_sum]
        congr 1
        exact Finset.sum_coe_sort s (fun x => col a m q x.val)
      change (∑ k : Fin 3, (p₀.val k + ε * w₀ k) • col a m q (y₀ k)) +
        (∑ x : {x // x ∈ s}, ε • col a m q x.val.val) = 0
      rw [hL1,hL2,hs₀,zero_add,hw₀s]
      ext <;> simp [U]
    obtain ⟨z,hz⟩ := h.contacts hy' hpv_pos hs'
      (i := Sum.inl (0 : Fin 3)) (j := Sum.inl (1 : Fin 3))
      (by simpa [y',y₀,triY] using h₀.trans h₁) (by simpa [y',y₀,triY] using hq)
    refine ⟨z,mem_iInter.mpr fun k => hz (Sum.inl k),mem_iInter₂.mpr fun x hx => hz (Sum.inr ⟨x,hx⟩)⟩
  obtain ⟨z,_,hz⟩ := hK.inter_iInter_nonempty (fun x : {x : ℝ // x ≠ q} => {z | Touch a m q L x.val z})
    (fun x => Touch.isClosed h x.val) hfip
  exact ⟨z,fun x hx => mem_iInter.mp hz ⟨x,hx⟩⟩

theorem Global.best {z : Chart} (hg : Global a m q L z) (hy : ∀ k, y k ≠ q)
    (hs : stat a m q y p.val = 0) : Best (L ∘ y) p.val z.1 :=
  Touch.risk_le (fun k => hg (y k) (hy k)) hs

theorem Global.decode (h : Test a L ψ) (hmq : m < q) {z : Chart} (hg : Global a m q L z) :
    ψ z.1 = -m := by
  have h₀ : m - 1 < m := by linarith
  have h₁ : m < (m + q) / 2 := by linarith
  have hq : (m + q) / 2 < q := by linarith
  have h₂ : q < q + 1 := by linarith
  let y₀ := triY (m - 1) ((m + q) / 2) (q + 1)
  let p₀ := triLaw h.pos h.lt h₀ h₁
  have hy₀ : ∀ k, y₀ k ≠ q := triY_ne ((h₀.trans h₁).trans hq) hq h₂
  have hs₀ : stat a m q y₀ p₀.val = 0 := triLaw_stat h.pos h.lt h₀ h₁ hq h₂
  exact (h.best (hg.best hy₀ hs₀)).trans ((spec h.pos h.lt hy₀).mp hs₀).1

theorem Global.indep (h : Test a L ψ) (hmq : m < q) {z : Chart} (hg : Global a m q L z)
    {c₁ c₂ : ℝ} (hc : c₁ • z.2.1 + c₂ • z.2.2 = 0) : c₁ = 0 ∧ c₂ = 0 := by
  have h₀ : m - 1 < m := by linarith
  have h₁ : m < (m + q) / 2 := by linarith
  have hq : (m + q) / 2 < q := by linarith
  have h₂ : q < q + 1 := by linarith
  let y₀ := triY (m - 1) ((m + q) / 2) (q + 1)
  let p₀ := triLaw h.pos h.lt h₀ h₁
  have hp₀ : ∀ k, 0 < p₀.val k := triLaw_pos h.pos h.lt h₀ h₁
  have hy₀ : ∀ k, y₀ k ≠ q := triY_ne ((h₀.trans h₁).trans hq) hq h₂
  have hs₀ : stat a m q y₀ p₀.val = 0 := triLaw_stat h.pos h.lt h₀ h₁ hq h₂
  let sl (k : Fin 3) : Dual ℝ E :=
    (col a m q (y₀ k)).1 • z.2.1.toLinearMap + (col a m q (y₀ k)).2 • z.2.2.toLinearMap
  let D : Panel (Fin 3) E := { slope := sl, offset := fun k => L (y₀ k) z.1 - sl k z.1 }
  have hprice (x : Vector (Fin 3)) :
      D.price x = (stat a m q y₀ x).1 • z.2.1.toLinearMap + (stat a m q y₀ x).2 • z.2.2.toLinearMap := by
    ext w
    simp [D,sl,Panel.price,stat_apply,LinearMap.sum_apply,Prod.fst_sum,Prod.snd_sum,
      Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul]
  have hbal : D.price p₀.val = 0 := by rw [hprice,hs₀]; simp
  have hbel (k : Fin 3) (w : E) : D.eval k w ≤ L (y₀ k) w := by
    have ht := hg (y₀ k) (hy₀ k) w
    simp only [D,Panel.eval,sl,LinearMap.add_apply,LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe,smul_eq_mul,cost,map_sub] at ht ⊢
    linarith
  have hval : D.value p₀.val = risk (L ∘ y₀) p₀.val z.1 := by
    have he := Panel.risk_eval D p₀.val z.1
    rw [hbal,LinearMap.zero_apply,add_zero] at he
    rw [← he]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [D,Panel.eval]
  let F : Flat id (L ∘ y₀) p₀.val := ⟨D,hbel,hbal,fun ε hε => ⟨z.1,by rw [hval]; linarith⟩⟩
  have hr₀ := onto h.lt (q := q) (y := y₀) (i := (0 : Fin 3)) (j := (1 : Fin 3))
    (by simpa [y₀,triY] using h₀.trans h₁) (by simpa [y₀,triY] using hq) m
  obtain ⟨x,hx⟩ := hr₀ (c₁,c₂)
  have hker : x ∈ F.plane.price.ker := by
    change D.price x = 0
    rw [hprice,hx]
    apply LinearMap.ext; intro w
    have := DFunLike.congr_fun hc w
    simpa using this
  have hzero : stat a m q y₀ x = 0 := kernel h hy₀ hp₀ hs₀ F hker
  rw [hx] at hzero
  exact Prod.mk.inj hzero

def evalChart (z : Chart) : E →ₗ[ℝ] Pair where
  toFun w := (z.2.1 w, z.2.2 w)
  map_add' u v := by ext <;> simp
  map_smul' r u := by ext <;> simp

theorem Global.bijective (h : Test a L ψ) (hmq : m < q) {z : Chart} (hg : Global a m q L z) :
    Function.Bijective (evalChart z) := by
  let dualMap : Pair →ₗ[ℝ] Dual ℝ E :=
    { toFun := fun c => c.1 • z.2.1.toLinearMap + c.2 • z.2.2.toLinearMap
      map_add' := fun u v => by ext w; simp; ring
      map_smul' := fun r u => by ext w; simp; ring }
  have hdi : Function.Injective dualMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c₁,c₂⟩ hc
    have hclm : c₁ • z.2.1 + c₂ • z.2.2 = 0 := by
      ext w
      have := DFunLike.congr_fun hc w
      simpa [dualMap] using this
    obtain ⟨h1,h2⟩ := hg.indep h hmq hclm
    exact Prod.ext h1 h2
  have hdd : finrank ℝ Pair = finrank ℝ (Dual ℝ E) := by
    simp [Pair,E,Coord,Vector,Subspace.dual_finrank_eq,finrank_prod]
  have hds := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdd).mp hdi
  have hi : Function.Injective (evalChart z) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 : z.2.1 w = 0 := (Prod.mk.inj hw).1
    have h2 : z.2.2 w = 0 := (Prod.mk.inj hw).2
    ext i
    obtain ⟨⟨c₁,c₂⟩,hc⟩ := hds (LinearMap.proj i)
    have := DFunLike.congr_fun hc w
    simpa [dualMap,h1,h2] using this.symm
  have hd : finrank ℝ E = finrank ℝ Pair := by
    simp [Pair,E,Coord,Vector,finrank_prod]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

def Global.iso (h : Test a L ψ) (hmq : m < q) {z : Chart} (hg : Global a m q L z) :
    E ≃ₗ[ℝ] Pair :=
  LinearEquiv.ofBijective (evalChart z) (hg.bijective h hmq)

end ConvexReports.Targets.Plane
