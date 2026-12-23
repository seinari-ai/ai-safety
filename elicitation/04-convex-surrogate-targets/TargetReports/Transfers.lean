import TargetReports.Charts

/-! # Baseline transfers and affine-constant representation

Comparing two global charts along a fine mesh of intermediate means shows
that zero-mass, zero-mean low transfers and zero-mass high transfers have
chart-independent risk differences. Subtracting two global baselines makes
every chart's loss affine below the cut and constant above it. -/

noncomputable section
open Set Module Filter Topology
open scoped Classical
namespace ConvexReports.Targets.Plane

variable {Y Z : Type} [Fintype Y] [Fintype Z] {a m m' q q' q₀ q₁ : ℝ}
  {y : Vector Y} {L : Loss ℝ E} {ψ : E → ℝ}

theorem col_eq_of_not_mem {r x : ℝ} (h₀ : q₀ ≤ q) (h₁ : q ≤ q₁) (hx : x < q₀ ∨ q₁ < x) :
    col a r q x = col a r q₀ x := by
  rcases hx with hlt|hgt
  · simp [col,hlt,hlt.trans_le h₀]
  · simp [col,not_lt.mpr (h₁.trans hgt.le),not_lt.mpr ((h₀.trans h₁).trans hgt.le)]

theorem stat_transfer_indep {d : Vector Y} (hsum : ∑ i, d i = 0)
    (hstat : stat a m q₀ y d = 0) (r : ℝ) : stat a r q₀ y d = 0 := by
  have h1 : ∑ i, d i * (col a m q₀ (y i)).1 = 0 := by
    have := congrArg Prod.fst hstat
    simpa [stat_apply,Prod.fst_sum] using this
  have h2 : ∑ i, d i * (col a m q₀ (y i)).2 = 0 := by
    have := congrArg Prod.snd hstat
    simpa [stat_apply,Prod.snd_sum] using this
  have hlow : ∑ i, (if y i < q₀ then d i else 0) = 0 := by
    have heq : ∑ i, d i * (col a m q₀ (y i)).1 =
        (∑ i, if y i < q₀ then d i else 0) - a * ∑ i, d i := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : y i < q₀ <;> simp [col,hi] <;> ring
    rw [hsum,mul_zero,sub_zero] at heq; linarith
  rw [stat_apply]; ext
  · simp only [Prod.fst_sum,Prod.fst_zero,Prod.smul_fst,smul_eq_mul]
    exact (Finset.sum_congr rfl fun i _ => by by_cases hi : y i < q₀ <;> simp [col,hi]).trans h1
  · simp only [Prod.snd_sum,Prod.snd_zero,Prod.smul_snd,smul_eq_mul]
    have hdiff : ∑ i, d i * (col a r q₀ (y i)).2 =
        (∑ i, d i * (col a m q₀ (y i)).2) + (m - r) * ∑ i, (if y i < q₀ then d i else 0) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : y i < q₀ <;> (simp [col,hi]; try ring)
    rw [hdiff,h2,hlow,mul_zero,add_zero]

theorem mesh_le (h : Test a L ψ) (hm : m < q₀) (hm' : m' < q₀)
    (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq₀' : q₀ ≤ q') (hq₁' : q' ≤ q₁)
    (hy : ∀ i, y i < q₀ ∨ q₁ < y i)
    {p₀ p₁ : Law Y} (hp₀ : ∀ i, 0 < p₀.val i) (hp₁ : ∀ i, 0 < p₁.val i)
    (hs₀ : stat a m q₀ y p₀.val = 0) (hs₁ : stat a m' q₀ y p₁.val = 0)
    {d : Vector Y} (hsum : ∑ i, d i = 0) (hd : stat a m q₀ y d = 0)
    {z z' : Chart} (hz : Global a m q L z) (hz' : Global a m' q' L z') :
    risk (L ∘ y) d z.1 ≤ risk (L ∘ y) d z'.1 := by
  have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε * |d i| < min (p₀.val i) (p₁.val i) := by
    have hn : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i, ε * |d i| < min (p₀.val i) (p₁.val i) := by
      refine eventually_all.mpr fun i => ?_
      have hc : Continuous (fun ε : ℝ => ε * |d i|) := by fun_prop
      exact (isOpen_lt hc continuous_const).mem_nhds (by simpa using lt_min (hp₀ i) (hp₁ i))
    have hw : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    exact (hw.and (hn.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ε,hε0,hεb⟩ := hε
  have hstat_eq (r c : ℝ) (hc0 : q₀ ≤ c) (hc1 : c ≤ q₁) (w : Vector Y) :
      stat a r c y w = stat a r q₀ y w := by
    simp only [stat_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [col_eq_of_not_mem hc0 hc1 (hy i)]
  have hy_ne (c : ℝ) (hc0 : q₀ ≤ c) (hc1 : c ≤ q₁) (i : Y) : y i ≠ c := by
    rcases hy i with hlt|hgt
    · exact (hlt.trans_le hc0).ne
    · exact (hc1.trans_lt hgt).ne'
  let Δ : Vector Y := p₁.val - p₀.val
  have hstep : ∀ N : ℕ, 0 < N →
      2 * ε * (risk (L ∘ y) d z.1 - risk (L ∘ y) d z'.1) ≤
        (1 / (N : ℝ)) * (risk (L ∘ y) Δ z.1 - risk (L ∘ y) Δ z'.1) := by
    intro N hN
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let s (k : ℕ) : ℝ := (k : ℝ) / N
    let mk (k : ℕ) : ℝ := (1 - s k) * m + s k * m'
    let pk (k : ℕ) : Vector Y := (1 - s k) • p₀.val + s k • p₁.val
    have hs_mem (k : ℕ) (hk : k ≤ N) : 0 ≤ s k ∧ s k ≤ 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hNr.le, (div_le_one hNr).mpr (Nat.cast_le.mpr hk)⟩
    have hmk (k : ℕ) (hk : k ≤ N) : mk k < q₀ := by
      obtain ⟨h0,h1⟩ := hs_mem k hk
      have hmin : 0 < min (q₀ - m) (q₀ - m') := lt_min (sub_pos.mpr hm) (sub_pos.mpr hm')
      dsimp [mk]
      nlinarith [min_le_left (q₀ - m) (q₀ - m'), min_le_right (q₀ - m) (q₀ - m')]
    have hpk_pos (k : ℕ) (hk : k ≤ N) (i : Y) : ε * |d i| < pk k i := by
      obtain ⟨h0,h1⟩ := hs_mem k hk
      have hm0 : min (p₀.val i) (p₁.val i) ≤ pk k i := by
        simp only [pk,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        nlinarith [min_le_left (p₀.val i) (p₁.val i), min_le_right (p₀.val i) (p₁.val i)]
      exact (hεb i).trans_le hm0
    have hpk_stat (k : ℕ) : stat a (mk k) q₀ y (pk k) = 0 := by
      have hfst (w : Law Y) (hw : stat a m q₀ y w.val = 0 ∨ stat a m' q₀ y w.val = 0) :
          (stat a (mk k) q₀ y w.val).1 = 0 := by
        rcases hw with h0|h1
        · have h0' : ∑ i, w.val i * (col a m q₀ (y i)).1 = 0 := by
            have := congrArg Prod.fst h0; simpa [stat_apply,Prod.fst_sum] using this
          simp only [stat_apply,Prod.fst_sum,Prod.smul_fst,smul_eq_mul]
          exact (Finset.sum_congr rfl fun i _ => by by_cases hi : y i < q₀ <;> simp [col,hi]).trans h0'
        · have h1' : ∑ i, w.val i * (col a m' q₀ (y i)).1 = 0 := by
            have := congrArg Prod.fst h1; simpa [stat_apply,Prod.fst_sum] using this
          simp only [stat_apply,Prod.fst_sum,Prod.smul_fst,smul_eq_mul]
          exact (Finset.sum_congr rfl fun i _ => by by_cases hi : y i < q₀ <;> simp [col,hi]).trans h1'
      have hlow_sum (r : ℝ) (w : Law Y) (hw : stat a r q₀ y w.val = 0) :
          (∑ i, if y i < q₀ then w.val i else 0) = a := by
        have h1 : ∑ i, w.val i * (col a r q₀ (y i)).1 = 0 := by
          have := congrArg Prod.fst hw; simpa [stat_apply,Prod.fst_sum] using this
        have heq : ∑ i, w.val i * (col a r q₀ (y i)).1 =
            (∑ i, if y i < q₀ then w.val i else 0) - a * ∑ i, w.val i := by
          rw [Finset.mul_sum,← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : y i < q₀ <;> simp [col,hi] <;> ring
        rw [w.property.2,mul_one] at heq; linarith
      have hlow_mean (r : ℝ) (w : Law Y) (hw : stat a r q₀ y w.val = 0) :
          (∑ i, if y i < q₀ then w.val i * y i else 0) = a * r := by
        have h2 : ∑ i, w.val i * (col a r q₀ (y i)).2 = 0 := by
          have := congrArg Prod.snd hw; simpa [stat_apply,Prod.snd_sum] using this
        have heq : ∑ i, w.val i * (col a r q₀ (y i)).2 =
            (∑ i, if y i < q₀ then w.val i * y i else 0) -
              r * ∑ i, if y i < q₀ then w.val i else 0 := by
          rw [Finset.mul_sum,← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : y i < q₀ <;> (simp [col,hi]; try ring)
        rw [hlow_sum r w hw] at heq; linarith
      rw [stat_apply]; ext
      · simp only [Prod.fst_sum,Prod.fst_zero,Prod.smul_fst,smul_eq_mul,pk,Pi.add_apply,
          Pi.smul_apply,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
        have h0 := hfst p₀ (Or.inl hs₀)
        have h1 := hfst p₁ (Or.inr hs₁)
        simp only [stat_apply,Prod.fst_sum,Prod.smul_fst,smul_eq_mul] at h0 h1
        rw [h0,h1]; ring
      · simp only [Prod.snd_sum,Prod.snd_zero,Prod.smul_snd,smul_eq_mul]
        have heq : ∑ i, pk k i * (col a (mk k) q₀ (y i)).2 =
            (1 - s k) * ((∑ i, if y i < q₀ then p₀.val i * y i else 0) -
              mk k * ∑ i, if y i < q₀ then p₀.val i else 0) +
            s k * ((∑ i, if y i < q₀ then p₁.val i * y i else 0) -
              mk k * ∑ i, if y i < q₀ then p₁.val i else 0) := by
          simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : y i < q₀ <;> (simp [col,hi,pk]; try ring)
        rw [heq,hlow_sum m p₀ hs₀,hlow_mean m p₀ hs₀,hlow_sum m' p₁ hs₁,hlow_mean m' p₁ hs₁]
        dsimp [mk]; ring
    let uk : ℕ → E := fun k =>
      if k = 0 then z.1 else if k = N then z'.1 else
        if hk : k ≤ N then (h.global (hmk k hk)).choose.1 else 0
    have huk (k : ℕ) (hk : k ≤ N) (w : Law Y) (hw : stat a (mk k) q₀ y w.val = 0) :
        Best (L ∘ y) w.val (uk k) := by
      by_cases h0 : k = 0
      · subst h0
        have hm0 : mk 0 = m := by simp [mk,s]
        simp only [uk,if_pos rfl]
        rw [hm0,← hstat_eq m q hq₀ hq₁] at hw
        exact hz.best (hy_ne q hq₀ hq₁) hw
      · by_cases hN' : k = N
        · have hmN : mk k = m' := by rw [hN']; simp [mk,s,hNr.ne']
          simp only [uk,if_neg h0,if_pos hN']
          rw [hmN,← hstat_eq m' q' hq₀' hq₁'] at hw
          exact hz'.best (hy_ne q' hq₀' hq₁') hw
        · simp only [uk,if_neg h0,if_neg hN',dif_pos hk]
          exact (h.global (hmk k hk)).choose_spec.best (hy_ne q₀ le_rfl (hq₀.trans hq₁)) hw
    have hlaw (k : ℕ) (hk : k ≤ N) (sg : ℝ) (hsg : |sg| = 1) :
        ∃ w : Law Y, w.val = pk k + (sg * ε) • d ∧ stat a (mk k) q₀ y w.val = 0 := by
      have hnn : ∀ i, 0 ≤ (pk k + (sg * ε) • d) i := fun i => by
        have h1 := hpk_pos k hk i
        have h2 : |(sg * ε) * d i| = ε * |d i| := by
          rw [abs_mul,abs_mul,hsg,one_mul,abs_of_pos hε0]
        have h3 := (abs_le.mp h2.le).1
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; linarith
      have htot : ∑ i, (pk k + (sg * ε) • d) i = 1 := by
        simp only [pk,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
          ← Finset.mul_sum,p₀.property.2,p₁.property.2,hsum]
        ring
      refine ⟨⟨_,hnn,htot⟩,rfl,?_⟩
      rw [map_add,map_smul,hpk_stat k,stat_transfer_indep hsum hd (mk k),smul_zero,add_zero]
    have hterm : ∀ k ∈ Finset.range N,
        2 * ε * (risk (L ∘ y) d (uk k) - risk (L ∘ y) d (uk (k + 1))) ≤
          (1 / (N : ℝ)) * (risk (L ∘ y) Δ (uk k) - risk (L ∘ y) Δ (uk (k + 1))) := by
      intro k hk
      have hklt : k < N := Finset.mem_range.mp hk
      obtain ⟨w₁,hw₁,hs₁'⟩ := hlaw k hklt.le 1 (by norm_num)
      obtain ⟨w₂,hw₂,hs₂'⟩ := hlaw (k + 1) hklt (-1) (by norm_num)
      have hb₁ := huk k hklt.le w₁ hs₁' (uk (k + 1))
      have hb₂ := huk (k + 1) hklt w₂ hs₂' (uk k)
      have hb₁' : risk (L ∘ y) (pk k) (uk k) + ε * risk (L ∘ y) d (uk k) ≤
          risk (L ∘ y) (pk k) (uk (k + 1)) + ε * risk (L ∘ y) d (uk (k + 1)) := by
        rw [hw₁,one_mul] at hb₁
        rwa [risk_add (p := pk k),risk_smul,risk_add (p := pk k),risk_smul] at hb₁
      have hb₂' : risk (L ∘ y) (pk (k + 1)) (uk (k + 1)) + (-ε) * risk (L ∘ y) d (uk (k + 1)) ≤
          risk (L ∘ y) (pk (k + 1)) (uk k) + (-ε) * risk (L ∘ y) d (uk k) := by
        rw [hw₂,neg_one_mul] at hb₂
        rwa [risk_add (p := pk (k + 1)),risk_smul,risk_add (p := pk (k + 1)),risk_smul] at hb₂
      have hdiff : pk (k + 1) - pk k = (1 / (N : ℝ)) • Δ := by
        ext i
        simp only [pk,Δ,s,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
        field_simp; ring
      have hr1 : risk (L ∘ y) (pk (k + 1)) (uk k) - risk (L ∘ y) (pk k) (uk k) =
          (1 / (N : ℝ)) * risk (L ∘ y) Δ (uk k) := by
        rw [← risk_sub,hdiff,risk_smul]
      have hr2 : risk (L ∘ y) (pk (k + 1)) (uk (k + 1)) - risk (L ∘ y) (pk k) (uk (k + 1)) =
          (1 / (N : ℝ)) * risk (L ∘ y) Δ (uk (k + 1)) := by
        rw [← risk_sub,hdiff,risk_smul]
      linarith [hb₁',hb₂',hr1,hr2]
    have hsum_le := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_range_sub',Finset.sum_range_sub'] at hsum_le
    have hu0 : uk 0 = z.1 := by simp [uk]
    have huN : uk N = z'.1 := by simp [uk,hN.ne']
    rwa [hu0,huN] at hsum_le
  by_contra! hgt
  have hpos : 0 < 2 * ε * (risk (L ∘ y) d z.1 - risk (L ∘ y) d z'.1) :=
    mul_pos (by linarith) (sub_pos.mpr hgt)
  obtain ⟨N,hN⟩ := exists_nat_gt
    (|risk (L ∘ y) Δ z.1 - risk (L ∘ y) Δ z'.1| / (2 * ε * (risk (L ∘ y) d z.1 - risk (L ∘ y) d z'.1)))
  have hN1 : 0 < N + 1 := Nat.succ_pos N
  have hst := hstep (N + 1) hN1
  have hNr : (0 : ℝ) < N + 1 := by positivity
  have hmul : (N + 1 : ℝ) * (2 * ε * (risk (L ∘ y) d z.1 - risk (L ∘ y) d z'.1)) ≤
      risk (L ∘ y) Δ z.1 - risk (L ∘ y) Δ z'.1 := by
    have := mul_le_mul_of_nonneg_left hst hNr.le
    rw [Nat.cast_add,Nat.cast_one] at this
    have hr : (N + 1 : ℝ) * (1 / (N + 1 : ℝ) * (risk (L ∘ y) Δ z.1 - risk (L ∘ y) Δ z'.1)) =
        risk (L ∘ y) Δ z.1 - risk (L ∘ y) Δ z'.1 := by field_simp
    linarith
  have hgt2 : |risk (L ∘ y) Δ z.1 - risk (L ∘ y) Δ z'.1| <
      (N + 1 : ℝ) * (2 * ε * (risk (L ∘ y) d z.1 - risk (L ∘ y) d z'.1)) := by
    have := (div_lt_iff₀ hpos).mp (hN.trans (lt_add_one (N : ℝ)))
    linarith
  linarith [(le_abs_self _).trans_lt hgt2]

theorem mesh_eq (h : Test a L ψ) (hm : m < q₀) (hm' : m' < q₀)
    (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq₀' : q₀ ≤ q') (hq₁' : q' ≤ q₁)
    (hy : ∀ i, y i < q₀ ∨ q₁ < y i)
    {p₀ p₁ : Law Y} (hp₀ : ∀ i, 0 < p₀.val i) (hp₁ : ∀ i, 0 < p₁.val i)
    (hs₀ : stat a m q₀ y p₀.val = 0) (hs₁ : stat a m' q₀ y p₁.val = 0)
    {d : Vector Y} (hsum : ∑ i, d i = 0) (hd : stat a m q₀ y d = 0)
    {z z' : Chart} (hz : Global a m q L z) (hz' : Global a m' q' L z') :
    risk (L ∘ y) d z.1 = risk (L ∘ y) d z'.1 := by
  have h1 := mesh_le h hm hm' hq₀ hq₁ hq₀' hq₁' hy hp₀ hp₁ hs₀ hs₁ hsum hd hz hz'
  have h2 := mesh_le h hm hm' hq₀ hq₁ hq₀' hq₁' hy hp₀ hp₁ hs₀ hs₁
    (d := -d) (by simp [hsum]) (by simp [hd]) hz hz'
  have hneg (u : E) : risk (L ∘ y) (-d) u = -risk (L ∘ y) d u := by
    simp [risk,Finset.sum_neg_distrib]
  rw [hneg,hneg] at h2
  linarith

theorem extendLaw (ha : 0 < a) (hb : a < 1) {x₀ x₁ x₂ : ℝ}
    (h₀ : x₀ < m) (h₁ : m < x₁) (hq : x₁ < q₀) (h₂ : q₀ < x₂)
    (y' : Vector Z) :
    ∃ p : Law (Fin 3 ⊕ Z), (∀ i, 0 < p.val i) ∧
      stat a m q₀ (Sum.elim (triY x₀ x₁ x₂) y') p.val = 0 := by
  let y₀ := triY x₀ x₁ x₂
  let p₀ := triLaw ha hb h₀ h₁
  have hp₀ := triLaw_pos ha hb h₀ h₁
  have hs₀ := triLaw_stat ha hb h₀ h₁ hq h₂
  let U : Pair := ∑ j : Z, col a m q₀ (y' j)
  obtain ⟨w₀,hw₀s,hw₀sum⟩ := solve3 (a := a) (m := m) (h₀.trans h₁) hq h₂ (-U.1) (-U.2) (-(Fintype.card Z : ℝ))
  have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ k : Fin 3, 0 < p₀.val k + ε * w₀ k := by
    have hn : ∀ᶠ ε : ℝ in 𝓝 0, ∀ k : Fin 3, 0 < p₀.val k + ε * w₀ k := by
      refine eventually_all.mpr fun k => ?_
      have hc : Continuous (fun ε : ℝ => p₀.val k + ε * w₀ k) := by fun_prop
      exact (isOpen_lt continuous_const hc).mem_nhds (by simpa using hp₀ k)
    have hw : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    exact (hw.and (hn.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ε,hε0,hεp⟩ := hε
  let pv : Vector (Fin 3 ⊕ Z) := Sum.elim (fun k => p₀.val k + ε * w₀ k) (fun _ => ε)
  have hpv : ∀ i, 0 < pv i := by rintro (k|j); exact hεp k; exact hε0
  have htot : ∑ i, pv i = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [pv,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib,← Finset.mul_sum,
      p₀.property.2,hw₀sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  refine ⟨⟨pv,fun i => (hpv i).le,htot⟩,hpv,?_⟩
  rw [stat_apply,Fintype.sum_sum_type]
  have hL1 : ∑ k : Fin 3, (p₀.val k + ε * w₀ k) • col a m q₀ (y₀ k) =
      stat a m q₀ y₀ p₀.val + ε • stat a m q₀ y₀ w₀ := by
    rw [stat_apply,stat_apply,Finset.smul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_smul,smul_smul]
  have hL2 : ∑ j : Z, ε • col a m q₀ (y' j) = ε • U := by rw [← Finset.smul_sum]
  change (∑ k : Fin 3, (p₀.val k + ε * w₀ k) • col a m q₀ (y₀ k)) +
    (∑ j : Z, ε • col a m q₀ (y' j)) = 0
  rw [hL1,hL2,hs₀,zero_add,hw₀s]
  ext <;> simp [U]

theorem high_inv_of_lt (h : Test a L ψ) (hm : m < min q q') (hm' : m' < min q q')
    {y₁ y₂ : ℝ} (h₁ : max q q' < y₁) (h₂ : max q q' < y₂)
    {z z' : Chart} (hz : Global a m q L z) (hz' : Global a m' q' L z') :
    L y₁ z.1 - L y₂ z.1 = L y₁ z'.1 - L y₂ z'.1 := by
  let q₀ := min q q'
  let q₁ := max q q'
  let x₀ := min m m' - 1
  let x₁ := (max m m' + q₀) / 2
  let x₂ := q₁ + 1
  have h₀ : x₀ < m := by dsimp [x₀]; linarith [min_le_left m m']
  have h₀' : x₀ < m' := by dsimp [x₀]; linarith [min_le_right m m']
  have hx₁ : m < x₁ := by dsimp [x₁]; linarith [le_max_left m m', hm]
  have hx₁' : m' < x₁ := by dsimp [x₁]; linarith [le_max_right m m', hm']
  have hq : x₁ < q₀ := by dsimp [x₁]; linarith [max_lt hm hm']
  have hq₂ : q₀ < x₂ := by dsimp [x₂,q₀,q₁]; linarith [min_le_max (a := q) (b := q')]
  let y_ext : Vector (Fin 2) := ![y₁, y₂]
  obtain ⟨p₀,hp₀,hs₀⟩ := extendLaw h.pos h.lt h₀ hx₁ hq hq₂ y_ext
  obtain ⟨p₁,hp₁,hs₁⟩ := extendLaw h.pos h.lt h₀' hx₁' hq hq₂ y_ext
  let Y' := Fin 3 ⊕ Fin 2
  let y' : Vector Y' := Sum.elim (triY x₀ x₁ x₂) y_ext
  let d : Vector Y' := Sum.elim 0 ![1, -1]
  have hy' : ∀ i, y' i < q₀ ∨ q₁ < y' i := by
    rintro (k|j)
    · fin_cases k
      · left; simpa [y',triY] using (h₀.trans hx₁).trans hq
      · left; simpa [y',triY] using hq
      · right; simp [y',triY,x₂]
    · fin_cases j
      · right; exact h₁
      · right; exact h₂
  have hd_sum : ∑ i, d i = 0 := by rw [Fintype.sum_sum_type]; simp [d,Fin.sum_univ_two]
  have hd_stat : stat a m q₀ y' d = 0 := by
    rw [stat_apply,Fintype.sum_sum_type]
    have hq1 : q₀ ≤ q₁ := min_le_max
    have hy1 : ¬ y₁ < q₀ := not_lt.mpr (hq1.trans h₁.le)
    have hy2 : ¬ y₂ < q₀ := not_lt.mpr (hq1.trans h₂.le)
    ext <;> simp [d,y',y_ext,Fin.sum_univ_two,col,hy1,hy2]
  have heq := mesh_eq h hm hm' (min_le_left _ _) (le_max_left _ _) (min_le_right _ _)
    (le_max_right _ _) hy' hp₀ hp₁ hs₀ hs₁ hd_sum hd_stat hz hz'
  have hsimp (u : E) : risk (L ∘ y') d u = L y₁ u - L y₂ u := by
    unfold risk; dsimp [Y']; rw [Fintype.sum_sum_type]
    simp [d,y',y_ext,Fin.sum_univ_two]; ring
  rw [hsimp,hsimp] at heq
  exact heq

theorem high_inv (h : Test a L ψ) (hm : m < q) (hm' : m' < q')
    {y₁ y₂ : ℝ} (h₁ : max q q' < y₁) (h₂ : max q q' < y₂)
    {z z' : Chart} (hz : Global a m q L z) (hz' : Global a m' q' L z') :
    L y₁ z.1 - L y₂ z.1 = L y₁ z'.1 - L y₂ z'.1 := by
  let m₀ := min (min m m') (min q q') - 1
  have hm₀q : m₀ < q := by dsimp [m₀]; linarith [min_le_right (min m m') (min q q'), min_le_left q q']
  have hm₀q' : m₀ < q' := by dsimp [m₀]; linarith [min_le_right (min m m') (min q q'), min_le_right q q']
  obtain ⟨z₁,hz₁⟩ := h.global hm₀q
  obtain ⟨z₂,hz₂⟩ := h.global hm₀q'
  have hA := high_inv_of_lt h (lt_min hm hm) (lt_min hm₀q hm₀q)
    (max_lt ((le_max_left q q').trans_lt h₁) ((le_max_left q q').trans_lt h₁))
    (max_lt ((le_max_left q q').trans_lt h₂) ((le_max_left q q').trans_lt h₂)) hz hz₁
  have hB := high_inv_of_lt h (lt_min hm₀q hm₀q') (lt_min hm₀q hm₀q') h₁ h₂ hz₁ hz₂
  have hC := high_inv_of_lt h (lt_min hm₀q' hm₀q') (lt_min hm' hm')
    (max_lt ((le_max_right q q').trans_lt h₁) ((le_max_right q q').trans_lt h₁))
    (max_lt ((le_max_right q q').trans_lt h₂) ((le_max_right q q').trans_lt h₂)) hz₂ hz'
  linarith

theorem low_inv_of_lt (h : Test a L ψ) (hm : m < min q q') (hm' : m' < min q q')
    {y₁ y₂ y₃ : ℝ} (h₁ : y₁ < min q q') (h₂ : y₂ < min q q') (h₃ : y₃ < min q q')
    {z z' : Chart} (hz : Global a m q L z) (hz' : Global a m' q' L z') :
    (y₃ - y₂) * L y₁ z.1 - (y₃ - y₁) * L y₂ z.1 + (y₂ - y₁) * L y₃ z.1 =
      (y₃ - y₂) * L y₁ z'.1 - (y₃ - y₁) * L y₂ z'.1 + (y₂ - y₁) * L y₃ z'.1 := by
  let q₀ := min q q'
  let q₁ := max q q'
  let x₀ := min m m' - 1
  let x₁ := (max m m' + q₀) / 2
  let x₂ := q₁ + 1
  have h₀ : x₀ < m := by dsimp [x₀]; linarith [min_le_left m m']
  have h₀' : x₀ < m' := by dsimp [x₀]; linarith [min_le_right m m']
  have hx₁ : m < x₁ := by dsimp [x₁]; linarith [le_max_left m m', hm]
  have hx₁' : m' < x₁ := by dsimp [x₁]; linarith [le_max_right m m', hm']
  have hq : x₁ < q₀ := by dsimp [x₁]; linarith [max_lt hm hm']
  have hq₂ : q₀ < x₂ := by dsimp [x₂,q₀,q₁]; linarith [min_le_max (a := q) (b := q')]
  let y_ext : Vector (Fin 3) := ![y₁, y₂, y₃]
  obtain ⟨p₀,hp₀,hs₀⟩ := extendLaw h.pos h.lt h₀ hx₁ hq hq₂ y_ext
  obtain ⟨p₁,hp₁,hs₁⟩ := extendLaw h.pos h.lt h₀' hx₁' hq hq₂ y_ext
  let Y' := Fin 3 ⊕ Fin 3
  let y' : Vector Y' := Sum.elim (triY x₀ x₁ x₂) y_ext
  let d : Vector Y' := Sum.elim 0 ![y₃ - y₂, -(y₃ - y₁), y₂ - y₁]
  have hy' : ∀ i, y' i < q₀ ∨ q₁ < y' i := by
    rintro (k|j)
    · fin_cases k
      · left; simpa [y',triY] using (h₀.trans hx₁).trans hq
      · left; simpa [y',triY] using hq
      · right; simp [y',triY,x₂]
    · fin_cases j
      · left; exact h₁
      · left; exact h₂
      · left; exact h₃
  have hd_sum : ∑ i, d i = 0 := by rw [Fintype.sum_sum_type]; simp [d,Fin.sum_univ_three]
  have hd_stat : stat a m q₀ y' d = 0 := by
    rw [stat_apply,Fintype.sum_sum_type]
    have h1' : y₁ < q₀ := h₁
    have h2' : y₂ < q₀ := h₂
    have h3' : y₃ < q₀ := h₃
    ext
    · simp [d,y',y_ext,Fin.sum_univ_three,col,h1',h2',h3']; ring
    · simp [d,y',y_ext,Fin.sum_univ_three,col,h1',h2',h3']; ring
  have heq := mesh_eq h hm hm' (min_le_left _ _) (le_max_left _ _) (min_le_right _ _)
    (le_max_right _ _) hy' hp₀ hp₁ hs₀ hs₁ hd_sum hd_stat hz hz'
  have hsimp (u : E) : risk (L ∘ y') d u =
      (y₃ - y₂) * L y₁ u - (y₃ - y₁) * L y₂ u + (y₂ - y₁) * L y₃ u := by
    unfold risk; dsimp [Y']; rw [Fintype.sum_sum_type]
    simp [d,y',y_ext,Fin.sum_univ_three]; ring
  rw [hsimp,hsimp] at heq
  exact heq

theorem low_inv (h : Test a L ψ) (hm : m < q) (hm' : m' < q')
    {y₁ y₂ y₃ : ℝ} (h₁ : y₁ < min q q') (h₂ : y₂ < min q q') (h₃ : y₃ < min q q')
    {z z' : Chart} (hz : Global a m q L z) (hz' : Global a m' q' L z') :
    (y₃ - y₂) * L y₁ z.1 - (y₃ - y₁) * L y₂ z.1 + (y₂ - y₁) * L y₃ z.1 =
      (y₃ - y₂) * L y₁ z'.1 - (y₃ - y₁) * L y₂ z'.1 + (y₂ - y₁) * L y₃ z'.1 := by
  let m₀ := min (min m m') (min q q') - 1
  have hm₀q : m₀ < q := by dsimp [m₀]; linarith [min_le_right (min m m') (min q q'), min_le_left q q']
  have hm₀q' : m₀ < q' := by dsimp [m₀]; linarith [min_le_right (min m m') (min q q'), min_le_right q q']
  obtain ⟨z₁,hz₁⟩ := h.global hm₀q
  obtain ⟨z₂,hz₂⟩ := h.global hm₀q'
  have hA := low_inv_of_lt h (lt_min hm hm) (lt_min hm₀q hm₀q)
    (lt_min (h₁.trans_le (min_le_left q q')) (h₁.trans_le (min_le_left q q')))
    (lt_min (h₂.trans_le (min_le_left q q')) (h₂.trans_le (min_le_left q q')))
    (lt_min (h₃.trans_le (min_le_left q q')) (h₃.trans_le (min_le_left q q'))) hz hz₁
  have hB := low_inv_of_lt h (lt_min hm₀q hm₀q') (lt_min hm₀q hm₀q') h₁ h₂ h₃ hz₁ hz₂
  have hC := low_inv_of_lt h (lt_min hm₀q' hm₀q') (lt_min hm' hm')
    (lt_min (h₁.trans_le (min_le_right q q')) (h₁.trans_le (min_le_right q q')))
    (lt_min (h₂.trans_le (min_le_right q q')) (h₂.trans_le (min_le_right q q')))
    (lt_min (h₃.trans_le (min_le_right q q')) (h₃.trans_le (min_le_right q q'))) hz₂ hz'
  linarith

def Test.chart (h : Test a L ψ) {m q : ℝ} (hmq : m < q) : Chart := (h.global hmq).choose

theorem Test.chart_global (h : Test a L ψ) {m q : ℝ} (hmq : m < q) :
    Global a m q L (h.chart hmq) := (h.global hmq).choose_spec

def Test.hBase (h : Test a L ψ) (x : ℝ) : ℝ :=
  let u := (h.chart (by linarith : min x 0 - 2 < min x 0 - 1)).1
  L x u - L 0 u

def Test.lBase (h : Test a L ψ) (x : ℝ) : ℝ :=
  let u := (h.chart (by linarith [le_max_right x 1] : (0 : ℝ) < max x 1 + 1)).1
  L x u - (1 - x) * L 0 u - x * L 1 u

def Test.coefA (h : Test a L ψ) (m : ℝ) (z : Chart) : ℝ :=
  (L m z.1 - h.lBase m) - (L (m - 1) z.1 - h.lBase (m - 1))

def Test.coefB (h : Test a L ψ) (m : ℝ) (z : Chart) : ℝ :=
  (L m z.1 - h.lBase m) - m * h.coefA m z

def Test.coefC (h : Test a L ψ) (q : ℝ) (z : Chart) : ℝ :=
  L (q + 1) z.1 - h.hBase (q + 1)

theorem Test.high_eq (h : Test a L ψ) (hmq : m < q) {z : Chart} (hz : Global a m q L z)
    {y : ℝ} (hy : q < y) : L y z.1 = h.hBase y + h.coefC q z := by
  let qStar := min (min q (min y 0)) (q + 1) - 1
  have hmStar : qStar - 1 < qStar := by linarith
  let zStar := h.chart hmStar
  have hzStar := h.chart_global hmStar
  have h1 : h.hBase y = L y zStar.1 - L 0 zStar.1 := by
    unfold Test.hBase
    apply high_inv h (by linarith) hmStar _ _ (h.chart_global _) hzStar
    · rw [max_lt_iff]; exact ⟨by linarith [min_le_left y 0], by dsimp [qStar]; linarith [min_le_left q (min y 0), min_le_right q (min y 0), min_le_left (min q (min y 0)) (q + 1), min_le_left y 0]⟩
    · rw [max_lt_iff]; exact ⟨by linarith [min_le_right y 0], by dsimp [qStar]; linarith [min_le_right q (min y 0), min_le_left (min q (min y 0)) (q + 1), min_le_right y 0]⟩
  have h2 : h.hBase (q + 1) = L (q + 1) zStar.1 - L 0 zStar.1 := by
    unfold Test.hBase
    apply high_inv h (by linarith) hmStar _ _ (h.chart_global _) hzStar
    · rw [max_lt_iff]; exact ⟨by linarith [min_le_left (q + 1) 0], by dsimp [qStar]; linarith [min_le_right (min q (min y 0)) (q + 1)]⟩
    · rw [max_lt_iff]; exact ⟨by linarith [min_le_right (q + 1) 0], by dsimp [qStar]; linarith [min_le_right q (min y 0), min_le_left (min q (min y 0)) (q + 1), min_le_right y 0]⟩
  have h3 : L y z.1 - L (q + 1) z.1 = L y zStar.1 - L (q + 1) zStar.1 := by
    apply high_inv h hmq hmStar _ _ hz hzStar
    · rw [max_lt_iff]; exact ⟨hy, by dsimp [qStar]; linarith [min_le_left q (min y 0), min_le_left (min q (min y 0)) (q + 1)]⟩
    · rw [max_lt_iff]; exact ⟨by linarith, by dsimp [qStar]; linarith [min_le_right (min q (min y 0)) (q + 1)]⟩
  unfold Test.coefC; linarith

theorem Test.low_eq (h : Test a L ψ) (hmq : m < q) {z : Chart} (hz : Global a m q L z)
    {y : ℝ} (hy : y < q) : L y z.1 = h.lBase y + h.coefA m z * y + h.coefB m z := by
  let qStar := max (max q 1) (max y m) + 1
  have hmStar : (0 : ℝ) < qStar := by dsimp [qStar]; linarith [le_max_right q 1, le_max_left (max q 1) (max y m)]
  let zStar := h.chart hmStar
  have hzStar := h.chart_global hmStar
  have hl (x : ℝ) (hx : x < qStar) : h.lBase x = L x zStar.1 - (1 - x) * L 0 zStar.1 - x * L 1 zStar.1 := by
    unfold Test.lBase
    have hx0 : (0 : ℝ) < max x 1 + 1 := by linarith [le_max_right x 1]
    have heq := low_inv h hx0 hmStar
      (y₁ := 0) (y₂ := 1) (y₃ := x)
      (lt_min hx0 hmStar)
      (lt_min (by linarith [le_max_right x 1]) (by dsimp [qStar]; linarith [le_max_right q 1, le_max_left (max q 1) (max y m)]))
      (lt_min (by linarith [le_max_left x 1]) hx)
      (h.chart_global hx0) hzStar
    linarith
  have hq_lt : q < qStar := by dsimp [qStar]; linarith [le_max_left q 1, le_max_left (max q 1) (max y m)]
  have h1 := hl y (hy.trans hq_lt)
  have h2 := hl m (hmq.trans hq_lt)
  have h3 := hl (m - 1) (by linarith [hmq.trans hq_lt])
  have htr := low_inv h hmq hmStar (y₁ := m - 1) (y₂ := m) (y₃ := y)
    (lt_min (by linarith) (by linarith)) (lt_min hmq (hmq.trans hq_lt))
    (lt_min hy (hy.trans hq_lt)) hz hzStar
  unfold Test.coefB Test.coefA
  nlinarith

end ConvexReports.Targets.Plane
