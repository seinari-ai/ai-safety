import Pure.UniversalPrior.MaskedRates
import Pure.UniversalPrior.MaskedRound
import Pure.UniversalPrior.MaskedGeometry

/-! The reserve uses the lower slack; funding uses the larger cell rate.
Zero cylinders are allowed. All reachable roots have positive mass since
an issued trial is supported and has a positive sibling transition. -/
namespace UniversalPrior.Masked
open MeasureTheory Weak
open scoped Classical
variable {M : Word → ℝ} {a : Program} {T K : Event} {B : SBatches}

theorem reach_pos (w : System) (hg : Legal w T K) {i v} (hv : reach w K i v) : 0 < w.μ v.1 := by
  induction hv with
  | refl => change 0 < w.μ []; rw [w.src.root]; norm_num
  | tail _ step _ =>
    obtain ⟨y,hy,rfl⟩ := step
    obtain ⟨row,hp⟩ := hg.valid i _ _ (hg.issued i _ _ hy)
    exact w.sib_pos y row hp

private theorem gain (w : System) {c : ℝ} (hc : 0 ≤ c) (hl : c ≤ 1) (i : ℕ) :
    c + price w i / 2 < (price w i + (1-w.ρ i)*c) * (1-w.ρ i/16) := by
  have hp := w.ρ_pos i
  have he := w.ρ_lt i
  have hb : price w i + (1-w.ρ i)*c ≤ 17 := by unfold price; nlinarith
  unfold price at *
  linarith only [hp, mul_le_of_le_one_right hp.le hl, mul_le_mul_of_nonneg_left hb hp.le]

private theorem restarts_pay (w : System) (hr : SReady w M a T K B) (hm : Semimeasure M)
    {i : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ v, reach w K i v → c * (scale w i v.2 * w.μ v.1) ≤ M v.1)
    {v : Round} (hv : reach w K i v) :
    ((price w i + (1-w.ρ i)*c) * scale w i v.2) * mass w (opens (K i v)) ≤ M v.1 := by
  have hp : 0 < price w i := mul_pos (by norm_num) (w.ρ_pos i)
  refine CylinderLaw.quote_union (ν := w.ν) (μ := w.μ) w.cylinder hm (mul_pos (add_pos_of_pos_of_nonneg hp
    (mul_nonneg (keep_nonneg w i) hc)) (scale_pos w _ _)) ?_
  intro y hy
  refine ⟨hr.legal.root i v y (hr.legal.issued i v y hy),?_⟩
  have cost := (hr.paid i v y hy).le
  have next := hl (restart w v y) (hv.tail ⟨y,hy,rfl⟩)
  have liveY := hr.legal.valid i v y (hr.legal.issued i v y hy)
  change c * (scale w i (restart w v y).2 * w.μ (y++[!w.x])) ≤ M (y++[!w.x]) at next
  rw [cancel w i v y liveY] at next
  have extra := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (w.cell_mass i y liveY.1) (scale_pos w i v.2).le) hc
  have both : M (y++[w.x]) + M (y++[!w.x]) ≤ M y := by
    cases w.x <;> simpa [add_comm] using hm.step y
  linarith only [cost,next,both,extra]

/-- Minimize the ratio at reachable roots. If the chosen root had no
positive remnant, cuts would cover at least `1 - ρ/16` of that cylinder.
Their payments plus the restart lower bound exceed the root budget. -/
theorem positive_budget (w : System) (hu : Semimeasure M) (hr : SReady w M a T K B) (i : ℕ) :
    ∃ v, reach w K i v ∧ 0 < mass w (sremnant w K B i v) := by
  let weight := fun v : Round => scale w i v.2 * w.μ v.1
  let f := fun v : Round => M v.1 / weight v
  let S := f '' {v | reach w K i v}
  have hi : f initial ∈ S := ⟨initial,Relation.ReflTransGen.refl,rfl⟩
  have hw (v : Round) (hv : reach w K i v) : 0 < weight v :=
    mul_pos (scale_pos w _ _) (reach_pos w hr.legal hv)
  have h0 : 0 ∈ lowerBounds S := by
    rintro _ ⟨v,hv,rfl⟩; exact div_nonneg (hu.nonneg _) (hw v hv).le
  have hs : IsGLB S (sInf S) := isGLB_csInf ⟨_,hi⟩ ⟨0,h0⟩
  have ha : 0 ≤ sInf S := hs.2 h0
  have he : sInf S ≤ 1 := (hs.1 hi).trans (by simpa [f,weight,initial,scale,w.rates.zero,w.src.root] using hu.root)
  have hl (v : Round) (hv : reach w K i v) : sInf S * weight v ≤ M v.1 :=
    (le_div_iff₀ (hw v hv)).mp (hs.1 ⟨v,hv,rfl⟩)
  have hp : 0 < price w i := mul_pos (by norm_num) (w.ρ_pos i)
  obtain ⟨_,⟨v,hv,rfl⟩,hlt⟩ := (isGLB_lt_iff hs).mp (lt_add_of_pos_right _ (half_pos hp))
  refine ⟨v,hv,?_⟩
  by_contra! bad
  let F := ⋃ n : ℕ, (sclear w i (B i v n))ᶜ
  have sub : Weak.cyl v.1 ⊆ sremnant w K B i v ∪ F ∪ opens (K i v) := by
    intro α hx
    apply or_iff_not_imp_right.mpr; intro hn
    apply or_iff_not_imp_right.mpr; intro ht
    exact ⟨⟨hx,fun y hy hc => hn ⟨y,hy,hc⟩⟩,fun j => by
      by_contra hj; exact ht (Set.mem_iUnion.mpr ⟨j,hj⟩)⟩
  have hlow : (1-w.ρ i/16) * w.μ v.1 ≤ mass w (opens (K i v)) := by
    have h : mass w (Weak.cyl v.1) ≤ mass w (sremnant w K B i v) + mass w F + mass w (opens (K i v)) :=
      (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
    have ht := tail_budget w hr.one (fun _ _ _ _ hh => (hr.shape _ _ _ _ hh).1) i v 0 (x := v.1) rfl (reach_pos w hr.legal hv)
    simp only [Nat.zero_add] at ht
    have hρ := mul_le_mul_of_nonneg_right (w.slack_le i) (reach_pos w hr.legal hv).le
    rw [show mass w (Weak.cyl v.1) = w.μ v.1 from w.cylinder _] at h ht
    linarith only [bad,h,ht,hρ]
  have hn := mul_pos (add_pos_of_pos_of_nonneg hp (mul_nonneg (keep_nonneg w i) ha)) (scale_pos w i v.2)
  have hk := (mul_le_mul_of_nonneg_left hlow hn.le).trans (restarts_pay w hr hu ha hl hv)
  have hm := (div_lt_iff₀ (hw v hv)).mp hlt
  have hh := mul_lt_mul_of_pos_right (gain w ha he i) (hw v hv)
  unfold weight at hm hh
  linarith only [hm,hk,hh]

/-- In units of the guaranteed reserve, at most 8/32 is lost to the current
approximation and zone, 2/32 to later bans, 4/32 to previous bans,
2/32 to the mask and 1/32 to approximation error. -/
theorem survivor_mass (w : System) (hr : SReady w M a T K B) {i v j h l} (hh : h ∈ B i v j)
    (ha : answer w a i v j l) {P : Set Path}
    (he : mass w (closedList l \ P) ≤ 1/((prec w i v j:ℝ)+1)) :
    15/32 * (w.slack i * mass w (Weak.cyl h.1)) ≤
      mass w (((P ∩ sremnant w K B i v) ∩ domain h) ∩ {α | w.good (pref α h.2.1)}) := by
  let A := (closedList l ∩ zone K i v) ∩ Weak.cyl h.1
  let G := {α : Path | w.good (pref α h.2.1)}
  let L := Weak.cyl h.1 ∩ (block w i h.2.1 ∩ G)
  let D := ((P ∩ sremnant w K B i v) ∩ domain h) ∩ G
  let F := ⋃ n : ℕ, (sclear w i (B i v (j+1+n)))ᶜ
  let R := sprevious w B i v j ∩ domain h
  let E := closedList l \ P
  obtain ⟨hlen,hd⟩ := hr.shape i v j h hh
  have hp := hr.positive i v j h hh
  have hl : w.slack i * mass w (Weak.cyl h.1) ≤ mass w L := by
    rw [mass,w.cylinder]
    refine (w.reserve i _ _ hd (hr.aligned _ _ _ _ hh)).trans (measureReal_mono ?_)
    exact fun _ ha => ⟨ha.1,⟨ha.2.1.1,ha.2.2⟩,ha.2.1.2⟩
  have ht : mass w F ≤ w.slack i/16 * mass w (Weak.cyl h.1) :=
    tail_budget w hr.one (fun _ _ _ _ hg => (hr.shape _ _ _ _ hg).1) i v (j+1) hlen hp
  have hadd : mass w (A ∪ L) + mass w (A ∩ L) = mass w A + mass w L := by
    have m : MeasurableSet A := (((closedList_clopen _).isClosed.inter
      (closed_zone _ _ _)).inter (cyl_clopen _).isClosed).measurableSet
    rw [Set.union_comm,Set.inter_comm,add_comm (mass w A)]
    exact measureReal_union_add_inter m
  have hb : mass w (A ∪ L) ≤ mass w (Weak.cyl h.1) :=
    measureReal_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_left)
  have sub : A ∩ L ⊆ D ∪ F ∪ R ∪ masked h ∪ E := by
    rintro α ⟨⟨⟨hq,hz⟩,hx⟩,_,hl',good⟩
    apply or_iff_not_imp_right.mpr; intro he'
    apply or_iff_not_imp_right.mpr; intro hm
    apply or_iff_not_imp_right.mpr; intro hr'
    apply or_iff_not_imp_right.mpr; intro hn
    refine ⟨⟨⟨Classical.byContradiction fun hp => he' ⟨hq,hp⟩,hz,fun k => ?_⟩,hx,hm⟩,good⟩
    rcases lt_trichotomy k j with hk|rfl|hk
    · by_contra bad; exact hr' ⟨⟨k,hk,bad⟩,hx,hm⟩
    · rw [batch_one (hr.one _ _ _) hh]
      intro g hg bg
      obtain rfl := List.mem_singleton.mp hg
      exact bg.1.2 hl'
    · by_contra bad
      exact hn (Set.mem_iUnion.mpr ⟨k-(j+1),by rw [Nat.add_sub_of_le hk]; exact bad⟩)
  have hu : mass w (A ∩ L) ≤ mass w D + mass w F + mass w R + mass w (masked h) + mass w E := by
    refine (measureReal_mono sub).trans ?_
    iterate 3 refine (measureReal_union_le _ _).trans (add_le_add_left ?_ _)
    exact measureReal_union_le _ _
  have high : (1-w.slack i/4) * mass w (Weak.cyl h.1) ≤ mass w A := hr.high i v j h hh l ha
  have herr : mass w E ≤ w.slack i/32 * mass w (Weak.cyl h.1) := he.trans (request_bound w hlen hp)
  have hprior : mass w R ≤ w.slack i/8 * mass w (Weak.cyl h.1) := hr.prior i v j h hh
  linarith only [high,hl,ht,hadd,hb,hu,herr,hprior,hr.mask i v j h hh]

/-- The same oracle answers find a candidate and bound the error at the
possibly different cylinder where its permanent trial survives. At every
hit, `hr.legal.valid` supplies both target row and support. -/
theorem schnorr_positive_round (w : System) (hu : Universal M) (ha : Programs a)
    (hr : SReady w M a T K B) (i : ℕ) :
    ∃ v H, reach w K i v ∧ IsClosed H ∧ 0 < mass w H ∧
    ∀ P, Relative.KClosed w.ν P → 0 < mass w (P ∩ H) → ∀ N : ℕ,
      ∃ x : Word, 0 < mass w ((P ∩ H) ∩ Weak.cyl x) ∧ ∃ n ≥ N, ∀ α ∈ H ∩ Weak.cyl x,
        T i v (pref α n) ∧ ¬ charge w M i v (pref α n) ∧ α n = w.x ∧ w.good (pref α n) := by
  obtain ⟨v,hv,hm⟩ := positive_budget w hu.1 hr i
  let H := sremnant w K B i v
  have hc : IsClosed H := by
    have eq : H = zone K i v ∩ ⋂ j, sclear w i (B i v j) := by ext; simp [H,sremnant]
    rw [eq]; exact (closed_zone _ _ _).inter (isClosed_iInter fun j => closed_sclear w _ _)
  refine ⟨v,H,hv,hc,hm,fun P hP hp N => ?_⟩
  obtain ⟨D,hD⟩ := density_for w.ν (hP.isClosed.inter hc) hp (show 1-w.slack i/64 < 1 by linarith [w.slack_pos i])
  obtain ⟨Q,hQ,he⟩ := hP.request
  obtain ⟨j,hj,hj'⟩ := ha Q hQ (max D N)
  have hd : j ≤ depth w i v j := by unfold depth; have := level_ge w i v (j+1); omega
  obtain ⟨x,hx,ht⟩ := hD (depth w i v j) (by omega)
  change (1-w.slack i/64) * mass w (Weak.cyl x) < mass w ((P ∩ H) ∩ Weak.cyl x) at ht
  have hp' : 0 < mass w ((P ∩ H) ∩ Weak.cyl x) :=
    lt_of_le_of_lt (mul_nonneg (by linarith [w.slack_le i,w.ρ_lt i]) measureReal_nonneg) ht
  have xpos : 0 < mass w (Weak.cyl x) := hp'.trans_le (measureReal_mono Set.inter_subset_right)
  have xs : 0 < w.μ x := by rw [← w.cylinder]; exact xpos
  obtain ⟨α,⟨_,hα⟩,hx'⟩ := nonempty_of_measure_ne_zero (μ := w.ν)
    (fun hz => hp'.ne' (by rw [mass,Measure.real,hz]; simp))
  have hl := common_cyl_prefix hα.1.1 hx' (hx ▸ depth_root w i v j)
  let l := Q (prec w i v j)
  have hl' : answer w a i v j l := hj' _
  have herr : mass w (P \ closedList l) + mass w (closedList l \ P) ≤ 1/((prec w i v j:ℝ)+1) := he _
  have thick' : sthick w i 16 (closedList l ∩ H) x := by
    have sub : (P ∩ H) ∩ Weak.cyl x ⊆ ((closedList l ∩ H) ∩ Weak.cyl x) ∪ (P \ closedList l) := by tauto_set
    have hm' : mass w ((P ∩ H) ∩ Weak.cyl x) ≤ mass w ((closedList l ∩ H) ∩ Weak.cyl x) + mass w (P \ closedList l) :=
      (measureReal_mono sub).trans (measureReal_union_le _ _)
    have hb := (le_add_of_nonneg_right measureReal_nonneg).trans (herr.trans (request_bound w hx xs))
    unfold sthick
    linarith only [ht,hm',hb,mul_pos (w.slack_pos i) xpos]
  obtain ⟨h,hh⟩ := hr.found i v j l hl' x hx hl xs thick'
  have hmass := survivor_mass w hr hh hl' ((le_add_of_nonneg_left measureReal_nonneg).trans herr)
  have hchunk : 0 < mass w (Weak.cyl h.1) := by rw [mass,w.cylinder]; exact hr.positive i v j h hh
  have hpos := lt_of_lt_of_le (mul_pos (by norm_num) (mul_pos (w.slack_pos i) hchunk)) hmass
  obtain ⟨z,hz,hsub⟩ := domain_cylinder w.ν hpos
  obtain ⟨hlen,hn⟩ := hr.shape i v j h hh
  refine ⟨z,hz,h.2.1,by omega,fun β hβ => ?_⟩
  obtain ⟨hdom,good⟩ := hsub hβ.2
  obtain ⟨ht',hc'⟩ := hr.survived i v j h hh β ⟨hβ.1,hdom⟩
  refine ⟨ht',hc',block_bit (w := w) (i := i) ?_,good⟩
  by_contra bad
  exact hβ.1.2 j h hh ⟨⟨hdom.1,bad⟩,hdom.2⟩

#print axioms schnorr_positive_round
end UniversalPrior.Masked
