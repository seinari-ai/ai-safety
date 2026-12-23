import Pure.UniversalPrior.MaskedRound
import Pure.UniversalPrior.MaskedLegal

namespace UniversalPrior.Masked
open Weak
open MeasureTheory Filter

theorem fit_limit (W : System) (G : Check) (a : Program) (b : PayCheck) (i : ℕ) (v : Round) (q : List Word) (d : ℕ) (r : ℝ) :
    ∀ᶠ t in atTop, ∀ x : Word, x.length = d → (fit W (i,v,q,(sreplay W G a b i v t).1,[],x) r ↔
      0 < W.μ x ∧ sthick W i r (closedList q ∩ zone (scuts (sreplay W G a b)) i v) x) := by
  have clear : sclear W i [] = Set.univ := by ext; simp [sclear]
  simp only [fit,clear,Set.inter_univ,sthick,← in_layerWords]
  apply (eventually_all_finite (layerWords d).finite_toSet).mpr
  intro x _
  suffices hs : ∀ᶠ t in atTop, (1-W.slack i/r) * mass W (Weak.cyl x) ≤ mass W ((closedList q ∩ localZone v (sreplay W G a b i v t).1) ∩ Weak.cyl x) ↔ (1-W.slack i/r) * mass W (Weak.cyl x) ≤ mass W ((closedList q ∩ zone (scuts (sreplay W G a b)) i v) ∩ Weak.cyl x) from hs.mono fun _ ht => and_congr_right fun _ => ht
  let S (t : ℕ) := (closedList q ∩ localZone v (sreplay W G a b i v t).1) ∩ Weak.cyl x
  let Z := (closedList q ∩ zone (scuts (sreplay W G a b)) i v) ∩ Weak.cyl x
  have hc (t) : IsClosed (S t) := ((closedList_clopen q).isClosed.inter
    (closed_zone (fun _ _ y => y ∈ (sreplay W G a b i v t).1) i v)).inter (cyl_clopen x).isClosed
  have hs : Antitone S := by
    rintro r t h α ⟨⟨hq,hr,ha⟩,hx⟩
    exact ⟨⟨hq,hr,fun y hy => ha y (scuts_mono W G a b i v r t h y hy)⟩,hx⟩
  have eq : (⋂ t, S t) = Z := by
    ext α
    rw [Set.mem_iInter]
    constructor
    · intro h
      obtain ⟨⟨hq,hr,_⟩,hx⟩ := h 0
      exact ⟨⟨hq,hr,fun y ⟨t,hy⟩ => (h t).1.2.2 y hy⟩,hx⟩
    · rintro ⟨⟨hq,hr,ha⟩,hx⟩ t
      exact ⟨⟨hq,hr,fun y hy => ha y ⟨t,hy⟩⟩,hx⟩
  by_cases he : (1-W.slack i/r)*mass W (Weak.cyl x) ≤ mass W Z
  · exact Eventually.of_forall fun t => iff_of_true
      (he.trans (measureReal_mono (eq ▸ Set.iInter_subset S t : Z ⊆ S t))) he
  · have ht := tendsto_measure_iInter_atTop (μ := W.ν)
      (fun t => (hc t).measurableSet.nullMeasurableSet) hs ⟨0,measure_ne_top _ _⟩
    rw [eq] at ht
    have ht' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
    exact (ht'.eventually (gt_mem_nhds (lt_of_not_ge he))).mono fun t h => iff_of_false (not_le.mpr h) he

#print axioms fit_limit

end UniversalPrior.Masked
