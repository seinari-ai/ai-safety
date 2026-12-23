import ConvexReports.Hull

/-!
# Characterization by vertical fibers

Each row contributes a single site and a vector of heights. Take the convex
hull of the sites and, for each outcome, the convex hull of the lifted sites.
Feasibility is decided by the bottom heights over each site in the first hull.
-/

noncomputable section
open Set
open scoped Classical
namespace ConvexReports.Domain

variable {Y I A E : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : I → Vector Y} {Γ : I → Set A} {S : Set E} {L : Loss Y E}

def record (L : Loss Y E) (v : I → S) : Marks Y I E :=
  ⟨fun i => v i, fun i y => L y (v i)⟩

theorem recorded (hp : ∀ i y, 0 ≤ P i y) (hL : Sections S L) (v : I → S) :
    (record L v).regular ∧ (record L v).base ⊆ S ∧ ∀ i, ∀ x ∈ (record L v).base,
      risk L (P i) x ≤ (record L v).bill P i x := by
  obtain ⟨hs,hr,hb⟩ := (record L v).under hL (fun i => (v i).property) (fun _ _ => le_rfl)
  exact ⟨hr,hs,fun i x hx => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hb y x hx) (hp i y)⟩

def CanElicit (P : I → Vector Y) (Γ : I → Set A) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∃ (S : Set E) (L : Loss Y E) (ψ : S → A), Sections S L ∧ Indirect P Γ (within S L) ψ

def CanCalibrate (P : I → Vector Y) (Γ : I → Set A) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∃ (S : Set E) (L : Loss Y E) (ψ : S → A), Sections S L ∧ Calibrated P Γ (within S L) ψ

theorem via_iff : Via P Γ E ↔ CanElicit P Γ E ∨ CanCalibrate P Γ E := by
  constructor
  · rintro ⟨S,L,ψ,hL,he|hc⟩
    · exact .inl ⟨_,_,_,hL,he⟩
    · exact .inr ⟨_,_,_,hL,hc⟩
  · rintro (⟨S,L,ψ,hL,he⟩|⟨S,L,ψ,hL,hc⟩)
    · exact ⟨_,_,_,hL,.inl he⟩
    · exact ⟨_,_,_,hL,.inr hc⟩

variable [Nonempty I]

theorem elicitation_iff_marks (hp : ∀ i y, 0 ≤ P i y) :
    CanElicit P Γ E ↔ ∃ M : Marks Y I E, M.exactData P Γ := by
  constructor
  · rintro ⟨S,L,ψ,hL,he⟩
    choose v hv using fun i => (he i).1
    obtain ⟨hr,hs,hb⟩ := recorded hp hL v
    refine ⟨record L v,hr,fun i x hx => (hv i ⟨x,hs hx⟩).trans (hb i x hx),fun x hx => ?_⟩
    refine ⟨ψ ⟨x,hs hx⟩,fun i hi => (he i).2 _ (fun u => ?_)⟩
    exact (hb i x hx).trans (hi.trans (hv i u))
  · rintro ⟨M,hr,hm,hc⟩
    choose ψ hψ using fun x : M.base => hc x x.property
    let v (i : I) : M.base := ⟨M.site i,M.site_mem i⟩
    refine ⟨M.base,M.top,ψ,M.sections hr,fun i => ⟨⟨v i,fun u => ?_⟩,fun u hu => ?_⟩⟩
    · exact (M.anchored_hull hp hr i).trans (hm i u u.property)
    · exact hψ u i ((hu (v i)).trans (M.anchored_hull hp hr i))

theorem calibration_iff_marks (hp : ∀ i y, 0 ≤ P i y) :
    CanCalibrate P Γ E ↔ ∃ M : Marks Y I E, M.gapData P Γ := by
  constructor
  · rintro ⟨S,L,ψ,hL,hc⟩
    choose a ha using fun i => (hc i).1
    choose v ε hε he using fun i => (hc i).2
    obtain ⟨hr,hs,hb⟩ := recorded hp hL v
    let t (i : I) := risk L (P i) (v i) + ε i / 2
    refine ⟨record L v,hr,a,t,fun i x hx => ?_,fun i => lt_add_of_pos_right _ (half_pos (hε i)),
      fun x hx => ⟨ψ ⟨x,hs hx⟩,fun i hi => ?_⟩⟩
    · exact (ha i (mem_range_self (⟨x,hs hx⟩ : S))).trans (hb i x hx)
    · by_contra hn
      have h : risk L (P i) (v i) + ε i ≤ risk L (P i) x := he i ⟨x,hs hx⟩ hn
      unfold t at hi
      linarith [hb i x hx,hε i]
  · rintro ⟨M,hr,a,t,ha,ht,hc⟩
    choose ψ hψ using fun x : M.base => hc x x.property
    let v (i : I) : M.base := ⟨M.site i,M.site_mem i⟩
    refine ⟨M.base,M.top,ψ,M.sections hr,fun i => ⟨⟨a i,?_⟩,v i,t i - M.cost P i,
      sub_pos.mpr (ht i), fun u hu => ?_⟩⟩
    · rintro _ ⟨u,rfl⟩; exact ha i u u.property
    · have h : t i < M.bill P i u := lt_of_not_ge fun h => hu (hψ u i h)
      change M.bill P i (M.site i) + _ ≤ M.bill P i u
      linarith [M.anchored_hull hp hr i]

end ConvexReports.Domain
