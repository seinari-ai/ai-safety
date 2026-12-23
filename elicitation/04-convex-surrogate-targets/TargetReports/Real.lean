import TargetReports.Barrier
import TargetReports.Atoms

/-! # Observing the real draw

The conditional criteria are stated directly with Lebesgue integrals.
Restrict an arbitrary competitor to an embedded finite mixture experiment.
An ordered k+2 component experiment suffices to certify both dimensions. -/

noncomputable section
open Set MeasureTheory Module
open scoped Classical
namespace ConvexReports.Targets.Observation

abbrev Class := Set (Measure ℝ)

def allLaws : Class := {μ | IsProbabilityMeasure μ ∧ Integrable (fun y => y) μ}

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Class} {v : Measure ℝ → ℝ} {k : ℕ}

def identified (C : Class) (v : Measure ℝ → ℝ) (R : Measure ℝ → U → ℝ) (ψ : U → ℝ) :=
  ∀ μ ∈ C, (∃ u, ∀ z, R μ u ≤ R μ z) ∧ ∀ u, (∀ z, R μ u ≤ R μ z) → ψ u = v μ

def calibrated (C : Class) (v : Measure ℝ → ℝ) (R : Measure ℝ → U → ℝ) (ψ : U → ℝ) :=
  ∀ μ ∈ C, BddBelow (range (R μ)) ∧ ∀ ε : ℝ, 0 < ε →
    ∃ u δ, 0 < δ ∧ ∀ z, ψ z ∉ Metric.ball (v μ) ε → R μ u + δ ≤ R μ z

def riskAt (S : Set E) (L : Loss ℝ E) (μ : Measure ℝ) (z : S) := ∫ y, L y z.val ∂μ

def Valid (C : Class) (S : Set E) (L : Loss ℝ E) := Domain.Sections S L ∧
  ∀ μ ∈ C, ∀ z ∈ S, Integrable (fun y => L y z) μ

def Fits (C : Class) (v : Measure ℝ → ℝ) (S : Set E) :=
  ∃ (L : Loss ℝ E) (ψ : S → ℝ), Valid C S L ∧ identified C v (riskAt S L) ψ ∧
    calibrated C v (riskAt S L) ψ

def Via (C : Class) (v : Measure ℝ → ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∃ (S : Set E) (L : Loss ℝ E) (ψ : S → ℝ), Valid C S L ∧
    (identified C v (riskAt S L) ψ ∨ calibrated C v (riskAt S L) ψ)

/-- A common scalar scale, followed by a decoder continuous at each optimal scale. -/
theorem transfer {S : Set E} {L : Loss ℝ E} (h : Valid C S L) (t : S → ℝ) (d : ℝ → ℝ)
    (a : Measure ℝ → ℝ) (ha : ∀ μ ∈ C, ContinuousAt d (a μ) ∧ d (a μ) = v μ)
    (ht : ∀ μ ∈ C, ∃ u, ∀ z, (t z-a μ)^2/2 ≤ riskAt S L μ z - riskAt S L μ u) : Fits C v S := by
  have hb (μ) (hm : μ ∈ C) : ∃ u, (∀ z, riskAt S L μ u ≤ riskAt S L μ z) ∧
      ∀ z, (t z-a μ)^2/2 ≤ riskAt S L μ z - riskAt S L μ u := by
    obtain ⟨u,hu⟩ := ht μ hm
    exact ⟨u,fun z => sub_nonneg.mp ((by positivity : 0 ≤ (t z-a μ)^2/2).trans (hu z)),hu⟩
  refine ⟨L,d ∘ t,h,fun μ hm => ?_,fun μ hm => ?_⟩
  · obtain ⟨u,hu,hb'⟩ := hb μ hm
    refine ⟨⟨u,hu⟩,fun z hz => ?_⟩
    have he : t z = a μ := by
      by_contra hn
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn),hb' z,hz u]
    exact (congrArg d he).trans (ha μ hm).2
  obtain ⟨u,hu,hb'⟩ := hb μ hm
  refine ⟨⟨_,forall_mem_range.mpr hu⟩,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (ha μ hm).1 ε hε
  refine ⟨u,δ^2/2,by positivity,fun z hz => ?_⟩
  have hl : δ ≤ |t z-a μ| := le_of_not_gt fun hn => hz (by
    rw [Metric.mem_ball,← (ha μ hm).2]
    exact hd (by rw [Real.dist_eq]; exact hn))
  nlinarith [hb' z,sq_abs (t z-a μ)]

variable (s : Spectrum (Fin k))

/-- Full report space and a quadratic transfer whenever the oriented value is bounded above. -/
theorem bounded (hc : C ⊆ allLaws) {B : ℝ} (hb : ∀ μ ∈ C, s.value μ < B) :
    Fits C s.value (univ : Set (Spectrum.Report (Fin k))) := by
  apply transfer (L := s.score B) _ (fun z => Scale.decode B z.val) id s.value
    (fun _ _ => ⟨continuousAt_id,rfl⟩)
  · intro μ hm
    let _ := (hc hm).1
    obtain ⟨u,hu⟩ := s.upper (hc hm).2 (hb μ hm)
    exact ⟨⟨u,mem_univ _⟩,fun z => hu z.val⟩
  refine ⟨⟨univ_nonempty,convex_univ,s.score_convex B⟩,fun μ hm z _ => ?_⟩
  let _ := (hc hm).1
  exact s.score_integrable (hc hm).2 B z

/-- Full report space under a common lower support endpoint. -/
theorem floor (hc : C ⊆ allLaws) {a : ℝ} (hl : ∀ μ ∈ C, ∀ᵐ y ∂μ, a ≤ y) :
    Fits C s.value (univ : Set (Spectrum.Report (Fin k))) :=
  bounded s hc (B := (∑ j, s.w j * -a) + 1) fun μ hm => by
    let _ := (hc hm).1
    linarith [s.endpoint (hc hm).2 (hl μ hm)]

/-- A single open half-space, for all integrable Borel probability laws. -/
theorem universal (hc : C ⊆ allLaws) : Fits C s.value (Barrier.half (Vector (Fin k))) := by
  refine transfer (L := Barrier.score s) ⟨Barrier.sections s.convex,?_⟩ (fun z => z.val.2)
    Barrier.read (Barrier.scale ∘ s.value) (fun μ _ => ?_) (fun μ hm => ?_)
  · intro μ hm z _
    let _ := (hc hm).1
    exact Barrier.integrable s (hc hm).2 z
  · exact ⟨(continuousAt_id.inv₀ (Barrier.positive (s.value μ)).ne').sub continuousAt_id,
      Barrier.inverse _⟩
  let _ := (hc hm).1
  exact Barrier.upper s (hc hm).2

/-- Reduction to a finite observation experiment, even for a nonattained competitor. -/
theorem reduce {Y : Type*} [Fintype Y] (M : Experiment Y) (hm : ∀ p, M.mix p ∈ C)
    (h : Via C v E) : Value.Via obs (fun p => v (M.mix p)) E := by
  obtain ⟨S,L,ψ,⟨hL,hi⟩,hh⟩ := h
  have hi' (i : Y) (z) (hz : z ∈ S) : Integrable (fun y => L y z) (M.law i) := by
    let p : Law Y := ⟨Pi.single i 1,fun j => by simp only [Pi.single_apply]; split <;> norm_num,
      by simp⟩
    have he : M.mix p = M.law i := by simp [Experiment.mix,p,Pi.single_apply,apply_ite ENNReal.ofReal,ite_smul]
    exact he ▸ hi _ (hm p) _ hz
  have eq (p : Law Y) : risk (Domain.within S (M.integrate L)) p.val = riskAt S L (M.mix p) :=
    funext fun z => (M.integral (fun i => hi' i _ z.property) p).symm
  refine ⟨S,M.integrate L,ψ,M.sections hL hi',?_⟩
  rcases hh with he|hg
  · left; intro p
    unfold Best obs; rw [eq]
    exact he _ (hm p)
  right; intro ε hε p
  unfold FiniteRisk obs; rw [eq]
  exact ⟨(hg _ (hm p)).1,(hg _ (hm p)).2 ε hε⟩

variable [NeZero k] [FiniteDimensional ℝ E]

theorem lower (hs : StrictMono s.α) {M : Experiment (Fin (k+2))} (o : M.Ordered)
    (hm : ∀ p, M.mix p ∈ C) (h : Via C s.value E) : k+1 ≤ finrank ℝ E := by
  exact M.extra s hs (fun j => o.cut j.succ) (fun j => o.separates j.succ)
    (o.means (Fin.succ_pos _)) (reduce M hm h)

/-- Exact convex dimension on all real laws with finite first moment. -/
theorem exact (hs : StrictMono s.α) :
    Fits allLaws s.value (Barrier.half (Vector (Fin k))) ∧
    finrank ℝ (Spectrum.Report (Fin k)) = k+1 ∧
    ∀ d, Via allLaws s.value (Coord d) → k+1 ≤ d := by
  refine ⟨universal s (subset_refl _),by simp,fun d h => ?_⟩
  rw [← dim_coord d]
  let y := fun i : Fin (k+2) => (i.val:ℝ)
  have hy : StrictMono y := fun _ _ h => Nat.cast_lt.mpr h
  exact lower (C := allLaws) s hs (Experiment.ordered_atoms hy) (fun p =>
    ⟨inferInstance,(Experiment.atoms y).finite p⟩) h

theorem cvar {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    Fits allLaws (Shortfall.cvar a) (Barrier.half (Vector (Fin 1))) ∧
    finrank ℝ (Spectrum.Report (Fin 1)) = 2 ∧
    ∀ d, Via allLaws (Shortfall.cvar a) (Coord d) → 2 ≤ d := by
  have he := exact (singleton a ha hb) (fun i j hij => ((Subsingleton.elim i j).not_lt hij).elim)
  rwa [show (singleton a ha hb).value = Shortfall.cvar a from funext (singleton_eq ha hb)] at he

end ConvexReports.Targets.Observation
