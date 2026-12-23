import TargetReports.Geometry
import TargetReports.TauCeti.BorsukUlam
import Mathlib.Analysis.Convex.PartitionOfUnity

/-! # Antipodal pairs of experiments

Construct a continuous choice of **pairs** of reports that beat every common
report. This avoids assuming the existence, continuity, or uniqueness of a
minimizer. A coincidence for the differences of the two reports yields a
contradiction by midpoint convexity. -/

noncomputable section
open Set Module Filter Topology
open scoped Classical
namespace ConvexReports.Targets.Sphere

variable {Y I A E U X V : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : I → Vector Y} {Γ : I → Set A}

/-- Two reports beat all common reports by a fixed positive margin. -/
def Split (L : Loss Y U) (p q : Vector Y) :=
  ∃ u v, ∃ ε : ℝ, 0 < ε ∧ ∀ w,
    risk L p u + risk L q v + ε ≤ risk L p w + risk L q w

theorem split {L : Loss Y U} {ψ : U → A} (h : Indirect P Γ L ψ ∨ Calibrated P Γ L ψ)
    (i j k : I) (hm : P k = (1/2:ℝ) • (P i + P j)) (hd : Disjoint (Γ i) (Γ j)) :
    Split L (P i) (P j) := by
  rcases h with he|hc
  · obtain ⟨u,hu⟩ := (he i).1
    obtain ⟨v,hv⟩ := (he j).1
    obtain ⟨w,hw⟩ := (he k).1
    have ht : risk L (P i) u + risk L (P j) v < risk L (P i) w + risk L (P j) w := by
      by_contra! hn
      have ha : Best L (P i) w := fun z => by linarith [hu z,hv w]
      have hb : Best L (P j) w := fun z => by linarith [hv z,hu w]
      exact disjoint_left.mp hd ((he i).2 w ha) ((he j).2 w hb)
    refine ⟨u,v,_,sub_pos.mpr ht,fun z => ?_⟩
    have hg := hw z
    rw [hm,risk_smul,risk_smul,risk_add,risk_add] at hg
    linarith
  obtain ⟨hf,u,a,ha,hu⟩ := hc i
  obtain ⟨hg,v,b,hb,hv⟩ := hc j
  let _ : Nonempty U := ⟨u⟩
  let δ := min a b / 4
  have hδ : 0 < δ := div_pos (lt_min ha hb) (by norm_num)
  have near (p : Vector Y) (hp : FiniteRisk L p) : ∃ z, ∀ w, risk L p z < risk L p w + δ := by
    obtain ⟨_,⟨z,rfl⟩,hz⟩ := exists_lt_of_csInf_lt (range_nonempty (risk L p))
      (lt_add_of_pos_right _ hδ)
    exact ⟨z,fun w => hz.trans_le (add_le_add_left (csInf_le hp (mem_range_self w)) _)⟩
  obtain ⟨x,hx⟩ := near _ hf
  obtain ⟨y,hy⟩ := near _ hg
  refine ⟨x,y,δ/2,half_pos hδ,fun w => ?_⟩
  have hε : 4*δ ≤ a ∧ 4*δ ≤ b := by
    unfold δ; constructor <;> linarith [min_le_left a b,min_le_right a b]
  by_cases hwi : ψ w ∈ Γ i
  · have hnot : ψ w ∉ Γ j := fun h' => disjoint_left.mp hd hwi h'
    linarith [hv w hnot,hx w,hy v,hε.2]
  linarith [hu w hwi,hx u,hy w,hε.1]

variable {S : Set E} {L : Loss Y E}

theorem convex_risk (hc : Domain.Sections S L) {p : Vector Y} (hp : ∀ y, 0 ≤ p y) :
    ConvexOn ℝ S (risk L p) := by
  refine ⟨hc.convex,fun u hu v hv a b ha hb hab => ?_⟩
  simp only [risk,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left
    ((hc.section_convex i).2 hu hv ha hb hab) (hp i)).trans_eq (by
      simp only [smul_eq_mul]; ring)

def pairs (S : Set E) (L : Loss Y E) (p q : Vector Y) : Set (E × E) :=
  {z | z.1 ∈ S ∧ z.2 ∈ S ∧ ∀ w ∈ S,
    risk L p z.1 + risk L q z.2 < risk L p w + risk L q w}

theorem pairs_convex (hc : Domain.Sections S L) {p q : Vector Y}
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) : Convex ℝ (pairs S L p q) := by
  rintro u ⟨hu,hu',hl⟩ v ⟨hv,hv',hr⟩ a b ha hb hab
  refine ⟨hc.convex hu hv ha hb hab,hc.convex hu' hv' ha hb hab,fun w hw => ?_⟩
  have h₁ := (convex_risk hc hp).2 hu hv ha hb hab
  have h₂ := (convex_risk hc hq).2 hu' hv' ha hb hab
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  have he := congrArg (· * (risk L p w + risk L q w)) hab
  rcases ha.eq_or_lt with he'|hl'
  · subst a; simp only [zero_add] at hab; subst b; simpa using hr w hw
  linarith [mul_lt_mul_of_pos_left (hl w hw) hl',mul_le_mul_of_nonneg_left (hr w hw).le hb]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Pointwise floors permit perturbing a law even when support changes. -/
theorem compare {q p g : Vector Y} {a : ℝ} (hg : ∀ y, ∀ u ∈ S, g y ≤ L y u)
    (hq : ∀ y, a*p y ≤ q y) {w : E} (hw : w ∈ S) :
    a*(risk L p w - ∑ y, p y * g y) + (∑ y, q y * g y) ≤ risk L q w := by
  rw [← le_sub_iff_add_le]
  simp only [risk,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => by
    rw [← mul_sub,← mul_sub,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hq y) (sub_nonneg.mpr (hg y w hw))

variable [TopologicalSpace X] {p q : X → Vector Y}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- No continuity of the Bayes-optimal report map is needed. -/
theorem local_pair (hp : Continuous p) (hq : Continuous q) (hn : ∀ x y, 0 ≤ (p x + q x) y)
    {g : Vector Y} (hg : ∀ y, ∀ u ∈ S, g y ≤ L y u) (x : X)
    (hs : Split (Domain.within S L) (p x) (q x)) :
    ∃ z, ∀ᶠ y in 𝓝 x, z ∈ pairs S L (p y) (q y) := by
  obtain ⟨u,v,ε,hε,hu⟩ := hs
  let r := p + q
  let f (y) := risk L (p y) u.val + risk L (q y) v.val
  let c (y) := ∑ i, r y i * g i
  have hr : Continuous r := hp.add hq
  have hf : Continuous f := by unfold f risk; fun_prop
  have hc : Continuous c := by unfold c; fun_prop
  have ht : ∀ᶠ a in 𝓝 (1:ℝ), f x < a * (f x+ε-c x) + c x :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp; linarith)
  have hh : ∀ᶠ a in 𝓝[<] (1:ℝ), a < 1 := self_mem_nhdsWithin
  obtain ⟨a,ha,ha',hb⟩ := (hh.and (((eventually_gt_nhds zero_lt_one).and ht).filter_mono
    nhdsWithin_le_nhds)).exists
  have he : ∀ᶠ y in 𝓝 x, f y < a * (f x+ε-c x) + c y :=
    (isOpen_lt hf (continuous_const.add hc)).mem_nhds hb
  have hdom : ∀ᶠ y in 𝓝 x, ∀ i, a*r x i ≤ r y i := by
    apply eventually_all.mpr
    intro i
    rcases (hn x i).eq_or_lt with hz|hpos
    · exact Eventually.of_forall fun y => by
        change a * (p x+q x) i ≤ _; rw [← hz,mul_zero]; exact hn y i
    have hlt : ∀ᶠ y in 𝓝 x, a*r x i < r y i :=
      (isOpen_lt continuous_const ((continuous_apply i).comp hr)).mem_nhds
        (mul_lt_of_lt_one_left hpos ha)
    exact hlt.mono (fun _ h => h.le)
  refine ⟨(u.val,v.val),?_⟩
  filter_upwards [he,hdom] with y hy hq'
  refine ⟨u.property,v.property,fun w hw => ?_⟩
  have hh' : f x+ε ≤ risk L (r x) w := by rw [show r x = p x + q x from rfl,risk_add]; exact hu ⟨w,hw⟩
  have hd := compare hg hq' hw
  change f y < risk L (p y) w + risk L (q y) w
  rw [← risk_add]
  exact hy.trans_le ((add_le_add_left (mul_le_mul_of_nonneg_left
    (sub_le_sub hh' (le_refl (c x))) ha'.le) _).trans hd)

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]

abbrev Shell (V : Type*) [NormedAddCommGroup V] := Metric.sphere (0 : V) 1

/-- The difference of any pair of locally selected reports separates
antipodes. No differentiability or optimizer selection hypothesis. -/
theorem obstruction (hL : Domain.Sections S L) (P : Shell V → Vector Y)
    (hn : ∀ x y, 0 ≤ P x y)
    (hs : ∀ x, ∃ z, ∀ᶠ y in 𝓝 x, z ∈ pairs S L (P y) (P (-y))) :
    finrank ℝ V ≤ finrank ℝ E := by
  obtain ⟨f,hf⟩ := exists_continuous_forall_mem_convex_of_local_const
    (fun x => pairs_convex hL (hn x) (hn (-x))) hs
  by_contra! hlt
  obtain ⟨x,hx⟩ := TauCeti.borsuk_ulam (fun _ => hlt) zero_le_one
    (f.continuous.fst.sub f.continuous.snd)
  let u := f x
  let v := f (-x)
  have he : u.1 + v.2 = v.1 + u.2 := (sub_eq_sub_iff_add_eq_add.mp hx).symm
  have h₁ : u ∈ pairs S L (P x) (P (-x)) := hf x
  have h₂ : v ∈ pairs S L (P (-x)) (P x) := by simpa only [neg_neg] using hf (-x)
  have hhalf : (0:ℝ) ≤ 1/2 := by norm_num
  have hadd : (1:ℝ)/2+1/2 = 1 := by norm_num
  let w := (1/2:ℝ) • (u.1+v.2)
  have hw : w ∈ S := by
    unfold w; rw [smul_add]; exact hL.convex h₁.1 h₂.2.1 hhalf hhalf hadd
  have hp' : risk L (P x) w ≤ (1/2)*risk L (P x) u.1 + (1/2)*risk L (P x) v.2 := by
    unfold w; rw [smul_add]
    exact (convex_risk hL (hn _)).2 h₁.1 h₂.2.1 hhalf hhalf hadd
  have hq' : risk L (P (-x)) w ≤ (1/2)*risk L (P (-x)) v.1 + (1/2)*risk L (P (-x)) u.2 := by
    unfold w; rw [he,smul_add]
    exact (convex_risk hL (hn _)).2 h₂.1 h₁.2.1 hhalf hhalf hadd
  linarith [h₁.2.2 w hw,h₂.2.2 w hw]

/-- Curved model version. We use a single common midpoint
for every pair, including when the two risks have changing supports. -/
theorem fixed_center (f : Shell V → I) (hf : Continuous (P ∘ f))
    (hn : ∀ x y, 0 ≤ P (f x) y) (k : I)
    (hm : ∀ x, P k = (1/2:ℝ) • (P (f x) + P (f (-x))))
    (hd : ∀ x, Disjoint (Γ (f x)) (Γ (f (-x)))) (h : Via P Γ E) :
    finrank ℝ V ≤ finrank ℝ E := by
  obtain ⟨S,L,ψ,hL,he⟩ := h
  refine obstruction hL (P ∘ f) hn (fun x => ?_)
  obtain ⟨u,v,ε,hε,hu⟩ := split he _ _ k (hm x) (hd x)
  let t (y) := risk L (P (f y)) u.val + risk L (P (f (-y))) v.val
  have ht : Continuous t := by
    have hc (w : E) : Continuous (fun p => risk L p w) := by unfold risk; fun_prop
    exact ((hc _).comp hf).add ((hc _).comp (hf.comp continuous_neg))
  refine ⟨(u.val,v.val),?_⟩
  have hnear : ∀ᶠ y in 𝓝 x, t y < t x + ε :=
    (isOpen_lt ht continuous_const).mem_nhds (lt_add_of_pos_right _ hε)
  filter_upwards [hnear] with y hy
  refine ⟨u.property,v.property,fun w hw => ?_⟩
  have ht' : P (f x) + P (f (-x)) = P (f y) + P (f (-y)) :=
    smul_right_injective _ (by norm_num : (1/2:ℝ) ≠ 0) ((hm x).symm.trans (hm y))
  change t y < risk L (P (f y)) w + risk L (P (f (-y))) w
  rw [← risk_add,← ht',risk_add]
  exact hy.trans_le (hu ⟨w,hw⟩)

/-- Full simplex version with moving support. -/
theorem simplex (f : Shell V → Law Y) (hf : Continuous (obs ∘ f))
    {G : Law Y → Set A} (hd : ∀ x, Disjoint (G (f x)) (G (f (-x))))
    (h : Via obs G E) : finrank ℝ V ≤ finrank ℝ E := by
  obtain ⟨S,L,ψ,hL,he⟩ := h
  have hb (y : Y) : ∃ b : ℝ, ∀ u ∈ S, b ≤ L y u := by
    let i : Law Y := ⟨Pi.single y 1,fun j => by simp only [Pi.single_apply]; split <;> norm_num,
      by simp⟩
    have hr : FiniteRisk (Domain.within S L) i.val := he.elim
      (fun hh => (hh i).1.choose_spec.finiteRisk) (fun hh => (hh i).1)
    obtain ⟨b,hb⟩ := hr
    refine ⟨b,fun u hu => ?_⟩
    simpa [i,risk,Pi.single_apply,Domain.within] using hb (mem_range_self (⟨u,hu⟩ : S))
  choose g hg using hb
  refine obstruction hL (obs ∘ f) (fun x => (f x).property.1) (fun x => ?_)
  apply local_pair hf (hf.comp continuous_neg) (fun y j =>
    add_nonneg ((f y).property.1 j) ((f (-y)).property.1 j)) hg x
  let a := f x
  let b := f (-x)
  let k : Law Y := ⟨(1/2:ℝ) • (a.val+b.val),fun j => mul_nonneg (by norm_num)
    (add_nonneg (a.property.1 j) (b.property.1 j)),by
      simp [Finset.sum_add_distrib,← Finset.mul_sum,a.property.2,b.property.2]; norm_num⟩
  exact split he a b k rfl (hd x)

end ConvexReports.Targets.Sphere
