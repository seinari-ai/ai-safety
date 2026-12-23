import TargetReports.Geometry

/-! # Combining compact, attained estimation tasks

The postprocessing may choose any maximum of a finite family of continuous
scores. Requiring every maximizing index to decode correctly at every
optimizer is sufficient here: coercivity excludes escaping reports. -/

noncomputable section
open Set Module
open scoped Classical
namespace ConvexReports.Targets

variable {Y I J A B E : Type*} [Fintype Y] [Fintype J] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : I → Vector Y} {Γ : I → Set A}

theorem compact_scores [Fintype B] [Nonempty B] {L : Loss Y E}
    (hc : ConvexLoss L)
    (hbound : ∀ i, ∃ r : ℝ, ∀ z, risk L (P i) z ≤ risk L (P i) 0 + 1 → ‖z‖ ≤ r)
    (z : E → B → ℝ) (hz : ∀ b, Continuous (fun u => z u b)) (a : B → A)
    (ha : ∀ i u, Best L (P i) u → ∀ b ∈ winners (z u), a b ∈ Γ i) : BothVia P Γ E := by
  choose ψ _ hψ using fun u => Finset.univ.exists_max_image (z u) Finset.univ_nonempty
  have hgap (i : I) : ∃ x, Best L (P i) x ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ u,
      risk L (P i) u - risk L (P i) x < ε → a (ψ u) ∈ Γ i := by
    let f := risk L (P i)
    let K := {u | f u ≤ f 0 + 1}
    have hf : Continuous f := continuous_finsetSum _ (fun y _ => continuous_const.mul
      (continuousOn_univ.mp ((hc y).continuousOn isOpen_univ)))
    obtain ⟨r,hr⟩ := hbound i
    have hk : IsCompact K := (isCompact_closedBall (0 : E) r).of_isClosed_subset
      (isClosed_le hf continuous_const) (fun u hu => by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact hr u hu)
    have h₀ : (0 : E) ∈ K := show f 0 ≤ f 0 + 1 by linarith
    obtain ⟨x,_,hx⟩ := hk.exists_isMinOn ⟨0,h₀⟩ hf.continuousOn
    have hm : Best L (P i) x := fun u => by
      rcases le_total (f u) (f 0 + 1) with hl|hl
      · exact hx hl
      exact (hx h₀).trans ((show f 0 ≤ f 0 + 1 by linarith).trans hl)
    let D := ⋃ b ∈ {b | a b ∉ Γ i}, ⋂ c, {u | z u c ≤ z u b}
    have hd : IsClosed D := (Set.toFinite _).isClosed_biUnion (fun b _ =>
      isClosed_iInter fun c => isClosed_le (hz c) (hz b))
    have hl (u) (hu : u ∈ K ∩ D) : f x < f u := by
      obtain ⟨b,hb,h⟩ := mem_iUnion₂.mp hu.2
      exact lt_of_not_ge fun he => hb (ha i u (fun v => he.trans (hm v)) b
        (fun c => mem_iInter.mp h c))
    obtain ⟨b,hb,hb'⟩ := (hk.inter_right hd).exists_forall_le' hf.continuousOn hl
    refine ⟨x,hm,min 1 (b-f x),lt_min one_pos (sub_pos.mpr hb),fun u hu => ?_⟩
    have hu' : f u - f x < min 1 (b-f x) := hu
    by_contra hn
    have hmem : u ∈ K := by
      change f u ≤ f 0 + 1
      linarith [(lt_min_iff.mp hu').1,show f x ≤ f 0 from hm _]
    have hw : u ∈ D := mem_iUnion₂.mpr ⟨ψ u,hn,mem_iInter.mpr (fun c => hψ u c (Finset.mem_univ c))⟩
    linarith [(lt_min_iff.mp hu').2,hb' u ⟨hmem,hw⟩]
  choose x hx hg using hgap
  exact both_of_excess (a ∘ ψ) x hc hx hg

variable {L : J → Loss Y E} {p : Vector Y}

def bundle (L : J → Loss Y E) : Loss Y (J → E) := fun y u => ∑ j, L j y (u j)

omit [Fintype Y] [FiniteDimensional ℝ E] in
theorem bundle_convex (hc : ∀ j, ConvexLoss (L j)) : ConvexLoss (bundle L) := by
  refine fun y => ⟨convex_univ,fun u _ v _ a b ha hb hab => ?_⟩
  simp only [bundle,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => (hc j y).2 (mem_univ _) (mem_univ _) ha hb hab

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem bundle_risk (L : J → Loss Y E) (p : Vector Y) (u : J → E) :
    risk (bundle L) p u = ∑ j, risk (L j) p (u j) := by
  simp only [risk,bundle,Finset.mul_sum]; exact Finset.sum_comm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem bundle_best {u : J → E} (h : Best (bundle L) p u) (j : J) : Best (L j) p (u j) := by
  intro v
  have ht := h (Function.update u j v)
  rw [bundle_risk,bundle_risk,← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add Finset.univ (fun i => risk (L i) p ((Function.update u j v) i))
      (Finset.mem_univ j),Function.update_self] at ht
  have he : (∑ i ∈ Finset.univ.erase j, risk (L i) p (Function.update u j v i)) =
      ∑ i ∈ Finset.univ.erase j, risk (L i) p (u i) := Finset.sum_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [he] at ht
  exact le_of_add_le_add_left ht

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem bundle_bound (h₀ : ∀ j x, 0 ≤ risk (L j) p x) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ j x, ‖x‖ ≤ risk (L j) p x + b) (u : J → E) : ‖u‖ ≤ risk (bundle L) p u + b := by
  rw [bundle_risk]
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => h₀ j _) hb)).mpr
    fun j => (h j _).trans ?_
  exact add_le_add_left (Finset.single_le_sum (f := fun i => risk (L i) p (u i))
    (fun i _ => h₀ i _) (Finset.mem_univ j)) _

end ConvexReports.Targets
