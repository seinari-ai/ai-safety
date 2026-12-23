import ConvexReports.Panel
import Mathlib.Analysis.Convex.Intrinsic

/-!
# Exact duality on arbitrary convex report domains

Avoid regularity assumptions at the boundary. In the space of disagreements
among independent reports, the vertical axis comes arbitrarily close to the
origin. Work in the span of the translated epigraph for a proper separator.
A horizontal separator would have to vanish on every single-coordinate
change of one feasible report to another, contradicting properness.
-/

noncomputable section
open Set Module
open scoped Classical
namespace ConvexReports.Domain

variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y]

/-- The presence of both v and 2v ensures that the affine hull is a subspace. -/
theorem separate {S : Set X} (hc : Convex ℝ S) (hn : (0 : X) ∉ S)
    {v : X} (h₁ : v ∈ S) (h₂ : v + v ∈ S) :
    ∃ f : Dual ℝ X, (∀ x ∈ S, 0 ≤ f x) ∧ ∃ x ∈ S, 0 < f x := by
  let W := Submodule.span ℝ S
  let A := W.subtype ⁻¹' S
  let w : W := ⟨v,Submodule.subset_span h₁⟩
  have hw : w ∈ A := h₁
  have hw' : w + w ∈ A := h₂
  have hA : Convex ℝ A := hc.linear_preimage W.subtype
  have hspan : Submodule.span ℝ A = ⊤ := by
    apply Submodule.map_injective_of_injective W.subtype_injective
    rw [Submodule.map_span,Submodule.map_subtype_top]
    have he : W.subtype '' A = S := image_preimage_eq_of_subset (fun x hx =>
      ⟨⟨x,Submodule.subset_span hx⟩,rfl⟩)
    rw [he]
  have hs : (interior A).Nonempty := by
    rw [hA.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ W W ⟨w,hw⟩]
    apply top_unique
    rw [← hspan,Submodule.span_le]
    have hmem : w ∈ vectorSpan ℝ A := by
      simpa only [vsub_eq_sub,add_sub_cancel_right] using vsub_mem_vectorSpan ℝ hw' hw
    intro x hx
    have hx' : x - w ∈ vectorSpan ℝ A := vsub_mem_vectorSpan ℝ hx hw
    exact (sub_add_cancel x w) ▸ (vectorSpan ℝ A).add_mem hx' hmem
  have hn' : (0 : W) ∉ interior A := fun e => hn (interior_subset e : (0 : W) ∈ A)
  obtain ⟨g,hg,hle⟩ := geometric_hahn_banach_of_nonempty_interior_point hA hn' hs
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (-g.toLinearMap)
  have he (x : W) : f x = -g x := LinearMap.congr_fun hf x
  have hp (x : X) (hx : x ∈ S) : 0 ≤ f x := by
    let y : W := ⟨x,Submodule.subset_span hx⟩
    change 0 ≤ f y
    rw [he]
    simpa using hle y hx
  refine ⟨f,hp,?_⟩
  by_contra! h
  have hker : Submodule.span ℝ A ≤ LinearMap.ker g.toLinearMap := by
    rw [Submodule.span_le]
    intro x hx
    have hz := le_antisymm (h x hx) (hp x hx)
    rw [he] at hz
    exact neg_eq_zero.mp hz
  rw [hspan,top_le_iff,LinearMap.ker_eq_top] at hker
  exact hg (ContinuousLinearMap.ext fun x => LinearMap.congr_fun hker x)

variable {S : Set E} {L : Loss Y E} {p : Vector Y} {b : ℝ}

/-- Reports and losses on a possibly lower-dimensional, nonclosed domain.
The values of L outside S never enter any condition. -/
structure Sections (S : Set E) (L : Loss Y E) : Prop where
  inhabited : S.Nonempty
  convex : Convex ℝ S
  section_convex : ∀ y, ConvexOn ℝ S (L y)

variable (S L p b) in
def image : Set ((Y → E) × ℝ) := {z | ∃ u, (∀ y, z.1 y + u ∈ S) ∧
  splitRisk L p (fun y => z.1 y + u) < b + z.2}

theorem image_convex (h : Sections S L) (hp : ∀ y, 0 ≤ p y) :
    Convex ℝ (image S L p b) := by
  rintro ⟨x,r⟩ ⟨u,hu,hx⟩ ⟨z,t⟩ ⟨v,hv,hz⟩ a c ha hc hac
  refine ⟨a • u + c • v,fun y => ?_,?_⟩
  · change a • x y + c • z y + (a • u + c • v) ∈ S
    rw [add_add_add_comm,← smul_add,← smul_add]
    exact h.convex (hu y) (hv y) ha hc hac
  · refine lt_of_le_of_lt (b := a * splitRisk L p (fun y => x y + u) +
        c * splitRisk L p (fun y => z y + v)) ?_ ?_
    · simp only [splitRisk,Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,
        Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [add_add_add_comm,← smul_add,← smul_add]
      exact (mul_le_mul_of_nonneg_left ((h.section_convex y).2 (hu y) (hv y) ha hc hac)
        (hp y)).trans_eq (by simp only [smul_eq_mul]; ring)
    · change splitRisk L p (fun y => x y + u) < b + r at hx
      change splitRisk L p (fun y => z y + v) < b + t at hz
      change _ < b + (a*r + c*t)
      rcases ha.eq_or_lt with he|he
      · have hc' : c = 1 := by linarith
        simpa [← he,hc'] using hz
      linarith [mul_lt_mul_of_pos_left hx he,mul_le_mul_of_nonneg_left hz.le hc,
        congrArg (fun q => q*b) hac]

/-- If the vertical price is zero, the price cannot distinguish any two
feasible reports in any coordinate. -/
theorem vertical {f : Dual ℝ ((Y → E) × ℝ)}
    (hn : ∀ z ∈ image S L p b, 0 ≤ f z) (hs : ∃ z ∈ image S L p b, 0 < f z)
    (h₁ : ((0,1) : (Y → E) × ℝ) ∈ image S L p b) : 0 < f (0,1) := by
  refine (hn _ h₁).lt_of_ne fun he => ?_
  have eval (x : Y → E) (r : ℝ) : f (x,r) = f (x,0) := by
    rw [show (x,r) = ((x,0) : (Y → E) × ℝ) + r • (0,1) by simp,map_add,map_smul,← he]
    simp
  have hp (x : Y → E) (u : E) (hu : ∀ y, x y + u ∈ S) : 0 ≤ f (x,0) := by
    rw [← eval x (splitRisk L p (fun y => x y + u) - b + 1)]
    exact hn _ ⟨u,hu,by dsimp; linarith⟩
  obtain ⟨⟨x,r⟩,⟨u,hu,_⟩,hx⟩ := hs
  rw [eval] at hx
  obtain ⟨z,hz,_⟩ := h₁
  have hz' (i : Y) : z ∈ S := by simpa using hz i
  let g := f.comp (LinearMap.inl ℝ (Y → E) ℝ)
  let d (i : Y) := z - (x i + u)
  have hle (i : Y) : 0 ≤ g (Pi.single i (d i)) := by
    apply hp _ (x i + u)
    intro y
    rw [LinearMap.id_apply]
    by_cases e : y = i
    · subst y
      simp only [Pi.single_eq_same,d,sub_add_cancel]
      exact hz' i
    rw [Pi.single_eq_of_ne e,zero_add]; exact hu i
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hle i)
  rw [← map_sum,Finset.univ_sum_single] at hsum
  have hc : 0 ≤ g (fun _ => u-z) := hp _ (z-(u-z)) (fun i => by simpa using hz' i)
  have hn' : d + (fun _ => u-z) = -x := by ext; simp [d]
  have hh := add_nonneg hsum hc
  rw [← map_add,hn',map_neg] at hh
  exact hx.not_ge (neg_nonneg.mp hh)

variable [FiniteDimensional ℝ E]

/-- Split the exact scalar bound into independent prices for the report
copies. Their sum vanishes in the ambient space, not just on feasible points. -/
theorem balance (h : Sections S L) (hp : ∀ y, 0 ≤ p y)
    (hl : ∀ x ∈ S, b ≤ risk L p x) (hu : ∀ ε : ℝ, 0 < ε → ∃ u ∈ S, risk L p u < b + ε) :
    ∃ g : Y → Dual ℝ E, (∑ i, g i) = 0 ∧
      ∀ x : Y → E, (∀ i, x i ∈ S) → b ≤ ∑ i, (p i * L i (x i) - g i (x i)) := by
  have h₀ : (0 : (Y → E) × ℝ) ∉ image S L p b := by
    rintro ⟨u,hs,he⟩
    simp only [Prod.fst_zero,Pi.zero_apply,zero_add,Prod.snd_zero,add_zero] at he hs
    by_cases hy : Nonempty Y
    · exact he.not_ge (hl u (hs (Classical.arbitrary Y)))
    obtain ⟨v,hv⟩ := h.inhabited
    have hh := hl v hv
    have : IsEmpty Y := not_nonempty_iff.mp hy
    simp [risk,splitRisk] at he hh
    linarith
  have h₁ (t : ℝ) (ht : 0 < t) : ((0,t) : (Y → E) × ℝ) ∈ image S L p b := by
    obtain ⟨u,hu',he⟩ := hu t ht
    exact ⟨u,by simp [hu'],by simpa [splitRisk,risk] using he⟩
  obtain ⟨f,hf,hf'⟩ := separate (image_convex h hp) h₀ (h₁ 1 one_pos)
    (by simpa using h₁ (1+1) (by norm_num))
  have hr := vertical hf hf' (h₁ 1 one_pos)
  let r := f (0,1)
  let F := f.comp (LinearMap.inl ℝ (Y → E) ℝ)
  have eval (x : Y → E) (t : ℝ) : f (x,t) = F x + t*r := by
    rw [show (x,t) = ((x,0) : (Y → E) × ℝ) + t • (0,1) by simp,map_add,map_smul]; rfl
  let φ := -(r⁻¹ • F)
  let g (y : Y) : Dual ℝ E := φ.comp (LinearMap.single ℝ (fun _ : Y => E) y)
  have agree (x : Y → E) : (∑ i, g i (x i)) = φ x := by
    change (∑ i, φ (Pi.single i (x i))) = φ x
    rw [← map_sum,Finset.univ_sum_single]
  have bound (x : Y → E) (u : E) (hs : ∀ y, x y + u ∈ S) :
      b + φ x ≤ splitRisk L p (fun y => x y + u) := by
    by_contra! hn
    -- Lower the height while preserving strict feasibility.
    obtain ⟨t,ht,ht'⟩ := exists_between hn
    have ht'' := hf (x,t-b) ⟨u,hs,by dsimp; linarith⟩
    rw [eval] at ht''
    have hr' : 0 < r := hr
    have hp' : φ x * r = -F x := by
      simp only [φ,LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul,← div_eq_inv_mul,
        neg_mul,div_mul_cancel₀ _ hr'.ne']
    linarith [mul_lt_mul_of_pos_right ht' hr']
  have hz (v : E) : φ (fun _ => v) = 0 := by
    obtain ⟨z,hz⟩ := h.inhabited
    by_contra hn
    let t := (risk L p z - b + 1) / φ (fun _ => v)
    have hh := bound (t • fun _ => v) (z - t • v) (by simp [hz])
    simp only [Pi.smul_apply,add_sub_cancel,map_smul,smul_eq_mul,t,div_mul_cancel₀ _ hn] at hh
    change b + (risk L p z - b + 1) ≤ risk L p z at hh
    linarith
  refine ⟨g,?_,fun x hx => ?_⟩
  · ext v
    rw [LinearMap.sum_apply]
    exact (agree (fun _ => v)).trans (hz v)
  rw [Finset.sum_sub_distrib,agree,le_sub_iff_add_le]
  simpa [splitRisk] using bound x 0 (by simpa using hx)

/-- The admissible reports, regarded as a type in their own right. -/
def within (S : Set E) (L : Loss Y E) : Loss Y S := fun y x => L y x.val

/-- Exact panel on an arbitrary feasible set, at every strictly positive law. -/
theorem support (h : Sections S L) (hp : ∀ y, 0 < p y) (hf : FiniteRisk (within S L) p) :
    ∃ D : Panel Y E, (∀ y, ∀ x : S, D.eval y x ≤ L y x) ∧ D.price p = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ u : S, risk (within S L) p u < D.value p + ε := by
  have hS := h.inhabited.to_subtype
  let b := sInf (range (risk (within S L) p))
  have hu (ε : ℝ) (hε : 0 < ε) : ∃ u ∈ S, risk L p u < b + ε := by
    obtain ⟨_,⟨u,rfl⟩,hu⟩ := exists_lt_of_csInf_lt (range_nonempty (risk (within S L) p))
      (show b < b + ε by linarith)
    exact ⟨u,u.property,hu⟩
  obtain ⟨g,hg,hg'⟩ := balance h (fun y => (hp y).le) (fun x hx =>
    csInf_le hf (mem_range_self (⟨x,hx⟩ : S))) hu
  obtain ⟨c,hc,he⟩ := split_floor (fun y (u : S) => p y * L y u - g y u) b (fun x =>
    hg' (fun y => x y) (fun y => (x y).property))
  let D : Panel Y E := ⟨fun y => (p y)⁻¹ • g y,fun y => c y / p y⟩
  refine ⟨D,fun y u => ?_,?_,fun ε hε => ?_⟩
  · simp only [D,Panel.eval,LinearMap.smul_apply,smul_eq_mul,← div_eq_inv_mul,← add_div]
    apply (div_le_iff₀ (hp y)).mpr
    linarith [he y u]
  · ext x
    simp only [Panel.price_eval,D,LinearMap.smul_apply,smul_eq_mul,
      mul_inv_cancel_left₀ (hp _).ne',← LinearMap.sum_apply,hg,LinearMap.zero_apply]
  · obtain ⟨u,hus,hu'⟩ := hu ε hε
    have hb : b ≤ D.value p := by
      simpa only [D,Panel.value,mul_div_cancel₀ _ (hp _).ne'] using hc
    exact ⟨⟨u,hus⟩,hu'.trans_le (by linarith)⟩

end ConvexReports.Domain
