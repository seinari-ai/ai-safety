import Universal.Counter
import Mathlib.Analysis.Real.Cardinality

/-! # Transfer to probability laws
An eight-dimensional affine retract transports the obstruction. In particular,
every family containing the mixtures of nine disjoint component laws inherits it.
This includes the entire closed simplex of nine outcomes.
-/
noncomputable section
open Set MeasureTheory Elicitation Cardinal
open scoped ENNReal Classical Cardinal
namespace Universal.Nine

variable {Y : Type*} [MeasurableSpace Y] {P : Set (ProbabilityMeasure Y)}

/-- Any two distinct occupied cells have a weakly truthful loss strict in both
directions at the two prescribed laws. -/
def TwoSided {R : Type*} (Γ : P → R) : Prop :=
  ∀ p q : P, Γ p ≠ Γ q → ∃ g : R → Tests P,
    (∀ a b : P, expect a (g (Γ a)) ≤ expect a (g (Γ b))) ∧
    expect p (g (Γ p)) < expect p (g (Γ q)) ∧
    expect q (g (Γ q)) < expect q (g (Γ p))

/-- A geometric criterion with no uniform margin or regularity on prices. -/
def Failure (Γ : P → Label) : Prop :=
  Irreversible (weakDrift Γ) ∧ AllCountable Γ ∧ ¬ Elicitable Γ

/-- An affine slice of the law space with a positive normal coordinate. -/
structure Slice (P : Set (ProbabilityMeasure Y)) where
  x : P → Space
  into : ∀ p, x p ∈ Domain
  realize : ∀ a : Row Space, ∃ g : Tests P, ∀ p, expect p g = a (x p)
  law : box → P
  section_eq : ∀ z, x (law z) = z.val
  read : ∀ g : Tests P, ∃ a : Row Space, ∀ z, a z.val = expect (law z) g

theorem Slice.two_sided (s : Slice P) : TwoSided (label ∘ s.x) := by
  intro p q ne
  obtain ⟨f,hf,hp,hq⟩ := menus.separate (s.into p) (s.into q) ne
  choose g hg using fun r => s.realize (-f r)
  refine ⟨g,fun a b => ?_,?_,?_⟩
  · rw [hg,hg]
    exact neg_le_neg (hf _ (s.into a) _)
  · rw [hg,hg]
    exact neg_lt_neg hp
  · rw [hg,hg]
    exact neg_lt_neg hq

theorem Slice.failure (s : Slice P) : Failure (label ∘ s.x) := by
  let Γ := label ∘ s.x
  have ir : Irreversible (weakDrift Γ) := (no_reverse_iff Γ).mpr fun p q ne => by
    obtain ⟨g,hg,hp,_⟩ := s.two_sided p q ne
    exact ⟨g,hg,hp⟩
  refine ⟨ir,allCountable_of_irreversible ir,?_⟩
  rintro ⟨L,hL⟩
  let g (r : Label) : Tests P := ⟨L r,hL.1 r⟩
  choose f hf using fun r => s.read (g r)
  apply fails_on_box (fun z : box => z.val) (fun z hz => ⟨⟨z,hz⟩,rfl⟩)
  refine ⟨fun r => -f r,fun p q ne => ?_⟩
  have he (z : box) : Γ (s.law z) = label z.val := congrArg label (s.section_eq z)
  apply neg_lt_neg
  change f (label p.val) p.val < f (label q.val) p.val
  rw [hf,hf,← he,← he]
  have hne : Γ (s.law p) ≠ Γ (s.law q) := by rw [he,he]; exact ne
  exact (elicits_iff_transfers Γ g).mp hL ⟨_,_,_,rfl,hne⟩

def weights (z : Space) : Fin 9 → ℝ :=
  Fin.cons (α := fun _ => ℝ) (1 - (∑ i, z i) / 64) (fun i => z i / 64)

theorem weights_sum (z : Space) : ∑ i, weights z i = 1 := by
  rw [Fin.sum_univ_succ]
  simp [weights,← Finset.sum_div]

theorem weights_nonneg {z : Space} (hz : z ∈ box) (i : Fin 9) : 0 ≤ weights z i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have le : ∑ j, z j ≤ 64 := by
      have h := Finset.sum_le_card_nsmul Finset.univ z 8 (fun j _ => (hz j).2)
      norm_num at h
      exact h
    change 0 ≤ 1 - (∑ j, z j) / 64
    linarith
  · exact div_nonneg (hz j).1 (by norm_num)

private theorem affine_read (v : Fin 9 → ℝ) :
    ∃ a : Row Space, ∀ z, a z = ∑ i, weights z i * v i := by
  let w (i : Fin 8) := (v i.succ - v 0) / 64
  let L : Space →ₗ[ℝ] ℝ := ∑ i, w i • LinearMap.proj i
  refine ⟨L.toAffineMap + AffineMap.const ℝ Space (v 0),fun z => ?_⟩
  change L z + v 0 = _
  rw [Fin.sum_univ_succ]
  simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,
    weights,Fin.cons_zero,Fin.cons_succ]
  rw [Finset.sum_div,sub_mul,Finset.sum_mul]
  have he : ∑ i, w i * z i = (∑ i, z i / 64 * v i.succ) - (∑ i, z i / 64 * v 0) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold w; ring
  rw [he]
  ring

/-- Component laws and a decoding statistic. The statistic is required on the entire
family; arbitrary prices need an affine reading just on the displayed mixtures. -/
structure Components (P : Set (ProbabilityMeasure Y)) where
  p : Fin 9 → P
  h : Fin 8 → Tests P
  normal : ∀ q, 0 ≤ expect q (h 7)
  at_p : ∀ j i, expect (p j) (h i) = if j = i.succ then 64 else 0
  mixes : ∀ z : box, ∃ q : P, q.val.toMeasure = ∑ i, ENNReal.ofReal (weights z.val i) • (p i).val.toMeasure

namespace Components
variable (c : Components P)

def mix (z : box) := (c.mixes z).choose

theorem mix_expect (z : box) (g : Tests P) :
    expect (c.mix z) g = ∑ i, weights z.val i * expect (c.p i) g := by
  change (∫ y, g.val y ∂(c.mix z).val.toMeasure) = _
  rw [show (c.mix z).val.toMeasure = _ from (c.mixes z).choose_spec,
    integral_finsetSum_measure (fun i _ => (g.property.2 (c.p i)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (weights_nonneg z.property i)]
  rfl

def slice : Slice P where
  x := fun q i => expect q (c.h i)
  into := c.normal
  realize := realize_moments c.h
  law := c.mix
  section_eq := by
    intro z
    funext i
    rw [c.mix_expect]
    simp only [c.at_p,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp [weights]
  read := by
    intro g
    obtain ⟨a,ha⟩ := affine_read (fun i => expect (c.p i) g)
    exact ⟨a,fun z => (ha z.val).trans (c.mix_expect z g).symm⟩

theorem two_sided : TwoSided (label ∘ c.slice.x) := c.slice.two_sided

theorem failure : Failure (label ∘ c.slice.x) := c.slice.failure
end Components

/-- Mix probability laws with the prescribed vector of nonnegative weights. -/
def mixLaw (p : Fin 9 → ProbabilityMeasure Y) (z : box) : ProbabilityMeasure Y :=
  ⟨∑ i, ENNReal.ofReal (weights z.val i) • (p i).toMeasure, by
    constructor
    simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => weights_nonneg z.property i),weights_sum,
      ENNReal.ofReal_one]⟩

/-- Disjoint measurable blocks suffice; there is no topology or discreteness assumption. -/
def blocks (p : Fin 9 → P) (E : Fin 8 → Set Y) (meas : ∀ i, MeasurableSet (E i))
    (h : ∀ j i, (p j).val.toMeasure (E i) = if j = i.succ then 1 else 0)
    (closed : ∀ z, mixLaw (fun j => (p j).val) z ∈ P) : Components P where
  p := p
  h := fun i => ⟨(E i).indicator (fun _ => 64),measurable_const.indicator (meas i),
    fun _ => (integrable_const _).indicator (meas i)⟩
  normal := by
    intro q
    change 0 ≤ ∫ y, (E 7).indicator (fun _ => (64:ℝ)) y ∂q.val.toMeasure
    apply integral_nonneg
    intro y
    simp only [Set.indicator,Pi.zero_apply]
    split <;> norm_num
  at_p := by
    intro j i
    change (∫ y, (E i).indicator (fun _ => (64:ℝ)) y ∂(p j).val.toMeasure) = _
    rw [integral_indicator_const _ (meas i),measureReal_def,h]
    split <;> simp
  mixes := fun z => ⟨⟨_,closed z⟩,rfl⟩

/-- Any measurable space with nine distinct measurable singleton events carries the
counterexample on its full family of probability measures. -/
def atoms (j : Fin 9 ↪ Y) (meas : ∀ i : Fin 9, MeasurableSet {j i}) :
    Components (univ : Set (ProbabilityMeasure Y)) :=
  blocks (fun i => ⟨⟨Measure.dirac (j i),inferInstance⟩,mem_univ _⟩)
    (fun i => {j i.succ}) (fun i => meas i.succ) (by
      intro a i
      change Measure.dirac (j a) {j i.succ} = _
      rw [Measure.dirac_apply' _ (meas i.succ)]
      simp [Set.indicator,j.injective.eq_iff]) (fun _ => mem_univ _)

/-- The entire nine-outcome closed simplex. -/
abbrev Full := (univ : Set (ProbabilityMeasure (Fin 9)))

private def simplex : Components Full :=
  atoms (Function.Embedding.refl (Fin 9)) (fun _ => measurableSet_singleton _)

def property : Full → Label := label ∘ simplex.slice.x

/-- Every two distinct occupied cells on the nine-outcome closed simplex have a
weakly truthful loss strict in both directions at the two prescribed laws. -/
theorem two_sided : TwoSided property := simplex.two_sided

/-- **Counterexample to closed-simplex cancellation and countable determination.** -/
theorem closed_simplex : Irreversible (weakDrift property) ∧ AllCountable property ∧
    ¬ Elicitable property := simplex.failure

theorem full_family (j : Fin 9 ↪ Y) (meas : ∀ i : Fin 9, MeasurableSet {j i}) :
    ∃ Γ : ↥(univ : Set (ProbabilityMeasure Y)) → Label,
      TwoSided Γ ∧ Irreversible (weakDrift Γ) ∧ AllCountable Γ ∧ ¬ Elicitable Γ :=
  ⟨_,(atoms j meas).two_sided,(atoms j meas).failure⟩

private theorem label_card_le : #Label ≤ 𝔠 := by
  have hcube : #Sites.Cube ≤ 𝔠 := by
    calc #Sites.Cube ≤ #Sites.Reply := mk_subtype_le _
      _ = 𝔠 * (𝔠 * 𝔠) := by simp [Sites.Reply,mk_real]
      _ = 𝔠 := by simp [continuum_mul_self]
  have hseq : #(ℕ → Sites.Cube) ≤ 𝔠 := by
    calc #(ℕ → Sites.Cube) = #Sites.Cube ^ ℵ₀ := by rw [← power_def,mk_nat]
      _ ≤ 𝔠 ^ ℵ₀ := power_le_power_right hcube
      _ = 𝔠 := continuum_power_aleph0
  have hsp : #Space ≤ 𝔠 := by
    calc #Space = 𝔠 ^ (8 : Cardinal) := by rw [← power_def,mk_real,mk_fintype]; simp
      _ ≤ 𝔠 ^ ℵ₀ := power_le_power_left continuum_ne_zero (natCast_lt_aleph0 (n := 8)).le
      _ = 𝔠 := continuum_power_aleph0
  calc #Label = #(ℕ → Sites.Cube) + #Space := by simp [Label]
    _ ≤ 𝔠 + 𝔠 := add_le_add hseq hsp
    _ = 𝔠 := add_eq_self aleph0_le_continuum

theorem TwoSided.comp_emb {R R' : Type*} {Γ : P → R} (h : TwoSided Γ) (e : R ↪ R') :
    TwoSided (e ∘ Γ) := by
  intro p q ne
  obtain ⟨g,hw,hp,hq⟩ := h p q fun he => ne (congrArg e he)
  let g' : R' → Tests P := fun r' => if h : ∃ r, e r = r' then g h.choose else 0
  have hg (r : R) : g' (e r) = g r := by
    have ex : ∃ s, e s = e r := ⟨r,rfl⟩
    simp only [g',dif_pos ex]
    exact congrArg g (e.injective ex.choose_spec)
  refine ⟨g',fun a b => ?_,?_,?_⟩
  · simpa only [Function.comp_apply,hg] using hw a b
  · simpa only [Function.comp_apply,hg] using hp
  · simpa only [Function.comp_apply,hg] using hq

theorem not_elicitable_comp_emb {R R' : Type*} {Γ : P → R} (h : ¬ Elicitable Γ) (e : R ↪ R') :
    ¬ Elicitable (e ∘ Γ) := by
  rintro ⟨L,hL⟩
  refine h ⟨fun r => L (e r),fun r => hL.1 (e r),fun p => ?_⟩
  exact (singleton_min_iff (fun r => ∫ y, L (e r) y ∂p.val.toMeasure) (Γ p)).mpr fun s hs =>
    (singleton_min_iff (fun r' => ∫ y, L r' y ∂p.val.toMeasure) (e (Γ p))).mp (hL.2 p)
      (e s) (e.injective.ne hs)

/-- Scalar real-valued version on the nine-outcome closed simplex (`R = ℝ`). -/
theorem closed_simplex_real : ∃ Γ : Full → ℝ,
    TwoSided Γ ∧ Irreversible (weakDrift Γ) ∧ AllCountable Γ ∧ ¬ Elicitable Γ := by
  obtain ⟨e⟩ : Nonempty (Label ↪ ℝ) := by
    rw [← Cardinal.le_def,mk_real]
    exact label_card_le
  have ts : TwoSided (e ∘ property) := two_sided.comp_emb e
  have ir : Irreversible (weakDrift (e ∘ property)) := (no_reverse_iff _).mpr fun p q ne => by
    obtain ⟨g,hw,hp,_⟩ := ts p q ne
    exact ⟨g,hw,hp⟩
  exact ⟨e ∘ property,ts,ir,allCountable_of_irreversible ir,
    not_elicitable_comp_emb closed_simplex.2.2 e⟩

end Universal.Nine
