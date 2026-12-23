import Universal.Basics
import Mathlib.Order.CountableDenseLinearOrder

/-! # The sharp report-cardinality boundary on convex families
On every segment, countable tests force the report fibers to be closed intervals.
Distinct endpoint reports then give a copy of the continuum of distinct labels,
without a topology or even an order on the report type.
-/
noncomputable section
open Set MeasureTheory Elicitation Filter Topology
open scoped Classical ENNReal
namespace Universal

variable {Y R : Type*} [MeasurableSpace Y] {P : Set (ProbabilityMeasure Y)}

abbrev MixParam := Icc (0:ℝ) 1

def blend (p q : ProbabilityMeasure Y) (t : MixParam) : ProbabilityMeasure Y :=
  ⟨ENNReal.ofReal (1-t.val) • p.toMeasure + ENNReal.ofReal t.val • q.toMeasure, by
    constructor
    simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr t.property.2) t.property.1,sub_add_cancel,
      ENNReal.ofReal_one]⟩

@[simp] theorem blend_zero (p q : ProbabilityMeasure Y) : blend p q 0 = p := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [blend]

@[simp] theorem blend_one (p q : ProbabilityMeasure Y) : blend p q 1 = q := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [blend]

def ConvexFamily (P : Set (ProbabilityMeasure Y)) := ∀ p q : P, ∀ t : MixParam, blend p.val q.val t ∈ P

theorem integral_blend {p q : ProbabilityMeasure Y} {f : Y → ℝ}
    (hp : Integrable f p.toMeasure) (hq : Integrable f q.toMeasure) (t : MixParam) :
    (∫ y, f y ∂(blend p q t).toMeasure) = (1-t.val) * (∫ y, f y ∂p.toMeasure) +
      t.val * (∫ y, f y ∂q.toMeasure) := by
  change (∫ y, f y ∂(ENNReal.ofReal (1-t.val) • p.toMeasure + ENNReal.ofReal t.val • q.toMeasure)) = _
  rw [integral_add_measure (hp.smul_measure ENNReal.ofReal_ne_top) (hq.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal t.property.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.property.2),smul_eq_mul,smul_eq_mul]

namespace ConvexFamily
variable (c : ConvexFamily P) (p q : P) {Γ : P → R}

def path (t : MixParam) : P := ⟨_,c p q t⟩

@[simp] theorem path_zero : c.path p q 0 = p := Subtype.ext (blend_zero _ _)
@[simp] theorem path_one : c.path p q 1 = q := Subtype.ext (blend_one _ _)

theorem affine_tests (h : AllCountable Γ) (D : Set MixParam) (hd : D.Countable) :
    ∃ a b : R → ℝ, ∀ t ∈ D, ∀ r, Γ (c.path p q t) ≠ r →
      (a (Γ (c.path p q t)) + b (Γ (c.path p q t)) * t.val < a r + b r * t.val) := by
  let Q := blend p.val q.val '' insert 0 (insert 1 D)
  have sub : Q ⊆ P := by rintro _ ⟨t,_,rfl⟩; exact c _ _ t
  have hp : p.val ∈ Q := ⟨0,by simp,blend_zero _ _⟩
  have hq : q.val ∈ Q := ⟨1,by simp,blend_one _ _⟩
  obtain ⟨L,hL⟩ := h Q sub (((hd.insert 1).insert 0).image _)
  let a (r : R) := ∫ y, L r y ∂p.val.toMeasure
  let b (r : R) := (∫ y, L r y ∂q.val.toMeasure) - a r
  have eq (r : R) (t : MixParam) : (∫ y, L r y ∂(blend p.val q.val t).toMeasure) = a r + b r * t.val := by
    rw [integral_blend ((hL.1 r).2 ⟨_,hp⟩) ((hL.1 r).2 ⟨_,hq⟩)]
    unfold b a; ring
  refine ⟨a,b,fun t ht r ne => ?_⟩
  let u : Q := ⟨_,t,by simp [ht],rfl⟩
  rw [← eq,← eq]
  exact (singleton_min_iff _ _).mp (hL.2 u) r ne

/-- Closedness is a countable test even when the loss has no regularity in reports. -/
theorem closed (h : AllCountable Γ) (r : R) : IsClosed {t | Γ (c.path p q t) = r} := by
  apply IsSeqClosed.isClosed
  intro u t hu ht
  obtain ⟨a,b,hab⟩ := c.affine_tests p q h _ ((countable_range u).insert t)
  let v := Γ (c.path p q t)
  by_contra ne
  have hn : v ≠ r := ne
  have h₁ := hab t (mem_insert _ _) r hn
  have h₂ : ∀ n, a r + b r * (u n).val ≤ a v + b v * (u n).val := by
    intro n
    have eq : Γ (c.path p q (u n)) = r := hu n
    have hw := hab (u n) (mem_insert_of_mem _ (mem_range_self n)) v (by rw [eq]; exact hn.symm)
    rw [eq] at hw
    exact hw.le
  have ct (z : R) : Continuous (fun s : MixParam => a z + b z * s.val) := by fun_prop
  exact h₁.not_ge (le_of_tendsto_of_tendsto ((ct r).continuousAt.tendsto.comp ht)
    ((ct v).continuousAt.tendsto.comp ht) (Eventually.of_forall h₂))

theorem interval (h : AllCountable Γ) (r : R) : OrdConnected {t | Γ (c.path p q t) = r} := by
  rw [ordConnected_iff]
  intro x hx y hy _ t ht
  obtain ⟨a,b,hab⟩ := c.affine_tests p q h {x,y,t} (by simp)
  let v := Γ (c.path p q t)
  by_contra ne
  have hn : v ≠ r := ne
  have h₁ := hab t (by simp) r hn
  change a v + b v * t.val < _ at h₁
  change Γ _ = r at hx hy
  have h₂ := hab x (by simp) v (by rw [hx]; exact hn.symm)
  have h₃ := hab y (by simp) v (by rw [hy]; exact hn.symm)
  rw [hx] at h₂
  rw [hy] at h₃
  rcases le_total (b r) (b v) with he | he
  · linarith only [h₁,h₂,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (show x.val ≤ t.val from ht.1))]
  · linarith only [h₁,h₃,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (show t.val ≤ y.val from ht.2))]
end ConvexFamily

namespace Segments
variable (f : MixParam → R)

/-- Between any two points in different closed classes there is a third class. -/
private theorem between (hc : ∀ r, IsClosed {t | f t = r}) {x y} (h : x ≤ y) (hn : f x ≠ f y) :
    ∃ z ∈ Icc x y, f z ≠ f x ∧ f z ≠ f y := by
  by_contra! ha
  have cov : Icc x y ⊆ {t | f t = f x} ∪ {t | f t = f y} := by
    intro z hz
    exact or_iff_not_imp_left.mpr (ha z hz)
  obtain ⟨z,_,hx,hy⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _ (hc _) (hc _)
    cov ⟨x,left_mem_Icc.mpr h,rfl⟩ ⟨y,right_mem_Icc.mpr h,rfl⟩
  exact hn ((Eq.symm hx).trans hy)

/-- A representative of each closed interval can be ordered in the ambient line. -/
theorem continuum (hc : ∀ r, IsClosed {t | f t = r}) (hi : ∀ r, OrdConnected {t | f t = r})
    (ne : f 0 ≠ f 1) : Nonempty (ℝ ↪ range f) := by
  let A := range f
  let x (r : A) := r.property.choose
  have hx (r : A) : f (x r) = r.val := r.property.choose_spec
  let T := range x
  have inj : ∀ a b : T, f a.val = f b.val → a = b := by
    rintro ⟨_,r,rfl⟩ ⟨_,s,rfl⟩ h
    change f (x r) = f (x s) at h
    rw [hx,hx] at h
    exact Subtype.ext (congrArg x (Subtype.ext h))
  let : Nontrivial T := by
    let a : A := ⟨_,mem_range_self 0⟩
    let b : A := ⟨_,mem_range_self 1⟩
    refine ⟨⟨⟨_,mem_range_self a⟩,⟨_,mem_range_self b⟩,fun h => ne ?_⟩⟩
    exact (hx a).symm.trans ((congrArg f (congrArg Subtype.val h)).trans (hx b))
  let : DenselyOrdered T := by
    constructor
    intro a b hab
    obtain ⟨z,⟨ha,hb⟩,hne,hne'⟩ := between f hc hab.le (fun h => hab.ne (inj a b h))
    let r : A := ⟨_,mem_range_self z⟩
    let w : T := ⟨x r,mem_range_self r⟩
    have hw : f w.val = f z := hx r
    refine ⟨w,?_,?_⟩
    · by_contra! h
      exact hne (Eq.symm (show f a.val = f z from (hi _).out hw rfl ⟨h,ha⟩))
    · by_contra! h
      exact hne' (Eq.symm (show f b.val = f z from (hi _).out rfl hw ⟨hb,h⟩))
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense ℚ T
  let cut (u : ℝ) : MixParam := ⨆ r : ℚ, ⨆ (_ : (r:ℝ) < u), (e r).val
  have lt (u v : ℝ) (hu : u < v) : f (cut u) ≠ f (cut v) := by
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hu
    obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ha'
    have h₁ : cut u ≤ (e a).val := iSup_le fun t => iSup_le fun ht =>
      e.monotone (Rat.cast_lt.mp (ht.trans ha)).le
    have h₂ : (e b).val ≤ cut v := le_iSup_of_le b (le_iSup_of_le hb' le_rfl)
    have he : e a < e b := e.strictMono (Rat.cast_lt.mp hb)
    intro eq
    have const := (hi (f (cut v))).out (show cut u ∈ {z | f z = f (cut v)} from eq)
      (show cut v ∈ {z | f z = f (cut v)} from rfl)
    have h₃ : f (e a).val = f (cut v) := const ⟨h₁,(show (e a).val ≤ (e b).val from he.le).trans h₂⟩
    have h₄ : f (e b).val = f (cut v) := const ⟨h₁.trans he.le,h₂⟩
    exact he.ne (inj _ _ (h₃.trans h₄.symm))
  refine ⟨⟨fun u => ⟨_,mem_range_self (cut u)⟩,fun u v h => ?_⟩⟩
  rcases lt_trichotomy u v with hl | rfl | hg
  · exact (lt _ _ hl (congrArg Subtype.val h)).elim
  · rfl
  · exact (lt _ _ hg (congrArg Subtype.val h.symm)).elim
end Segments

theorem report_dichotomy {Γ : P → R} (c : ConvexFamily P) (h : AllCountable Γ) :
    (∀ p q, Γ p = Γ q) ∨ Nonempty (ℝ ↪ range Γ) := by
  by_cases hc : ∀ p q, Γ p = Γ q
  · exact Or.inl hc
  push Not at hc
  obtain ⟨p,q,hn⟩ := hc
  obtain ⟨e⟩ := Segments.continuum (fun t => Γ (c.path p q t)) (c.closed p q h)
    (c.interval p q h) (by simpa)
  have sub : range (fun t => Γ (c.path p q t)) ⊆ range Γ := range_comp_subset_range _ _
  exact Or.inr ⟨e.trans ⟨inclusion sub,inclusion_injective _⟩⟩

theorem below_continuum (Γ : P → R) (c : ConvexFamily P) (small : ¬ Nonempty (ℝ ↪ range Γ)) :
    (AllCountable Γ ↔ ∀ p q, Γ p = Γ q) ∧ (Elicitable Γ ↔ AllCountable Γ) ∧
    (Elicitable Γ ↔ Irreversible (weakDrift Γ)) := by
  have one : AllCountable Γ → ∀ p q, Γ p = Γ q := fun h => (report_dichotomy c h).resolve_right small
  have price : (∀ p q, Γ p = Γ q) → Elicitable Γ := fun eq =>
    extend_active _ 0 (fun p q ne => (ne (eq p q)).elim)
  have h : Irreversible (weakDrift Γ) → AllCountable Γ := allCountable_of_irreversible
  exact ⟨⟨one,fun eq => h (price eq).irreversible⟩,
    ⟨fun t => h t.irreversible,fun t => price (one t)⟩,⟨Elicitable.irreversible,fun t => price (one (h t))⟩⟩

end Universal
