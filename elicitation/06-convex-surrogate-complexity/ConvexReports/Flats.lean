import ConvexReports.Restricted
import ConvexReports.Atlas

/-!
# Flats through excluded laws

Equality of a supporting panel at a center forces vanishing slack on its
support. All balanced laws on that support therefore share the same minimizing
sequence, even when the center has no optimizer and is outside the promise.
-/

noncomputable section
open Set Module
open scoped Classical
namespace ConvexReports

variable {Y E I A V U : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Loss Y U} {P : I → Vector Y} {Γ : I → Set A} {ψ : U → A}
    {p q : Vector Y}

/-- Absolute continuity on a finite alphabet. -/
def Supported (q p : Vector Y) := ∀ y, p y = 0 → q y = 0

theorem Supported.domination (hp : ∀ y, 0 ≤ p y) (h : Supported q p) :
    ∃ c : ℝ, 0 < c ∧ ∀ y, q y ≤ c * p y := by
  obtain ⟨b,hb⟩ := (finite_range (fun y => q y / p y)).bddAbove
  refine ⟨max b 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun y => ?_⟩
  by_cases hy : p y = 0
  · simp [hy,h y hy]
  exact (div_le_iff₀ (lt_of_le_of_ne (hp y) (Ne.symm hy))).mp
    ((hb (mem_range_self y)).trans (le_max_left _ _))

/-- Dual optimality is expressed by approximate contact at the center. -/
structure Flat (σ : U → E) (L : Loss Y U) (p : Vector Y) where
  plane : Panel Y E
  below : ∀ y u, plane.eval y (σ u) ≤ L y u
  balance : plane.price p = 0
  contact : ∀ ε : ℝ, 0 < ε → ∃ u, risk L p u < plane.value p + ε

theorem flat_exists {L : Loss Y E} [FiniteDimensional ℝ E] (hL : ConvexLoss L) (hp : ∀ y, 0 ≤ p y)
    (hf : FiniteRisk L p) : Nonempty (Flat id L p) := by
  let b := sInf (range (risk L p))
  obtain ⟨D,hu,hz,hb⟩ := support hL hp b (fun u => csInf_le hf (mem_range_self u))
  refine ⟨⟨D,hu,hz,fun ε hε => ?_⟩⟩
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := exists_lt_of_csInf_lt (range_nonempty (risk L p))
    (show b < D.value p + ε by linarith)
  exact ⟨u,hu⟩

namespace Flat
variable {σ : U → E} (F : Flat σ L p)

theorem lower (hp : ∀ y, 0 ≤ q y) (hz : F.plane.price q = 0) (u : U) :
    F.plane.value q ≤ risk L q u := by
  calc
    _ = risk F.plane.eval q (σ u) := by rw [Panel.risk_eval,hz]; simp
    _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (F.below y u) (hp y)

/-- A quantitative comparison for every report, with the exact density-ratio
constant. Neither law needs a minimizer. -/
theorem compare {r : Vector Y} {c : ℝ} (h : ∀ y, q y ≤ c * r y)
    (hq : F.plane.price q = 0) (hr : F.plane.price r = 0) (u : U) :
    risk L q u - F.plane.value q ≤ c * (risk L r u - F.plane.value r) := by
  have he (s : Vector Y) (hs : F.plane.price s = 0) :
      risk L s u - F.plane.value s = ∑ y, s y * (L y u - F.plane.eval y (σ u)) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    change _ = risk L s u - risk F.plane.eval s (σ u)
    rw [Panel.risk_eval,hs]; simp
  rw [he _ hq,he _ hr,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h y) (sub_nonneg.mpr (F.below y u))

/-- Every balanced supported law inherits approximate contact from the center. -/
theorem near (hp : ∀ y, 0 ≤ p y) (hs : Supported q p) (hq : F.plane.price q = 0)
    (ε : ℝ) (hε : 0 < ε) : ∃ u, risk L q u < F.plane.value q + ε := by
  obtain ⟨c,hc,h⟩ := hs.domination hp
  obtain ⟨u,hu⟩ := F.contact (ε/c) (div_pos hε hc)
  have he := (lt_div_iff₀' hc).mp (show risk L p u - F.plane.value p < ε/c by linarith)
  exact ⟨u,by linarith [F.compare h hq F.balance u]⟩

/-- A single exact optimizer transfers to every balanced law it dominates. -/
theorem transfer {r : Vector Y} (hp : ∀ y, 0 ≤ p y) (hr : ∀ y, 0 ≤ r y)
    (hq : ∀ y, 0 ≤ q y) (hs : Supported r p) (ht : Supported q r)
    (hz : F.plane.price r = 0) (hw : F.plane.price q = 0)
    {u : U} (hu : Best L r u) : Best L q u := by
  have he : risk L r u ≤ F.plane.value r := by
    by_contra! hbad
    obtain ⟨x,hx⟩ := F.near hp hs hz _ (sub_pos.mpr hbad)
    linarith [hu x]
  obtain ⟨c,hc,h⟩ := ht.domination hr
  have hle := (F.compare h hw hz u).trans (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr he))
  exact fun v => (sub_nonpos.mp hle).trans (F.lower hq hw v)

/-- A finite list of gap conditions is met simultaneously by a near minimizer
at the center. -/
theorem joint (hp : ∀ y, 0 ≤ p y) (t : Finset I) (hs : ∀ i ∈ t, Supported (P i) p)
    (hz : ∀ i ∈ t, F.plane.price (P i) = 0) (δ : I → ℝ) (hd : ∀ i, 0 < δ i) :
    ∃ u, ∀ i ∈ t, risk L (P i) u < F.plane.value (P i) + δ i := by
  have scales (i : t) := (hs i i.property).domination hp
  choose c hc h using scales
  let a (i : t) := δ i / c i
  have ha (i : t) : 0 < a i := div_pos (hd i) (hc i)
  obtain ⟨ε,hε,he⟩ := (finite_range a).isCompact.exists_forall_le'
    continuous_id.continuousOn (a := (0 : ℝ)) (by rintro _ ⟨i,rfl⟩; exact ha i)
  obtain ⟨u,hu⟩ := F.contact ε hε
  refine ⟨u,fun i hi => ?_⟩
  let j : t := ⟨i,hi⟩
  have hlt := (lt_div_iff₀' (hc j)).mp ((show risk L p u - F.plane.value p < ε by linarith).trans_le
    (show ε ≤ δ i / c j from he _ (mem_range_self j)))
  have hle := F.compare (q := P i) (h j) (hz i hi) F.balance u
  linarith

theorem compatible (hp : ∀ y, 0 ≤ p y) (hP : ∀ i y, 0 ≤ P i y)
    (hcal : Calibrated P Γ L ψ) (t : Finset I) (hs : ∀ i ∈ t, Supported (P i) p)
    (hz : ∀ i ∈ t, F.plane.price (P i) = 0) : ∃ a, ∀ i ∈ t, a ∈ Γ i := by
  choose v ε hε he using fun i => (hcal i).2
  obtain ⟨u,hu⟩ := F.joint hp t hs hz ε hε
  refine ⟨ψ u,fun i hi => ?_⟩
  by_contra hn
  linarith [he i u hn, hu i hi, F.lower (hP i) (hz i hi) (v i)]

end Flat

variable [AddCommGroup V] [Module ℝ V]

/-- Rank obstruction from a deleted center. Each nonzero direction supplies
incompatible laws on the two open rays. Their distances may differ. -/
structure Radial (P : I → Vector Y) (Γ : I → Set A) (p : Vector Y)
    (T : V →ₗ[ℝ] Vector Y) : Prop where
  center : ∀ y, 0 < p y
  positive : ∀ i y, 0 < P i y
  both : ∀ x : V, x ≠ 0 → ∃ i j : I, ∃ t s : ℝ, 0 < t ∧ 0 < s ∧
    P i = p + t • T x ∧ P j = p - s • T x ∧ Disjoint (Γ i) (Γ j)

namespace Radial
variable {T : V →ₗ[ℝ] Vector Y} (H : Radial P Γ p T)
include H

/-- The risk at the center is bounded below by interpolation, without
any assumption on laws outside the promise. -/
theorem finiteRisk [Nontrivial V] (hf : ∀ i, FiniteRisk L (P i)) : FiniteRisk L p := by
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨i,j,t,s,ht,hs,hi,hj,_⟩ := H.both x hx
  obtain ⟨a,ha⟩ := hf i
  obtain ⟨b,hb⟩ := hf j
  refine ⟨(s*a + t*b)/(s+t),?_⟩
  rintro _ ⟨u,rfl⟩
  have h := add_le_add (mul_le_mul_of_nonneg_left (ha (mem_range_self u)) hs.le)
    (mul_le_mul_of_nonneg_left (hb (mem_range_self u)) ht.le)
  rw [hi,hj,risk_add,risk_sub,risk_smul,risk_smul] at h
  exact (div_le_iff₀ (add_pos hs ht)).mpr (h.trans_eq (by ring))

variable [FiniteDimensional ℝ E]

/-- A common restriction for both notions of prediction. -/
theorem rank (h : Via P Γ E) : finrank ℝ V ≤ finrank ℝ E := by
  nontriviality V
  obtain ⟨S,L,ψ,hL,he⟩ := h
  have hf (i : I) : FiniteRisk (Domain.within S L) (P i) :=
    he.elim (fun hh => (hh i).1.choose_spec.finiteRisk) (fun hh => (hh i).1)
  obtain ⟨D,hD,hz,hc⟩ := Domain.support hL H.center (H.finiteRisk hf)
  let F : Flat (Subtype.val : S → E) (Domain.within S L) p := ⟨D,hD,hz,hc⟩
  have hh (i j : I) (hi : F.plane.price (P i) = 0) (hj : F.plane.price (P j) = 0)
      (hd : Disjoint (Γ i) (Γ j)) : False := by
    rcases he with he|hc'
    · obtain ⟨u,hu⟩ := (he i).1
      have hj' := F.transfer (fun y => (H.center y).le) (fun y => (H.positive i y).le)
        (fun y => (H.positive j y).le) (fun y hy => ((H.center y).ne' hy).elim)
        (fun y hy => ((H.positive i y).ne' hy).elim) hi hj hu
      exact disjoint_left.mp hd ((he i).2 u hu) ((he j).2 u hj')
    obtain ⟨_,ha⟩ := F.compatible (fun y => (H.center y).le) (fun i y => (H.positive i y).le)
      hc' {i,j} (fun _ _ y hy => ((H.center y).ne' hy).elim) (by simp [hi,hj])
    exact disjoint_left.mp hd (ha i (by simp)) (ha j (by simp))
  have hinj : Function.Injective (F.plane.price.comp T) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change F.plane.price (T x) = 0 at hx
    by_contra hn
    obtain ⟨i,j,t,s,_,_,hi,hj,hd⟩ := H.both x hn
    exact hh i j (by simp [hi,F.balance,hx]) (by simp [hj,F.balance,hx]) hd
  simpa only [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hinj

end Radial

end ConvexReports
