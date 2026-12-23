import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identifiable elicitation on an affine chart

Points of `U` are laws in affine coordinates. Each report has an affine expected
score (maximize) and `k` affine expected identification equations. No topology
on reports, links, or their coefficient functions is assumed. `Covered` uses
one convex potential and exact equality flats, with no report labels.
-/

noncomputable section
open Set Module Filter
open scoped Topology Classical
namespace EDim

abbrev Vec (n : ℕ) := Fin n → ℝ

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A B : Type*}
  {U V : Set E} {G : E → A} {k l : ℕ}

/-- Reports outside the attained range can be discarded. `link` is written as
constancy on report classes, equivalently factorization on that range. -/
structure Scheme (U : Set E) (G : E → A) (k : ℕ) where
  report : E → Vec k
  a : Vec k → E →ₗ[ℝ] ℝ
  b : Vec k → ℝ
  V : Vec k → E →ₗ[ℝ] Vec k
  c : Vec k → Vec k
  truth : ∀ x ∈ U, ∀ y ∈ U, report x ≠ report y →
    a (report y) x + b (report y) < a (report x) x + b (report x)
  identify : ∀ x ∈ U, ∀ y ∈ U, V (report x) y + c (report x) = 0 ↔ report x = report y
  link : ∀ x ∈ U, ∀ y ∈ U, report x = report y → G x = G y

abbrev Feasible (U : Set E) (G : E → A) (k : ℕ) := Nonempty (Scheme U G k)

/-- Equality in the convex midpoint inequality. -/
def Flat (f : E → ℝ) (x y : E) : Prop :=
  2 * f (midpoint ℝ x y) = f x + f y

/-- A partition by full affine flats, realized by a single convex potential. -/
structure Atlas (U : Set E) (G : E → A) (k : ℕ) where
  f : E → ℝ
  cv : ConvexOn ℝ U f
  K : E → Submodule ℝ E
  size : ∀ x ∈ U, finrank ℝ E ≤ k + finrank ℝ (K x)
  cell : ∀ x ∈ U, ∀ y ∈ U, Flat f x y ↔ y - x ∈ K x
  refines : ∀ x ∈ U, ∀ y ∈ U, Flat f x y → G x = G y

abbrev Covered (U : Set E) (G : E → A) (k : ℕ) := Nonempty (Atlas U G k)

lemma mid_smul (x y : E) : midpoint ℝ x y = (1/2 : ℝ) • x + (1/2 : ℝ) • y := by
  rw [midpoint_eq_smul_add, smul_add, invOf_eq_inv, one_div]

lemma mid_le {f : E → ℝ} (h : ConvexOn ℝ U f) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    2 * f (midpoint ℝ x y) ≤ f x + f y := by
  rw [mid_smul]
  have hh := h.2 hx hy (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hh
  linarith

lemma flat_comm {f : E → ℝ} {x y : E} : Flat f x y ↔ Flat f y x := by
  unfold Flat
  rw [midpoint_comm, add_comm (f x)]

/-- A support tied at `y` gives midpoint equality. -/
def Supports (U : Set E) (f : E → ℝ) (x : E) (p : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ y ∈ U, f x + p (y - x) ≤ f y

lemma tied_flat {f : E → ℝ} (h : ConvexOn ℝ U f) {x y : E} {p : E →ₗ[ℝ] ℝ}
    (hx : x ∈ U) (hy : y ∈ U) (hp : Supports U f x p)
    (he : f x + p (y - x) = f y) : Flat f x y := by
  have hh := hp _ (h.1.midpoint_mem hx hy)
  rw [map_sub, mid_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hh
  rw [map_sub] at he
  unfold Flat
  have := mid_le h hx hy
  rw [mid_smul] at this ⊢
  linarith

lemma along {x : E} (ho : IsOpen U) (hx : x ∈ U) (v : E) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ U := by
  have h : Continuous (fun t : ℝ => x + t • v) := continuous_const.add (continuous_id.smul continuous_const)
  exact h.continuousAt.eventually (ho.eventually_mem (by simpa using hx : x + (0:ℝ) • v ∈ U))

section Finite
variable [FiniteDimensional ℝ E]

/-- Every finite convex function on an open chart has a support. Separate the
strict epigraph, and normalize by the positive vertical coefficient. -/
theorem supporting {f : E → ℝ} (ho : IsOpen U) (hf : ConvexOn ℝ U f)
    {x : E} (hx : x ∈ U) : ∃ p, Supports U f x p := by
  let S : Set (E × ℝ) := {u | u.1 ∈ U ∧ f u.1 < u.2}
  have hs : Convex ℝ S := by
    rintro ⟨u,r⟩ ⟨hu,hr⟩ ⟨v,t⟩ ⟨hv,ht⟩ a b ha hb hab
    refine ⟨hf.1 hu hv ha hb hab, lt_of_le_of_lt (hf.2 hu hv ha hb hab) ?_⟩
    change a * f u + b * f v < a * r + b * t
    change f u < r at hr
    change f v < t at ht
    rcases ha.eq_or_lt with e|e
    · have : b = 1 := by linarith
      simpa [← e, this] using ht
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hr e) (mul_le_mul_of_nonneg_left ht.le hb)
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    have h1 : ContinuousAt (fun v : E × ℝ => f v.1) u :=
      ((hf.continuousOn ho).continuousAt (ho.mem_nhds hu.1)).comp continuousAt_fst
    exact (continuousAt_fst.eventually (ho.eventually_mem hu.1)).and
      (h1.eventually_lt continuousAt_snd hu.2)
  obtain ⟨L,hL⟩ := geometric_hahn_banach_point_open hs hopen
    (show (x,f x) ∉ S from fun h => lt_irrefl _ h.2)
  let a := L (0,1)
  have split (y : E) (r : ℝ) : L (y,r) = L (y,0) + r * a := by
    change L (y,r) = L (y,0) + r • L (0,1)
    rw [← map_smul, ← map_add]
    simp
  have ha : 0 < a := by
    have h := hL (x,f x + 1) ⟨hx, by simp⟩
    rw [split x (f x), split x (f x + 1)] at h
    linarith
  let P : E →ₗ[ℝ] ℝ := L.toLinearMap.comp (LinearMap.inl ℝ E ℝ)
  refine ⟨(-a⁻¹) • P, ?_⟩
  intro y hy
  have h : L (x,f x) ≤ L (y,f y) := by
    by_contra! hb
    have hc : Continuous (fun r : ℝ => L (y,r)) := L.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨r,hr,hlt⟩ := (hc.continuousAt.eventually_lt continuousAt_const hb).exists_gt
    exact (hL (y,r) ⟨hy,hr⟩).not_ge hlt.le
  rw [split x (f x), split y (f y)] at h
  rw [LinearMap.smul_apply, smul_eq_mul, neg_mul, inv_mul_eq_div, map_sub]
  change f x + -((L (y,0) - L (x,0)) / a) ≤ f y
  rw [← sub_eq_add_neg, sub_le_comm, le_div_iff₀ ha]
  linarith

end Finite

namespace Scheme
variable (s : Scheme U G k)

def score (x y : E) : ℝ := s.a (s.report x) y + s.b (s.report x)
def value (x : E) : ℝ := s.score x x

lemma dominates {x y : E} (hx : x ∈ U) (hy : y ∈ U) : s.score x y ≤ s.value y := by
  by_cases h : s.report y = s.report x
  · simp [score, value, h]
  exact (s.truth y hy x hx h).le

lemma convex (hc : Convex ℝ U) : ConvexOn ℝ U s.value := by
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ U := hc hx hy ha hb hab
  have h₁ := mul_le_mul_of_nonneg_left (s.dominates hz hx) ha
  have h₂ := mul_le_mul_of_nonneg_left (s.dominates hz hy) hb
  change s.score z (a • x + b • y) ≤ a * s.value x + b * s.value y
  unfold score at h₁ h₂ ⊢
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith only [h₁, h₂, congrArg (fun t => t * s.b (s.report z)) hab]

lemma equal_iff (hc : Convex ℝ U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    Flat s.value x y ↔ s.report x = s.report y := by
  let z := midpoint ℝ x y
  have hz : z ∈ U := hc.midpoint_mem hx hy
  have id (u : E) : 2 * s.score u z = s.score u x + s.score u y := by
    unfold score z
    rw [mid_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  constructor
  · intro h
    change 2 * s.score z z = s.value x + s.value y at h
    have h₁ := s.dominates hz hx
    have h₂ := s.dominates hz hy
    have eq (u : E) (hu : u ∈ U) (he : s.score z u = s.value u) : s.report u = s.report z := by
      by_contra hne
      exact (s.truth u hu z hz hne).ne he
    exact (eq x hx (by linarith [id z])).trans (eq y hy (by linarith [id z])).symm
  · intro h
    have hh : s.score x y = s.value y := by simp [value, score, h]
    have h₁ := s.dominates hx hz
    have h₂ := mid_le (s.convex hc) hx hy
    change 2 * s.value z = s.value x + s.value y
    change 2 * s.value z ≤ _ at h₂
    have hx' : s.score x x = s.value x := rfl
    linarith only [id x, hh, h₁, h₂, hx']

/-- Every scheme determines a convex potential with full equality flats. -/
def atlas [FiniteDimensional ℝ E] (hc : Convex ℝ U) : Atlas U G k where
  f := s.value
  cv := s.convex hc
  K x := LinearMap.ker (s.V (s.report x))
  size x _ := by
    have hn := (s.V (s.report x)).finrank_range_add_finrank_ker
    have hr := (s.V (s.report x)).range.finrank_le
    have hr' : finrank ℝ (s.V (s.report x)).range ≤ k := by simpa [Vec] using hr
    exact hn.ge.trans (Nat.add_le_add_right hr' _)
  cell x hx y hy := by
    rw [s.equal_iff hc hx hy, ← s.identify x hx y hy, LinearMap.mem_ker, map_sub]
    have hz := (s.identify x hx x hx).mpr rfl
    rw [sub_eq_zero, ← hz, add_left_inj]
  refines x hx y hy h := s.link x hx y hy ((s.equal_iff hc hx hy).mp h)

end Scheme

namespace Atlas
variable (s : Atlas U G k)

lemma self {x : E} (hx : x ∈ U) : Flat s.f x x :=
  (s.cell x hx x hx).mpr (by simp)

/-- A support at one point prices every point of its full equality flat exactly.
Use a short extension of the segment behind `x`, then its midpoint with `y`. -/
theorem price (ho : IsOpen U) {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    {p : E →ₗ[ℝ] ℝ} (hp : Supports U s.f x p) (he : Flat s.f x y) :
    s.f x + p (y - x) = s.f y := by
  have he' := (s.cell y hy x hx).mp (flat_comm.mp he)
  obtain ⟨t,ht,hz,ht'⟩ := ((along ho hx (x-y)).and (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists_gt
  change t < 1 at ht'
  let z := x + t • (x-y)
  have hz' : z ∈ U := hz
  have hm : Flat s.f y z := by
    apply (s.cell y hy z hz').mpr
    have h : z - y = (x-y) + t • (x-y) := by unfold z; abel
    rw [h]
    exact (s.K y).add_mem he' ((s.K y).smul_mem t he')
  have hmid : midpoint ℝ y z = ((1+t)/2) • x + ((1-t)/2) • y := by
    rw [mid_smul]
    unfold z
    module
  have hc := s.cv.2 hx hy (show (0:ℝ) ≤ (1+t)/2 by linarith)
    (show (0:ℝ) ≤ (1-t)/2 by linarith) (by ring)
  simp only [smul_eq_mul] at hc
  unfold Flat at hm
  rw [hmid] at hm
  have hlow := hp z hz'
  have diff : z - x = t • (x-y) := by unfold z; abel
  rw [diff, map_smul, smul_eq_mul, map_sub] at hlow
  refine le_antisymm (hp y hy) ?_
  rw [map_sub]
  apply le_of_mul_le_mul_left _ ht
  linarith only [hlow, hm, hc]

/-- A supporting functional also supports at a second point where it is exact. -/
lemma transfer {f : E → ℝ} {x y : E} {p : E →ₗ[ℝ] ℝ}
    (hp : Supports U f x p) (he : f x + p (y-x) = f y) : Supports U f y p := by
  intro z hz
  have := hp z hz
  rw [map_sub] at this he ⊢
  linarith

variable [FiniteDimensional ℝ E]

lemma trans (ho : IsOpen U) {x y z : E} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (h : Flat s.f x y) (g : Flat s.f y z) : Flat s.f x z := by
  obtain ⟨p,hp⟩ := supporting ho s.cv hx
  have a := s.price ho hx hy hp h
  have b := s.price ho hy hz (transfer hp a) g
  apply tied_flat s.cv hx hz hp
  rw [map_sub] at a b ⊢
  linarith

private lemma embed (hk : 0 < k) : ∃ e : E → Vec k, Function.Injective e := by
  open Cardinal in
    have card : Cardinal.mk E ≤ Cardinal.mk ℝ := by
      refine (Cardinal.mk_le_of_injective (finBasis ℝ E).equivFun.injective).trans ?_
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_fin, Cardinal.mk_real]
      exact (Cardinal.power_le_power_left Cardinal.continuum_ne_zero
        Cardinal.natCast_lt_aleph0.le).trans Cardinal.continuum_power_aleph0.le
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp card
    exact ⟨fun x _ => e x, fun _ _ h => e.injective (congrFun h ⟨0,hk⟩)⟩

private def pick (S : Set E) : E := if h : S.Nonempty then h.some else 0

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma pick_mem {S : Set E} (h : S.Nonempty) : pick S ∈ S := by
  simp [pick, h, h.some_mem]

/-- Labels carry no smoothness condition. At dimension zero every flat is full. -/
theorem labels (ho : IsOpen U) : ∃ r : E → Vec k,
    ∀ x ∈ U, ∀ y ∈ U, r x = r y ↔ Flat s.f x y := by
  by_cases hk : k = 0
  · refine ⟨fun _ => 0, fun x hx y hy => ?_⟩
    have he := s.size x hx
    have htop := Submodule.eq_top_of_finrank_eq (le_antisymm (s.K x).finrank_le (by omega))
    rw [s.cell x hx y hy, htop]
    simp
  obtain ⟨e,hin⟩ := embed (E := E) (Nat.pos_of_ne_zero hk)
  let C (x : E) := {y | y ∈ U ∧ Flat s.f x y}
  have mem (x : E) (hx : x ∈ U) : pick (C x) ∈ C x := pick_mem ⟨x,hx,s.self hx⟩
  refine ⟨fun x => e (pick (C x)), fun x hx y hy => ?_⟩
  rw [hin.eq_iff]
  constructor
  · intro he
    have h := mem x hx
    rw [he] at h
    exact s.trans ho hx h.1 hy h.2 (flat_comm.mp (mem y hy).2)
  · intro he
    apply congrArg pick
    ext z
    exact ⟨fun h => ⟨h.1,s.trans ho hy hx h.1 (flat_comm.mp he) h.2⟩,
      fun h => ⟨h.1,s.trans ho hx hy h.1 he h.2⟩⟩

lemma equations {x : E} (hx : x ∈ U) :
    ∃ v : E →ₗ[ℝ] Vec k, ∀ d, v d = 0 ↔ d ∈ s.K x := by
  have h := s.size x hx
  have hn := (s.K x).finrank_quotient_add_finrank
  have hq : finrank ℝ (E ⧸ s.K x) ≤ finrank ℝ (Vec k) := by
    rw [finrank_pi, Fintype.card_fin]
    omega
  obtain ⟨v,hv⟩ := finrank_le_iff_exists_linearMap.mp hq
  refine ⟨v.comp (s.K x).mkQ, fun d => ?_⟩
  rw [LinearMap.comp_apply, ← v.map_zero, hv.eq_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

include s in
/-- Reconstruct one affine score and `k` affine equations per occupied report. -/
theorem realize (ho : IsOpen U) : Feasible U G k := by
  obtain ⟨r,hr⟩ := s.labels ho
  let d (i : Vec k) := pick {x | x ∈ U ∧ r x = i}
  have hd (x : E) (hx : x ∈ U) : d (r x) ∈ U ∧ r (d (r x)) = r x :=
    pick_mem (S := {y | y ∈ U ∧ r y = r x}) ⟨x,hx,rfl⟩
  have hsup (i : Vec k) : ∃ p, d i ∈ U → Supports U s.f (d i) p := by
    by_cases h : d i ∈ U
    · obtain ⟨p,hp⟩ := supporting ho s.cv h
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun hi => (h hi).elim⟩
  have heq (i : Vec k) : ∃ v : E →ₗ[ℝ] Vec k, d i ∈ U → ∀ w, v w = 0 ↔ w ∈ s.K (d i) := by
    by_cases h : d i ∈ U
    · obtain ⟨v,hv⟩ := s.equations h
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun hi => (h hi).elim⟩
  choose a ha using hsup
  choose v hv using heq
  refine ⟨⟨r,a,fun i => s.f (d i) - a i (d i),v,fun i => -v i (d i),?_,?_,?_⟩⟩
  · intro x hx y hy hne
    obtain ⟨h₁,h₂⟩ := hd x hx
    obtain ⟨h₃,h₄⟩ := hd y hy
    have e := s.price ho h₁ hx (ha _ h₁) ((hr _ h₁ x hx).mp h₂)
    have lt : s.f (d (r y)) + a (r y) (x - d (r y)) < s.f x := by
      refine lt_of_le_of_ne (ha _ h₃ _ hx) ?_
      intro eq
      exact hne (((hr _ h₃ x hx).mpr (tied_flat s.cv h₃ hx (ha _ h₃) eq)).symm.trans h₄)
    rw [map_sub] at e lt
    linarith only [e,lt]
  · intro x hx y hy
    obtain ⟨h₁,h₂⟩ := hd x hx
    rw [← sub_eq_add_neg, ← map_sub, hv _ h₁, ← s.cell _ h₁ _ hy, ← hr _ h₁ _ hy, h₂]
  · exact fun x hx y hy h => s.refines _ hx _ hy ((hr x hx y hy).mp h)

end Atlas

/-- A geometric characterization of every dimension class on an open convex chart. -/
theorem feasible_iff [FiniteDimensional ℝ E] (ho : IsOpen U) (hc : Convex ℝ U) :
    Feasible U G k ↔ Covered U G k :=
  ⟨fun ⟨s⟩ => ⟨s.atlas hc⟩, fun ⟨s⟩ => s.realize ho⟩

end EDim
