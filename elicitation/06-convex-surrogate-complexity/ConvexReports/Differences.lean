import ConvexReports.Mode

/-!
# Exact affine-rank rule, including experiments with the entire tie locus excised

Use the rank of action differences, not the rank of the reward matrix. A
common interior tie anywhere on the mass hyperplane makes this bound exact
as long as the experiment sees every nonconstant direction from that law.
The direction of a nonzero signal matters; its magnitude need not tend to 0.
-/

noncomputable section
open Set Module Filter Topology
open scoped Classical
namespace ConvexReports

variable {Y I A E V : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : I → Vector Y} {Γ : I → Set A}

abbrev Coord (d : ℕ) := Vector (Fin d)

theorem dim_coord (d : ℕ) : finrank ℝ (Coord d) = d := by simp [Coord]

namespace Rewards

variable [AddCommGroup V] [Module ℝ V]

/-- Linear map of action values relative to one action. -/
def diff (R : A → V →ₗ[ℝ] ℝ) (a : A) : V →ₗ[ℝ] Vector A :=
  LinearMap.pi fun j => R j - R a

def tied (R : A → V →ₗ[ℝ] ℝ) (x : V) := ∀ i j, R i x = R j x

def optimal (R : A → V →ₗ[ℝ] ℝ) (x : V) := winners (fun j => R j x)

theorem zero_iff {R : A → V →ₗ[ℝ] ℝ} (a : A) (x : V) : diff R a x = 0 ↔ tied R x := by
  have he : diff R a x = 0 ↔ ∀ j, R j x = R a x := by
    simp only [diff,funext_iff,LinearMap.pi_apply,LinearMap.sub_apply,Pi.zero_apply,sub_eq_zero]
  exact he.trans ⟨fun h i j => (h i).trans (h j).symm,fun h j => h j a⟩

/-- A common maximizer of two opposite perturbations would make the
entire direction a tie. -/
theorem opposite {R : A → V →ₗ[ℝ] ℝ} {p x : V} (hp : tied R p) (hx : ¬ tied R x)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Disjoint (optimal R (p + t • x)) (optimal R (p - s • x)) := by
  refine disjoint_left.mpr fun a ha hb => hx ?_
  have he (j : A) : R j x = R a x := by
    have u := ha j
    have v := hb j
    simp only [map_add,map_sub,map_smul,smul_eq_mul,hp j a] at u v
    exact le_antisymm (le_of_mul_le_mul_left (le_of_add_le_add_left u) ht)
      (le_of_mul_le_mul_left ((sub_le_sub_iff_left _).mp v) hs)
  exact fun i j => (he i).trans (he j).symm

variable [Fintype A] {R : A → Vector Y →ₗ[ℝ] ℝ} {p : Vector Y} {m : ℝ}

def rank (R : A → Vector Y →ₗ[ℝ] ℝ) (a : A) := finrank ℝ (diff R a).range

/-- The optimal action can be decoded from coordinates on the image of the
difference map. This works for all fixed-mass laws, including ties. -/
theorem upper (hm : 0 < m) (hP : ∀ i, ∑ y, P i y = m) (a : A)
    (hΓ : ∀ i, optimal R (P i) ⊆ Γ i) : BothVia P Γ (Coord (rank R a)) := by
  let _ : Nonempty A := ⟨a⟩
  let D := diff R a
  let e := (finBasis ℝ D.range).equivFun
  let f := e.toLinearMap.comp D.rangeRestrict
  let g := D.range.subtype.comp e.symm.toLinearMap
  refine reward_upper hm hP (fun k => (LinearMap.proj k).comp f) g
    (fun j => ((LinearMap.proj j).comp g).continuous_of_finiteDimensional) (fun i j hj => ?_)
  have he (x) : g (f x) = D x := by
    change (e.symm (e (D.rangeRestrict x))).val = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  apply hΓ i
  intro k
  have hk : g (f (P i)) k ≤ g (f (P i)) j := hj k
  rw [he] at hk
  exact (sub_le_sub_iff_right (R a (P i))).mp hk

/-- A witness for each ray can skip any neighborhood of the common tie. -/
def Sees (P : I → Vector Y) (p : Vector Y) (R : A → Vector Y →ₗ[ℝ] ℝ) :=
  ∀ x, (∑ y, x y) = 0 → ¬tied R x → ∃ (i : I) (t : ℝ),
    0 < t ∧ (∀ y, 0 < P i y) ∧ P i = p + t • x

omit [Fintype A] in
theorem sees_of_full (hp : ∀ y, 0 < p y) (ht : tied R p)
    (h : ∀ q : Vector Y, (∀ y, 0 < q y) → (∑ y, q y) = ∑ y, p y → ¬tied R q →
      ∃ i, P i = q) : Sees P p R := by
  intro x hz hn
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ y, 0 < (p + t • x) y := by
    refine eventually_all.mpr fun y => ?_
    have hc : Continuous (fun t : ℝ => p y + t*x y) := by fun_prop
    exact (isOpen_lt continuous_const hc).mem_nhds (by simpa using hp y)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hall
  let t := ε/2
  have ht' : 0 < t := half_pos hε
  have hpos := he (y := t) (by simp only [Real.dist_eq,sub_zero,abs_of_pos ht']; exact half_lt_self hε)
  have hn' : ¬tied R (p + t • x) := by
    refine fun he' => hn (fun i j => ?_)
    have hu := he' i j
    simp only [map_add,map_smul,smul_eq_mul,ht i j] at hu
    exact mul_left_cancel₀ ht'.ne' (add_left_cancel hu)
  obtain ⟨i,hi⟩ := h _ hpos (by simp [Finset.sum_add_distrib,← Finset.mul_sum,hz]) hn'
  exact ⟨i,t,ht',by rwa [hi],hi⟩

omit [Fintype A] in
/-- Choose a linear lift of every difference signal and subtract a multiple
of the tied law to return to the total-zero tangent space. -/
theorem centered_section (a : A) (hm : 0 < ∑ y, p y) (ht : tied R p) :
    ∃ T : (diff R a).range →ₗ[ℝ] Vector Y, (∀ x, ∑ y, T x y = 0) ∧
      ∀ x, x ≠ 0 → ¬tied R (T x) := by
  let D := diff R a
  have hsurj : D.rangeRestrict.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨x,y,rfl⟩
    exact ⟨y,rfl⟩
  obtain ⟨U,hU⟩ := LinearMap.exists_rightInverse_of_surjective _ hsurj
  let B := ((∑ y, p y)⁻¹ • (Bands.total Y).comp U)
  let T := U - B.smulRight p
  have hb (x) : B x = (∑ y, U x y) / (∑ y, p y) := by
    simp [B,Bands.total_apply,div_eq_inv_mul]
  refine ⟨T,fun x => ?_,fun x hx he => hx ?_⟩
  · simp only [T,LinearMap.sub_apply,LinearMap.smulRight_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hb,div_mul_cancel₀ _ hm.ne',sub_self]
  · have hu : D (U x) = x.val := congrArg Subtype.val (LinearMap.congr_fun hU x)
    have hz : D (T x) = 0 := (zero_iff a _).mpr he
    have hdp : D p = 0 := (zero_iff a _).mpr ht
    rw [show T x = U x - B x • p from rfl,map_sub,map_smul,hu,hdp,smul_zero,sub_zero] at hz
    exact Subtype.ext hz

omit [Fintype A] in
/-- No attainment or target requirement at p. -/
theorem lower [FiniteDimensional ℝ E] (a : A) (hp : ∀ y, 0 < p y)
    (hm : 0 < ∑ y, p y) (ht : tied R p) (hs : Sees P p R)
    (hΓ : ∀ i, Γ i ⊆ optimal R (P i)) (hc : Via P Γ E) : rank R a ≤ finrank ℝ E := by
  obtain ⟨T,hT,hne⟩ := centered_section a hm ht
  let J := {i : I // ∀ y, 0 < P i y}
  let f : J → I := Subtype.val
  have hr : Radial (fun j => P (f j)) (fun j => Γ (f j)) p T := by
    refine ⟨hp,fun j => j.property,fun x hx => ?_⟩
    obtain ⟨i,t,ht',hi,h₁⟩ := hs _ (hT x) (hne x hx)
    obtain ⟨j,s,hs',hj,h₂⟩ := hs _ (hT (-x)) (hne _ (neg_ne_zero.mpr hx))
    rw [map_neg,smul_neg,← sub_eq_add_neg] at h₂
    refine ⟨⟨i,hi⟩,⟨j,hj⟩,t,s,ht',hs',h₁,h₂,Disjoint.mono (hΓ i) (hΓ j) ?_⟩
    rw [h₁,h₂]
    exact opposite ht (hne x hx) ht' hs'
  exact hr.rank (hc.restrict f)

end Rewards
end ConvexReports
