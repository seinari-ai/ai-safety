import Countable
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# A cone test for uncountable law and report spaces

The key is to cover pairs by strict Jensen gaps of continuous Bayes risks.
This avoids any topology on the reports. A single series of positive weights
controls all risks on the open mass cone; two-sided coordinate perturbations
then control every active loss, even when there are uncountably many of them.
-/

noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Classical ENNReal Topology

namespace Elicitation

variable {Y R : Type*} [MeasurableSpace Y] {P : Set (ProbabilityMeasure Y)}

def masses (p : ProbabilityMeasure Y) (i : Y) : ℝ := p.toMeasure.real {i}

/-- Remove the normalization constraint by taking every strictly positive multiple. -/
def massCone (P : Set (ProbabilityMeasure Y)) : Set (Y → ℝ) :=
  {x | ∃ p : P, ∃ a : ℝ, 0 < a ∧ x = a • masses p.val}

private theorem inCone (p : P) : masses p.val ∈ massCone P := ⟨p, 1, one_pos, (one_smul _ _).symm⟩

private theorem addCone (hc : Convex ℝ (massCone P)) {x y : Y → ℝ}
    (hx : x ∈ massCone P) (hy : y ∈ massCone P) : x + y ∈ massCone P := by
  obtain ⟨p, a, ha, he⟩ := hc hx hy (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨p, 2*a, by positivity, ?_⟩
  rw [← smul_add] at he
  rw [mul_smul, ← he, smul_smul]
  norm_num

variable [Fintype Y] [MeasurableSingletonClass Y]

private theorem atomRisk (p : P) (l : Tests P) : masses p.val ⬝ᵥ l.val = expect p l := by
  change _ = ∫ i, l.val i ∂p.val.toMeasure
  rw [integral_fintype Integrable.of_finite]
  rfl

namespace Continuum

variable {Γ : P → R}

/-- Each coordinate is a weakly truthful array on the occupied reports. -/
private abbrev Witness (Γ : P → R) := {g : R → Tests P // ∀ j, 0 ≤ weakDrift Γ j g}

private def risk (Γ : P → R) (g : Witness Γ) (x : Y → ℝ) : ℝ :=
  sInf (range fun p : P => x ⬝ᵥ (g.val (Γ p)).val)

private theorem scaled (g : Witness Γ) (p : P) {a : ℝ} (ha : 0 < a) :
    risk Γ g (a • masses p.val) = a * expect p (g.val (Γ p)) := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨p, by simp only [smul_dotProduct, atomRisk, smul_eq_mul]⟩
  · rintro _ ⟨q, rfl⟩
    simp only [smul_dotProduct, smul_eq_mul, atomRisk]
    exact mul_le_mul_of_nonneg_left (weak_expect g.property p q) ha.le

private theorem truthful (g : Witness Γ) (p : P) :
    risk Γ g (masses p.val) = expect p (g.val (Γ p)) := by
  simpa only [one_smul, one_mul] using scaled g p one_pos

private theorem below (g : Witness Γ) {x : Y → ℝ} (hx : x ∈ massCone P) (q : P) :
    risk Γ g x ≤ x ⬝ᵥ (g.val (Γ q)).val := by
  obtain ⟨p, a, ha, rfl⟩ := hx
  rw [scaled g p ha, smul_dotProduct, smul_eq_mul, atomRisk]
  exact mul_le_mul_of_nonneg_left (weak_expect g.property p q) ha.le

private theorem attained {x : Y → ℝ} (hx : x ∈ massCone P) :
    ∃ p : P, ∀ g : Witness Γ, risk Γ g x = x ⬝ᵥ (g.val (Γ p)).val := by
  obtain ⟨p, a, ha, rfl⟩ := hx
  exact ⟨p, fun g => by rw [scaled g p ha, smul_dotProduct, smul_eq_mul, atomRisk]⟩

private theorem continuousRisk (ho : IsOpen (massCone P)) (hc : Convex ℝ (massCone P))
    (g : Witness Γ) : ContinuousOn (risk Γ g) (massCone P) := by
  apply ConcaveOn.continuousOn ho
  refine ⟨hc, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨p,hp⟩ := attained (Γ := Γ) (hc hx hy ha hb hab)
  rw [hp g, add_dotProduct, smul_dotProduct, smul_dotProduct]
  exact add_le_add (smul_le_smul_of_nonneg_left (below g hx p) ha)
    (smul_le_smul_of_nonneg_left (below g hy p) hb)

/-- Both endpoints cannot share the midpoint report. Expose one comparison with
that report. Its strictness yields an open Jensen gap, without regularity of Γ. -/
private theorem bend (hc : Convex ℝ (massCone P)) (h : Irreversible (weakDrift Γ))
    (p q : P) (ne : Γ p ≠ Γ q) : ∃ g : Witness Γ,
      risk Γ g (masses p.val) + risk Γ g (masses q.val) <
        risk Γ g (masses p.val + masses q.val) := by
  obtain ⟨r, hr⟩ := attained (Γ := Γ) (addCone hc (inCone p) (inCone q))
  have strict (u : P) (hu : Γ u ≠ Γ r) : ∃ g : Witness Γ,
      expect u (g.val (Γ u)) < expect u (g.val (Γ r)) := by
    let j : Pair Γ := ⟨(u, r), hu⟩
    obtain ⟨g, hw, hs⟩ := expose j (h j)
    exact ⟨⟨g,hw⟩, sub_pos.mp hs⟩
  simp_rw [truthful, hr, add_dotProduct, atomRisk]
  by_cases eq : Γ p = Γ r
  · obtain ⟨g, hg⟩ := strict q (fun he => ne (eq.trans he.symm))
    exact ⟨g, add_lt_add_of_le_of_lt (weak_expect g.property p r) hg⟩
  · obtain ⟨g, hg⟩ := strict p eq
    exact ⟨g, add_lt_add_of_lt_of_le hg (weak_expect g.property q r)⟩

/-- Select countably many arrays whose strictly positive gaps cover all moves. -/
private theorem cover (ho : IsOpen (massCone P)) (hc : Convex ℝ (massCone P))
    (h : Irreversible (weakDrift Γ)) [Nonempty (Pair Γ)] :
    ∃ g : ℕ → Witness Γ, ∀ e, ∃ n, 0 < weakDrift Γ e (g n).val := by
  let C := massCone P
  let U (g : Witness Γ) := {z : C × C | risk Γ g z.1.val + risk Γ g z.2.val <
    risk Γ g (z.1.val + z.2.val)}
  have op (g : Witness Γ) : IsOpen (U g) := by
    have c := continuousRisk ho hc g
    have a : Continuous (fun z : C × C => z.1.val) := continuous_subtype_val.comp continuous_fst
    have b : Continuous (fun z : C × C => z.2.val) := continuous_subtype_val.comp continuous_snd
    exact isOpen_lt ((c.comp_continuous a (fun z => z.1.property)).add
      (c.comp_continuous b (fun z => z.2.property)))
      (c.comp_continuous (a.add b) (fun z => addCone hc z.1.property z.2.property))
  obtain ⟨T, hT, ht⟩ := isOpen_iUnion_countable U op
  have covered (e : Pair Γ) : ∃ g ∈ T, 0 < weakDrift Γ e g.val := by
    let p := e.val.1
    let q := e.val.2
    let z : C × C := (⟨_, inCone p⟩, ⟨_, inCone q⟩)
    have hu : z ∈ ⋃ g ∈ T, U g := by
      rw [ht, mem_iUnion]
      exact bend hc h p q e.property
    obtain ⟨g, hg, hj⟩ := mem_iUnion₂.mp hu
    change risk Γ g (masses p.val) + risk Γ g (masses q.val) <
      risk Γ g (masses p.val + masses q.val) at hj
    have hs := hj.trans_le (below g (addCone hc (inCone p) (inCone q)) q)
    rw [truthful, truthful, add_dotProduct, atomRisk, atomRisk, add_lt_add_iff_right] at hs
    exact ⟨g, hg, sub_pos.mpr hs⟩
  obtain ⟨g, hg, _⟩ := covered (Classical.arbitrary (Pair Γ))
  have : Nonempty T := ⟨⟨g,hg⟩⟩
  have := hT.to_subtype
  obtain ⟨a, ha⟩ := exists_surjective_nat T
  refine ⟨fun n => (a n).val, fun e => ?_⟩
  obtain ⟨b, hb, hp⟩ := covered e
  obtain ⟨n, hn⟩ := ha ⟨b,hb⟩
  exact ⟨n, by simp only [hn]; exact hp⟩

/-- A countable compact cover controls the entire continuum of risks. -/
private theorem weight (ho : IsOpen (massCone P)) (hc : Convex ℝ (massCone P))
    (g : ℕ → Witness Γ) : ∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧
      ∀ x ∈ massCone P, Summable (fun n => w n * risk Γ (g n) x) := by
  let C := massCone P
  have : LocallyCompactSpace C := ho.locallyCompactSpace
  let F (n : ℕ) (x : C) := risk Γ (g n) x.val
  have cf (n : ℕ) : Continuous (F n) := (continuousRisk ho hc (g n)).domRestrict
  choose M hM using fun k n => (isCompact_compactCovering C k).exists_bound_of_continuousOn
    (cf n).continuousOn
  obtain ⟨w, hw, hs⟩ := damp M
  refine ⟨w, hw, fun x hx => ?_⟩
  let u : C := ⟨x, hx⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp (show u ∈ ⋃ k, compactCovering C k by
    rw [iUnion_compactCovering]; exact mem_univ _)
  apply Summable.of_norm_bounded (hs k)
  intro n
  rw [norm_mul, Real.norm_eq_abs (w n), abs_of_pos (hw n)]
  exact mul_le_mul_of_nonneg_left (hM k n u hk) (hw _).le

private theorem sandwich {a b c : ℕ → ℝ} (ha : Summable a) (hc : Summable c)
    (hab : ∀ n, a n ≤ b n) (hbc : ∀ n, b n ≤ c n) : Summable b := by
  have hs : Summable (fun n => b n - a n) := .of_nonneg_of_le
    (fun n => sub_nonneg.mpr (hab n)) (fun n => sub_le_sub (hbc n) le_rfl) (hc.sub ha)
  simpa only [sub_add_cancel] using hs.add ha

/-- The supporting row at an interior point is trapped between two secants. -/
private theorem row (ho : IsOpen (massCone P)) (g : ℕ → Witness Γ) (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) (hs : ∀ x ∈ massCone P, Summable (fun n => w n * risk Γ (g n) x))
    (p : P) (i : Y) : Summable (fun n => w n * ((g n).val (Γ p)).val i) := by
  let x := masses p.val
  let b : Y → ℝ := Pi.single i 1
  have hx : x ∈ massCone P := inCone p
  have h₁ : Continuous (fun t : ℝ => x + t • b) := continuous_const.add (continuous_id.smul continuous_const)
  have h₂ : Continuous (fun t : ℝ => x - t • b) := continuous_const.sub (continuous_id.smul continuous_const)
  obtain ⟨t, ht, ht₁, ht₂⟩ := Filter.Eventually.exists_gt (a := (0:ℝ))
    ((h₁.continuousAt.eventually_mem (ho.mem_nhds (by simpa using hx))).and
      (h₂.continuousAt.eventually_mem (ho.mem_nhds (by simpa using hx))))
  refine sandwich (((hs _ ht₁).sub (hs _ hx)).div_const t)
    (((hs _ hx).sub (hs _ ht₂)).div_const t) (fun n => ?_) (fun n => ?_)
  · have h := below (g n) ht₁ p
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, show x = _ from rfl, atomRisk,
      show b = _ from rfl, single_dotProduct, one_mul, ← truthful] at h
    apply (div_le_iff₀ ht).mpr
    linarith only [mul_le_mul_of_nonneg_left h (hw n).le]
  · have h := below (g n) ht₂ p
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, show x = _ from rfl, atomRisk,
      show b = _ from rfl, single_dotProduct, one_mul, ← truthful] at h
    apply (le_div_iff₀ ht).mpr
    linarith only [mul_le_mul_of_nonneg_left h (hw n).le]

private theorem realize (g : ℕ → Witness Γ) (w : ℕ → ℝ)
    (hs : ∀ p : P, ∀ i : Y, Summable (fun n => w n * ((g n).val (Γ p)).val i)) :
    ∃ G : R → Tests P, ∀ p q : P, HasSum (fun n => w n * expect p ((g n).val (Γ q)))
      (expect p (G (Γ q))) := by
  let L (r : R) (i : Y) := ∑' n, w n * ((g n).val r).val i
  let G (r : R) : Tests P := ⟨L r, measurable_of_finite _, fun _ => Integrable.of_finite⟩
  refine ⟨G, fun p q => ?_⟩
  simp_rw [← atomRisk, dotProduct, Finset.mul_sum, mul_left_comm (w _) (masses _ _)]
  exact hasSum_sum fun i _ => (hs q i).hasSum.mul_left _

end Continuum

/-- **Continuum theorem.** On a relatively open convex family of strictly positive
finite-alphabet laws, individual irreversibility implies simultaneous strictness.
The hypotheses use the ordinary Euclidean topology after removing normalization. -/
theorem open_laws (Γ : P → R) (ho : IsOpen (massCone P)) (hc : Convex ℝ (massCone P)) :
    Elicitable Γ ↔ Irreversible (weakDrift Γ) := by
  refine ⟨Elicitable.irreversible, fun h => ?_⟩
  rcases isEmpty_or_nonempty (Pair Γ) with hempty | hne
  · exact extend_active Γ 0 fun p q ne => isEmptyElim (⟨(p,q), ne⟩ : Pair Γ)
  obtain ⟨g, hp⟩ := Continuum.cover ho hc h
  obtain ⟨w, hw, hs⟩ := Continuum.weight ho hc g
  obtain ⟨G, hG⟩ := Continuum.realize g w (Continuum.row ho g w hw hs)
  exact combine_witnesses Γ (fun n => (g n).val) w G hw (fun n => (g n).property) hp hG

/-- All laws with strictly positive probability at every outcome. -/
def interiorLaws (Y : Type*) [MeasurableSpace Y] : Set (ProbabilityMeasure Y) :=
  {p | ∀ i, 0 < masses p i}

theorem interior_massCone [Nonempty Y] : massCone (interiorLaws Y) = {x | ∀ i, 0 < x i} := by
  ext x
  constructor
  · rintro ⟨p, a, ha, rfl⟩ i
    exact mul_pos ha (p.property i)
  · intro hx
    have ha : 0 < ∑ i, x i := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
    let a := ∑ i, x i
    let y (i : Y) := x i / a
    have hy (i : Y) : 0 < y i := div_pos (hx i) ha
    have sum : ∑ i, ENNReal.ofReal (y i) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hy i).le)]
      simp only [y, ← Finset.sum_div, a, div_self ha.ne', ENNReal.ofReal_one]
    let m := PMF.ofFintype (fun i => ENNReal.ofReal (y i)) sum
    let p : ProbabilityMeasure Y := ⟨m.toMeasure, inferInstance⟩
    have he (i : Y) : masses p i = y i := by
      change (m.toMeasure {i}).toReal = _
      rw [m.toMeasure_apply_singleton _ (measurableSet_singleton _)]
      exact ENNReal.toReal_ofReal (hy i).le
    refine ⟨⟨p, fun i => (hy i).trans_eq (he i).symm⟩, a, ha, ?_⟩
    funext i
    change x i = a * masses p i
    rw [he]
    exact (mul_div_cancel₀ (x i) ha.ne').symm

/-- **Open simplex theorem.** No regularity, cardinality or dimension hypothesis
on reports. No scales or supports in the geometric obstruction. -/
theorem open_simplex [Nonempty Y] (Γ : interiorLaws Y → R) :
    Elicitable Γ ↔ Irreversible (weakDrift Γ) := by
  apply open_laws Γ <;> rw [interior_massCone, show {x : Y → ℝ | ∀ i, 0 < x i} =
    ⋂ i, (fun x : Y → ℝ => x i) ⁻¹' Ioi 0 from by ext; simp]
  · exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)
  · exact convex_iInter fun i => (convex_Ioi (𝕜 := ℝ) (0:ℝ)).linear_preimage
      (LinearMap.proj i : (Y → ℝ) →ₗ[ℝ] ℝ)

end Elicitation
