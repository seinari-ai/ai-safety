import Universal.Classify
import Universal.Series
import Simplex

/-! # The three-way classification on four-outcome probability laws
The whole compact convex family is strictly inside the four-outcome simplex.
All rows are arbitrary finite real losses on the four outcomes.
-/
noncomputable section
open Set MeasureTheory Elicitation TopologicalSpace
open scoped Classical
namespace Universal.Four
open Cylinder

abbrev Law := ProbabilityMeasure (Fin 4)

def decode (p : Law) : E := ![Twist.coord p 0,Twist.coord p 1,Twist.coord p 2]

def laws := decode ⁻¹' body

theorem onto {z} (hz : z ∈ body) : ∃ p : laws, decode p.val = z := by
  have bound {x : ℝ} (h : x ∈ Sites.UnitSeg) : |x| ≤ 1 := (abs_of_nonneg h.1).le.trans h.2
  obtain ⟨p,hx,hy,ht⟩ := Twist.in_simplex ((bound hz.1).trans (by norm_num)) (bound hz.2.1)
    (bound hz.2.2.1)
  have h : decode p = z := by
    funext i; fin_cases i
    · exact hx
    · exact hy
    · exact ht
  exact ⟨⟨p,show decode p ∈ body from h.symm ▸ hz⟩,h⟩

private def X (i : Fin 3) : Row E := AffineMap.proj i
private def C (c : ℝ) : Row E := AffineMap.const ℝ E c

def weights : E →ᵃ[ℝ] Fin 4 → ℝ := AffineMap.pi
  ![(1/20 : ℝ) • (X 0 + C 5), (1/20 : ℝ) • (X 1 + C 5), (1/20 : ℝ) • (X 2 + C 5),
    (1/20 : ℝ) • (C 5 - X 0 - X 1 - X 2)]

theorem weight_eq (p : Law) : weights (decode p) = masses p := by
  funext i
  fin_cases i
  · change (1/20 : ℝ) * (Twist.coord p 0 + 5) = p.toMeasure.real {0}
    unfold Twist.coord; ring
  · change (1/20 : ℝ) * (Twist.coord p 1 + 5) = p.toMeasure.real {1}
    unfold Twist.coord; ring
  · change (1/20 : ℝ) * (Twist.coord p 2 + 5) = p.toMeasure.real {2}
    unfold Twist.coord; ring
  · change (1/20 : ℝ) * (5 - Twist.coord p 0 - Twist.coord p 1 - Twist.coord p 2) = p.toMeasure.real {3}
    unfold Twist.coord; linarith [Twist.mass p]

theorem inside : laws ⊆ interiorLaws (Fin 4) := by
  intro p hp i
  rw [← weight_eq]
  have h : decode p ∈ body := hp
  generalize decode p = z at h ⊢
  fin_cases i
  · change 0 < (1/20 : ℝ) * (z 0 + 5); linarith [h.1.1]
  · change 0 < (1/20 : ℝ) * (z 1 + 5); linarith [h.2.1.1]
  · change 0 < (1/20 : ℝ) * (z 2 + 5); linarith [h.2.2.1.1]
  · change 0 < (1/20 : ℝ) * (5 - z 0 - z 1 - z 2); linarith [h.1.2,h.2.1.2,h.2.2.1.2]

theorem mass_image : masses '' laws = weights '' body := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩; exact ⟨_,hp,weight_eq p⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨p,hp⟩ := onto hz
    exact ⟨p.val,p.property,by rw [← hp,weight_eq]⟩

theorem shape : Convex ℝ (masses '' laws) ∧ IsCompact (masses '' laws) := by
  rw [mass_image]
  exact ⟨Cylinder.convex.affine_image weights,Cylinder.compact.image weights.continuous_of_finiteDimensional⟩

private def stat (i : Fin 3) : Tests laws :=
  ⟨fun j => (if j = i.castSucc then 20 else 0) - 5, measurable_of_finite _, fun _ => Integrable.of_finite⟩

private theorem stat_mean (p : laws) : (fun i => expect p (stat i)) = decode p.val := by
  funext i
  change (∫ j, ((if j = i.castSucc then 20 else 0) - (5:ℝ)) ∂p.val.toMeasure) = _
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,← Finset.sum_mul,sum_measureReal_singleton,
    Finset.coe_univ,probReal_univ,one_mul]
  rw [mul_comm]
  fin_cases i <;> rfl

def chart : Chart laws E where
  x p := decode p.val
  read := by
    intro g
    let F : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := ∑ i, g.val i • LinearMap.proj i
    refine ⟨F.toAffineMap.comp weights,fun p => ?_⟩
    change F (weights (decode p.val)) = ∫ j, g.val j ∂p.val.toMeasure
    rw [weight_eq,integral_fintype Integrable.of_finite]
    simp only [F,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,masses]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  realize := by
    intro a
    obtain ⟨g,hg⟩ := realize_moments stat a
    exact ⟨g,fun p => (hg p).trans (congrArg a (stat_mean p))⟩

def property (S : Set I) (p : laws) := mark S (decode p.val)

theorem irreversible (S : Set I) : Irreversible (weakDrift (property S)) := by
  rw [chart.cancellation_iff]
  intro p q ne
  obtain ⟨f,hf,ht⟩ := local_price S ⟨_,p.property⟩ ⟨_,q.property⟩ ne
  exact ⟨f,fun a b => hf ⟨_,a.property⟩ ⟨_,b.property⟩,ht⟩

theorem restrictions (S : Set I) : AllCountable (property S) :=
  allCountable_of_irreversible (irreversible S)

theorem elicit_iff (S : Set I) : Elicitable (property S) ↔ IsSigmaCompact S ∧ IsSigmaCompact Sᶜ := by
  rw [chart.elicitable_iff,← strict_iff]
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f,fun p hp q hq => ?_⟩
    obtain ⟨a,rfl⟩ := onto hp
    obtain ⟨b,rfl⟩ := onto hq
    exact hf a b
  · rintro ⟨f,hf⟩; exact ⟨f,fun p q => hf _ p.property _ q.property⟩

theorem cover_iff (S : Set I) : (∃ g : ℕ → Witness (property S), Covers g) ↔ IsSigmaCompact S := by
  rw [← sequence_iff]
  constructor
  · rintro ⟨g,hg⟩
    choose f hf using fun n r => chart.read ((g n).val r)
    refine ⟨fun n r => -f n r,fun n p hp q hq => ?_,fun p hp q hq ne => ?_⟩
    · obtain ⟨a,rfl⟩ := onto hp
      obtain ⟨b,rfl⟩ := onto hq
      apply neg_le_neg
      change f n (property S a) (chart.x a) ≤ f n (property S b) (chart.x a)
      rw [hf,hf]
      exact weak_expect (g n).property a b
    · obtain ⟨a,rfl⟩ := onto hp
      obtain ⟨b,rfl⟩ := onto hq
      obtain ⟨n,hn⟩ := hg ⟨(a,b),ne⟩
      refine ⟨n,neg_lt_neg ?_⟩
      change f n (property S a) (chart.x a) < f n (property S b) (chart.x a)
      rw [hf,hf]
      exact sub_pos.mp hn
  · rintro ⟨f,hw,hs⟩
    choose g hg using fun n r => chart.realize (-f n r)
    have h (n : ℕ) (e : Pair (property S)) : 0 ≤ weakDrift (property S) e (g n) := by
      rw [weakDrift,sub_nonneg,hg,hg]
      exact neg_le_neg (hw n _ e.val.1.property _ e.val.2.property)
    refine ⟨fun n => ⟨g n,h n⟩,fun e => ?_⟩
    obtain ⟨n,hn⟩ := hs _ e.val.1.property _ e.val.2.property e.property
    refine ⟨n,?_⟩
    change 0 < weakDrift (property S) e (g n)
    rw [weakDrift,sub_pos,hg,hg]
    exact neg_lt_neg hn

/-- Two Borel choices of split set isolate the two failures. -/
theorem no_cover : Irreversible (weakDrift (property dustᶜ)) ∧ AllCountable (property dustᶜ) ∧
    ¬ ∃ g : ℕ → Witness (property dustᶜ), Covers g :=
  ⟨irreversible _,restrictions _,fun h => dust_compl ((cover_iff _).mp h)⟩

theorem no_sum : Irreversible (weakDrift (property dust)) ∧ AllCountable (property dust) ∧
    (∃ g : ℕ → Witness (property dust), Covers g) ∧ ¬ Elicitable (property dust) :=
  ⟨irreversible _,restrictions _,(cover_iff _).mpr dust_sigma,fun h => dust_compl ((elicit_iff _).mp h).2⟩

end Universal.Four
