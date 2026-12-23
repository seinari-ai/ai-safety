import TargetReports.Real

/-! # Full-space loss with a learned upper bound

The expected cost of a fixed report bounds the minimum from above, even
when the laws have no common support or moment bound. Estimate that cost
from one more coordinate using a linear observation term. -/

noncomputable section
open Set MeasureTheory Module
namespace ConvexReports.Targets.Baseline
open Observation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Space (E : Type*) := (E × ℝ) × ℝ

def read (z : Space E) : ℝ := z.2 - z.1.2

def score (F : E × ℝ → ℝ) (z : Space E) : ℝ :=
  2 * (F z.1 + (z.1.2^2+z.2^2)/2 - (z.1.2+z.2) * (F (0,1)+1))

theorem convex {F : E × ℝ → ℝ} (hf : ConvexOn ℝ univ F) : ConvexOn ℝ univ (score F) := by
  refine ⟨convex_univ,fun u _ v _ a b ha hb hab => ?_⟩
  have hc : F (a • u.1 + b • v.1) ≤ a * F u.1 + b * F v.1 :=
    hf.2 (mem_univ _) (mem_univ _) ha hb hab
  have hq (x y : ℝ) : (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
    have he : a*x^2+b*y^2-(a*x+b*y)^2 = a*b*(x-y)^2 := by
      rw [show b=1-a by linarith]; ring
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
  simp only [score,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith [hq u.1.2 v.1.2,hq u.2 v.2]

/-- An arbitrary finite convex extension of a perspective suffices. -/
theorem regret {F : E × ℝ → ℝ} (hf : Scale.Extension F) {q : E}
    (hq : ∀ x, F (q,1) ≤ F (x,1)) : ∃ u : Space E, ∀ z,
    (read z - F (q,1))^2/2 ≤ score F z - score F u := by
  let B := F (0,1)+1
  let g := F (q,1)
  let t := B-g
  have ht : 0 < t := sub_pos.mpr ((hq 0).trans_lt (lt_add_one _))
  have he : F (t • q,t) = t*g := hf.scales q t ht
  refine ⟨((t • q,t),B),fun z => ?_⟩
  simp only [read,score,he]
  have hl : z.1.2*g ≤ F z.1 := Scale.floor hf hq _
  change (z.2-z.1.2-g)^2/2 ≤ 2*(F z.1+(z.1.2^2+z.2^2)/2-(z.1.2+z.2)*B) -
    2*(t*g+(t^2+B^2)/2-(t+B)*B)
  unfold t
  linarith [sq_nonneg ((z.1.2-(B-g))+(z.2-B))]

variable {J : Type*} [Fintype J] (s : Spectrum J) {μ : Measure ℝ} [IsProbabilityMeasure μ]

def loss (y : ℝ) : Space (Vector J) → ℝ := score (s.cost y)

theorem integrable (hi : Integrable (fun y => y) μ) (z : Space (Vector J)) :
    Integrable (fun y => loss s y z) μ :=
  (((s.integrable hi z.1).add (integrable_const _)).sub
    (((s.integrable hi (0,1)).add (integrable_const 1)).const_mul _)).const_mul _

theorem integral (hi : Integrable (fun y => y) μ) (z : Space (Vector J)) :
    (∫ y, loss s y z ∂μ) = score (s.base μ) z := by
  unfold loss score
  have h₁ : Integrable (fun y => s.cost y z.1 + (z.1.2^2+z.2^2)/2) μ :=
    (s.integrable hi z.1).add (integrable_const _)
  have h₂ : Integrable (fun y => (z.1.2+z.2) * (s.cost y (0,1)+1)) μ :=
    ((s.integrable hi (0,1)).add (integrable_const 1)).const_mul _
  rw [integral_const_mul,integral_sub h₁ h₂,
    integral_add (s.integrable hi z.1) (integrable_const _),integral_const_mul,
    integral_add (s.integrable hi (0,1)) (integrable_const _),s.integral hi,s.integral hi]
  simp

theorem full : Fits allLaws s.value (univ : Set (Space (Vector J))) := by
  refine transfer (L := loss s) ⟨⟨univ_nonempty,convex_univ,fun y => convex (s.convex y)⟩,?_⟩
    (fun z => read z.val) id s.value (fun _ _ => ⟨continuousAt_id,rfl⟩) ?_
  · intro μ hm z _
    let _ := hm.1
    exact integrable s hm.2 z
  intro μ hm
  let _ := hm.1
  obtain ⟨q,he,hq⟩ := s.minimum hm.2
  obtain ⟨u,hu⟩ := regret (s.extension hm.2) hq
  refine ⟨⟨u,mem_univ _⟩,fun z => ?_⟩
  unfold riskAt
  rw [integral s hm.2,integral s hm.2,← he]
  exact hu z.val

theorem dim : finrank ℝ (Space (Vector J)) = Fintype.card J + 2 := by
  simp [Space,finrank_prod,add_assoc]

theorem three {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    Fits allLaws (Shortfall.cvar a) (univ : Set (Space (Vector (Fin 1)))) ∧
      finrank ℝ (Space (Vector (Fin 1))) = 3 := by
  refine ⟨?_,by simp⟩
  simpa only [show (singleton a ha hb).value = Shortfall.cvar a from funext (singleton_eq ha hb)]
    using full (singleton a ha hb)

end ConvexReports.Targets.Baseline
