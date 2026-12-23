import SmoothRates.Moreau

/-! Risk transfer for arbitrary experiments; unbounded report spaces allowed. -/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates

variable {E Y I A : Type*} [Fintype Y]

/-- The value of a conditional problem, used with a proof of finiteness. -/
def bayes (L : Loss Y E) (p : Vector Y) := sInf (range (risk L p))

theorem base_le {L : Loss Y E} {p : Vector Y} (h : FiniteRisk L p) (u : E) :
    bayes L p ≤ risk L p u := csInf_le h (mem_range_self u)

def excess (L : Loss Y E) (p : Vector Y) (u : E) := risk L p u - bayes L p

/-- Conditional domination of one surrogate by another after one rounding map. -/
structure Dominates (L K : Loss Y E) (R : E → E) (α : ℝ) : Prop where
  pos : 0 < α
  finite : ∀ p, (∀ y, 0 ≤ p y) → FiniteRisk L p → FiniteRisk K p
  gap : ∀ p, (∀ y, 0 ≤ p y) → FiniteRisk L p → ∀ u, α * excess L p (R u) ≤ excess K p u

namespace Dominates
variable [Nonempty E] {P : I → Vector Y} {ψ : E → A} {L K : Loss Y E} {R : E → E}
    {α c : ℝ} (h : Dominates L K R α) (hp : ∀ i y, 0 ≤ P i y)
include h hp

/-- The gap function can be target regret, its square, or any other prescribed
penalty for reporting a particular decision at a particular law. -/
theorem transfer {Δ : I → A → ℝ} (ht : Transfer P Δ L ψ c) :
    Transfer P Δ K (ψ ∘ R) (α*c) := by
  refine ⟨mul_pos h.pos ht.pos,fun i => h.finite _ (hp i) (ht.finite i),fun i b hb u => ?_⟩
  have hl : b ≤ bayes K (P i) := by
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨v,rfl⟩; exact hb v
  have hu := mul_le_mul_of_nonneg_left
    (ht.gap i _ (base_le (ht.finite i)) (R u)) h.pos.le
  have hx := h.gap _ (hp i) (ht.finite i) u
  unfold excess at hx
  rw [Function.comp_apply]; linarith

theorem calibration {Γ : I → Set A} (hc : Calibrated P Γ L ψ) :
    Calibrated P Γ K (ψ ∘ R) := by
  intro i
  obtain ⟨hf,v,ε,hε,he⟩ := hc i
  have hh := mul_pos h.pos hε
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := exists_lt_of_csInf_lt (range_nonempty (risk K (P i)))
    (show bayes K (P i) < bayes K (P i) + α*ε/2 by linarith)
  refine ⟨h.finite _ (hp i) hf,z,α*ε/2,by positivity,fun u hu => ?_⟩
  have hx := h.gap _ (hp i) hf u
  unfold excess at hx
  linarith [mul_le_mul_of_nonneg_left (he (R u) hu) h.pos.le,
    mul_le_mul_of_nonneg_left (base_le hf v) h.pos.le]

end Dominates

namespace Polyhedral
variable {J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Finite J] [Nonempty J] (D : J → Panel Y E) {α : ℝ}

theorem finite {M : ℝ} (hM : 0 < M) (p : Vector Y) (hp : ∀ y, 0 ≤ p y)
    (hf : FiniteRisk (Panel.roof D) p) : FiniteRisk (moreau D M) p := by
  obtain ⟨B,_,hB⟩ := bound D
  refine ⟨bayes (Panel.roof D) p - ∑ y, p y * (B^2/(4*M)),?_⟩
  rintro _ ⟨x,rfl⟩
  apply (sub_le_sub_right (base_le hf x) _).trans
  rw [risk,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro y _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (proximity D hM hB y x).1 (hp y)

/-- Arbitrarily close to lossless, simultaneously for every nonnegative law.
This does not assume a target, a link, attainment or a particular rate. -/
theorem smooth (ha : 0 < α) (hb : α < 1) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∃ R : E → E, ∀ M ≥ M₀,
      (∀ y, ConvexOn ℝ univ (moreau D M y) ∧ Smooth (2*M) (moreau D M y)) ∧
      Dominates (Panel.roof D) (moreau D M) R α := by
  obtain ⟨M₀,hp,R,h⟩ := comparison D ha hb
  refine ⟨M₀,hp,R,fun M hm => ?_⟩
  have hM := hp.trans_le hm
  have hw := window D hM
  refine ⟨fun y => ⟨(hw y).convex le_rfl,(hw y).smooth le_rfl hM.le⟩,
    ha,finite D hM,fun p hq hf x => ?_⟩
  have hh (v : E) : bayes (moreau D M) p ≤ risk (moreau D M) p x +
      α * (risk (Panel.roof D) p v - risk (Panel.roof D) p (R x)) := by
    apply (base_le (finite D hM p hq hf) (x + α • (v-R x))).trans
    have hu := Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
      mul_le_mul_of_nonneg_left (h M hm x v y) (hq y))
    simp only [mul_add,mul_left_comm (p _) α,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.mul_sum] at hu
    rw [mul_sub]; exact hu
  have he : (bayes (moreau D M) p - risk (moreau D M) p x +
      α * risk (Panel.roof D) p (R x))/α ≤ bayes (Panel.roof D) p := by
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨v,rfl⟩
    exact (div_le_iff₀' ha).mpr (by linarith [hh v])
  rw [div_le_iff₀' ha] at he
  unfold excess; linarith

end Polyhedral
end SmoothRates
