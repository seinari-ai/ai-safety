import ConvexReports.Panel

/-!
# Infeasible strict sublevels have a separating mixture

The losses can have unbounded sets of near minimizers. The separation happens
in the space of conditional risks, not in report space.
-/

noncomputable section
open Set Module
open scoped Classical
namespace ConvexReports

variable {K Y E : Type*} [Fintype K] [Fintype Y]

/-- Nonzero nonnegative weights. Their common scale plays no role. -/
structure Weights (K : Type*) where
  w : K → ℝ
  nonneg : ∀ i, 0 ≤ w i
  pos : ∃ i, 0 < w i

namespace Weights
variable (m : Weights K)

def mix (P : K → Vector Y) : Vector Y := ∑ i, m.w i • P i

omit [Fintype Y] in
theorem mix_nonneg {P : K → Vector Y} (hp : ∀ i y, 0 ≤ P i y) (y : Y) :
    0 ≤ m.mix P y := by
  rw [mix, Finset.sum_apply]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (m.nonneg i) (hp i y))

theorem risk_mix (P : K → Vector Y) (L : Loss Y E) (u : E) :
    risk L (m.mix P) u = ∑ i, m.w i * risk L (P i) u := by
  simp only [risk, mix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, mul_assoc, Finset.mul_sum]
  exact Finset.sum_comm

theorem strict {a b : K → ℝ} (h : ∀ i, a i < b i) :
    ∑ i, m.w i * a i < ∑ i, m.w i * b i := by
  obtain ⟨i,hi⟩ := m.pos
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (m.nonneg j))
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (h i) hi⟩

end Weights

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A strict convex system is infeasible iff one nonnegative combination
certifies infeasibility. The `←` direction follows from `Weights.strict`. -/
theorem separating_mixture {F : K → E → ℝ} (hf : ∀ i, ConvexOn ℝ univ (F i))
    (b : Vector K) (h : ∀ u, ¬∀ i, F i u < b i) :
    ∃ m : Weights K, ∀ u, ∑ i, m.w i * b i ≤ ∑ i, m.w i * F i u := by
  let U : Set (Vector K) := {z | ∃ u, ∀ i, F i u < z i}
  have ho : IsOpen U := by
    unfold U
    rw [ofPred_exists]
    refine isOpen_iUnion fun u => ?_
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hc : Convex ℝ U := by
    rintro x ⟨u,hu⟩ z ⟨v,hv⟩ a c ha hc hac
    refine ⟨a • u + c • v, fun i => ?_⟩
    exact ((hf i).convex_strict_epigraph (x := (u,x i)) ⟨mem_univ _,hu i⟩
      (y := (v,z i)) ⟨mem_univ _,hv i⟩ ha hc hac).2
  obtain ⟨φ,sep⟩ := geometric_hahn_banach_point_open hc ho
    (show b ∉ U from fun ⟨u,hu⟩ => h u hu)
  let e (i : K) : Vector K := Pi.single i 1
  let w (i : K) := φ (e i)
  have eval (z : Vector K) : φ z = ∑ i, w i * z i := by
    have hs : (∑ i, z i • e i) = z := by
      simp only [e, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
    conv => lhs; rw [← hs]
    simp only [map_sum, map_smul, smul_eq_mul, w, mul_comm]
  let z : Vector K := fun i => F i 0 + 1
  have hz (i : K) : F i 0 < z i := lt_add_one _
  have hsep := sep z ⟨0,hz⟩
  have nonneg (i : K) : 0 ≤ w i := by
    by_contra! hw
    let t := (φ b - φ z) / w i
    have ht : 0 < t := div_pos_of_neg_of_neg (sub_neg.mpr hsep) hw
    have hs := sep (z + t • e i) ⟨0, fun j => (hz j).trans_le <| le_add_of_nonneg_right
      (show 0 ≤ t * e i j from mul_nonneg ht.le (by simp [e, Pi.single_apply]; split <;> simp))⟩
    rw [map_add, map_smul, smul_eq_mul] at hs
    change φ b < φ z + (φ b - φ z) / w i * w i at hs
    rw [div_mul_cancel₀ _ hw.ne] at hs
    linarith
  have pos : ∃ i, 0 < w i := by
    by_contra! hn
    have h0 (i : K) := le_antisymm (hn i) (nonneg i)
    simp [eval z, eval b, h0] at hsep
  have h1 : 0 < φ 1 := by
    rw [eval]
    simp only [Pi.one_apply, mul_one]
    obtain ⟨i,hi⟩ := pos
    exact Finset.sum_pos' (fun j _ => nonneg j) ⟨i, Finset.mem_univ _,hi⟩
  refine ⟨⟨w,nonneg,pos⟩, fun u => ?_⟩
  let x : Vector K := fun i => F i u
  change (∑ i, w i * b i) ≤ ∑ i, w i * x i
  rw [← eval, ← eval]
  by_contra! hx
  let t := (φ b - φ x) / φ 1
  have ht : 0 < t := div_pos (sub_pos.mpr hx) h1
  have hs := sep (x + t • (1 : Vector K)) ⟨u, fun i => by simp [x, ht]⟩
  rw [map_add, map_smul, smul_eq_mul, show t * φ 1 = _ from div_mul_cancel₀ _ h1.ne'] at hs
  linarith

theorem risk_convex {L : Loss Y E} (hL : ConvexLoss L) {p : Vector Y}
    (hp : ∀ y, 0 ≤ p y) : ConvexOn ℝ univ (risk L p) := by
  let D : E →ₗ[ℝ] (Y → E) := LinearMap.pi fun _ => LinearMap.id
  exact (split_convex hL hp).comp_linearMap D

/-- A certificate for one forbidden group: a mixture and a single panel whose
weighted slopes vanish, and whose intercept beats the combined thresholds. -/
structure Barrier (P : K → Vector Y) (b : Vector K) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  m : Weights K
  plane : Panel Y E
  balance : plane.price (m.mix P) = 0
  bound : (∑ i, m.w i * b i) ≤ plane.value (m.mix P)

variable {P : K → Vector Y} {b : Vector K} {L : Loss Y E}

theorem Barrier.excludes (D : Barrier P b E) (hp : ∀ i y, 0 ≤ P i y)
    (h : D.plane.Under L) (u : E) : ¬∀ i, risk L (P i) u < b i := by
  intro hbad
  have hu := D.bound.trans (D.plane.lower h (D.m.mix_nonneg hp) D.balance u)
  rw [D.m.risk_mix] at hu
  exact (D.m.strict hbad).not_ge hu

variable [FiniteDimensional ℝ E]

theorem barrier_iff (hp : ∀ i y, 0 ≤ P i y) (hL : ConvexLoss L) :
    (∀ u, ¬∀ i, risk L (P i) u < b i) ↔ ∃ D : Barrier P b E, D.plane.Under L := by
  refine ⟨fun h => ?_, fun ⟨D,hD⟩ => D.excludes hp hD⟩
  obtain ⟨m,hm⟩ := separating_mixture (fun i => risk_convex hL (hp i)) b h
  obtain ⟨D,hD,hp',hb⟩ := support hL (m.mix_nonneg hp) (∑ i, m.w i * b i)
    (fun u => by rw [m.risk_mix]; exact hm u)
  exact ⟨⟨m, D, hp', hb⟩, hD⟩

end ConvexReports
