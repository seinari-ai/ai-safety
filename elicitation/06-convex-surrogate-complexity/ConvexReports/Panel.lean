import ConvexReports.Dual

/-!
# Supporting panels

A panel has one affine function per outcome. The slopes cancel at a specified
law. The constant then lower-bounds risk, with equality in the exact dual.
-/

noncomputable section
open Set Module
open scoped Classical

namespace ConvexReports

variable {Y E : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Splitting the constant of a lower bound on a sum with independent arguments. -/
theorem split_floor {U : Type*} [Nonempty U] (F : Loss Y U) (b : ℝ) (hb : ∀ x : Y → U, b ≤ ∑ y, F y (x y)) :
    ∃ c : Vector Y, b ≤ ∑ y, c y ∧ ∀ y u, c y ≤ F y u := by
  let : Zero U := ⟨Classical.arbitrary U⟩
  have hd (i : Y) : BddBelow (range (F i)) := by
    refine ⟨b - ∑ y ∈ Finset.univ.erase i, F y 0, ?_⟩
    rintro _ ⟨u,rfl⟩
    have h := hb (Pi.single i u)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    have he : (∑ y ∈ Finset.univ.erase i, F y ((Pi.single i u : Y → U) y)) =
        ∑ y ∈ Finset.univ.erase i, F y 0 := by
      exact Finset.sum_congr rfl fun y hy => by
        rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hy).1]
    rw [he, Pi.single_eq_same] at h
    exact sub_le_iff_le_add.mpr h
  let c (y : Y) := sInf (range (F y))
  refine ⟨c, ?_, fun y u => csInf_le (hd y) (mem_range_self u)⟩
  apply le_of_forall_pos_lt_add
  intro ε hε
  let δ := ε / (Fintype.card Y + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have choice (y : Y) : ∃ u, F y u < c y + δ := by
    obtain ⟨_, ⟨u,rfl⟩, hu⟩ := exists_lt_of_csInf_lt (range_nonempty (F y))
      (show c y < c y + δ by linarith)
    exact ⟨u, hu⟩
  choose x hx using choice
  have hcard : Fintype.card Y * δ < ε := by
    have he : (Fintype.card Y + 1 : ℝ) * δ = ε := mul_div_cancel₀ _ (by positivity)
    linarith
  refine (hb x).trans_lt ((Finset.sum_le_sum (s := Finset.univ)
    (fun y _ => (hx y).le)).trans_lt ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact add_lt_add_right hcard _

structure Panel (Y E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  slope : Y → Dual ℝ E
  offset : Vector Y

namespace Panel

variable (D : Panel Y E)

def eval (y : Y) (u : E) := D.offset y + D.slope y u

def price : Vector Y →ₗ[ℝ] Dual ℝ E :=
  ∑ y, (LinearMap.proj y : Vector Y →ₗ[ℝ] ℝ).smulRight (D.slope y)

def value (p : Vector Y) := ∑ y, p y * D.offset y

def Under (L : Loss Y E) : Prop := ∀ y u, D.eval y u ≤ L y u

theorem price_eval (p : Vector Y) (u : E) : D.price p u = ∑ y, p y * D.slope y u := by
  simp [price, LinearMap.sum_apply]

theorem risk_eval (p : Vector Y) (u : E) :
    risk D.eval p u = D.value p + D.price p u := by
  simp [risk, eval, value, D.price_eval, mul_add, Finset.sum_add_distrib]

theorem lower {L : Loss Y E} (h : D.Under L) {p : Vector Y} (hp : ∀ y, 0 ≤ p y)
    (hz : D.price p = 0) (u : E) : D.value p ≤ risk L p u := by
  calc
    _ = risk D.eval p u := by rw [D.risk_eval, hz]; simp
    _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y u) (hp y)

omit [Fintype Y] in
theorem eval_mix (y : Y) (x z : E) (a b : ℝ) (hab : a + b = 1) :
    D.eval y (a • x + b • z) = a * D.eval y x + b * D.eval y z := by
  simp only [eval, map_add, map_smul, smul_eq_mul]
  linarith [congrArg (fun t => t * D.offset y) hab]

end Panel

variable [FiniteDimensional ℝ E]

theorem outcome_support {F : E → ℝ} (hf : ConvexOn ℝ univ F) (u : E) :
    ∃ (g : Dual ℝ E) (c : ℝ), (∀ v, c + g v ≤ F v) ∧ c + g u = F u := by
  let H := fun x => F (x + u)
  have hH : ConvexOn ℝ univ H := by
    refine ⟨convex_univ, fun x _ z _ a b ha hb hab => ?_⟩
    have he : a • (x + u) + b • (z + u) = a • x + b • z + u := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    unfold H
    rw [← he]
    exact hf.2 (mem_univ (x + u)) (mem_univ (z + u)) ha hb hab
  obtain ⟨g,_,hg⟩ := affine_floor hH (0 : E →ₗ[ℝ] E) (F u) (by simp [H])
  refine ⟨g, F u - g u, fun v => ?_, by ring⟩
  have h := hg (v - u)
  simp only [H, map_sub, sub_add_cancel] at h
  linarith

/-- Exact affine duality with arbitrary zero masses. In particular `b` can be the
infimum even if the optimizing reports escape to infinity. -/
theorem support {L : Loss Y E} (hL : ConvexLoss L) {p : Vector Y}
    (hp : ∀ y, 0 ≤ p y) (b : ℝ) (hb : ∀ u, b ≤ risk L p u) :
    ∃ D : Panel Y E, D.Under L ∧ D.price p = 0 ∧ b ≤ D.value p := by
  obtain ⟨g,hg,h⟩ := diagonal_support hL hp b hb
  obtain ⟨c,hc,he⟩ := split_floor (fun y u => p y * L y u - g y u) b h
  have part (y : Y) : ∃ (k : Dual ℝ E) (t : ℝ),
      (∀ u, t + k u ≤ L y u) ∧ (∀ u, p y * k u = g y u) ∧ c y ≤ p y * t := by
    by_cases hy : p y = 0
    · obtain ⟨k,t,hk,_⟩ := outcome_support (hL y) 0
      have h0 : c y ≤ 0 := by simpa [hy] using he y 0
      refine ⟨k,t,hk, fun u => ?_, by simpa [hy]⟩
      simp only [hy, zero_mul]
      by_contra hn
      have hn' : g y u ≠ 0 := Ne.symm hn
      have hu := he y (((1 - c y) / g y u) • u)
      rw [hy, zero_mul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn'] at hu
      linarith
    have py := lt_of_le_of_ne (hp y) (Ne.symm hy)
    refine ⟨(p y)⁻¹ • g y, c y / p y, fun u => ?_, fun u => ?_,
      (mul_div_cancel₀ _ hy).ge⟩
    · simp only [LinearMap.smul_apply, smul_eq_mul, ← div_eq_inv_mul, ← add_div]
      apply (div_le_iff₀ py).mpr
      linarith [he y u]
    · simp [mul_inv_cancel_left₀ hy]
  choose k t hu hk ht using part
  refine ⟨⟨k,t⟩, hu, ?_, hc.trans (Finset.sum_le_sum (fun y _ => ht y))⟩
  ext u
  rw [Panel.price_eval]
  change (∑ y, p y * k y u) = 0
  simp_rw [hk]
  rw [← LinearMap.sum_apply, hg]
  rfl

end ConvexReports
