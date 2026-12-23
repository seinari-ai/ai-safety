import SmoothRates.Strict

/-!
# Finite experiments collapse the hierarchy

Here "finite" means finitely many laws. Strong convexity can be added with a
single small coefficient since there are finitely many witness reports.
-/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates
variable {E Y I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype Y] [Fintype I] [Nonempty I]
  {P : I → Vector Y} {Γ : I → Set A}

/-- An arbitrarily shaped finite promise, with an arbitrary decision set. -/
theorem finite_iff (hp : ∀ i y, 0 ≤ P i y) : CalibratesVia P Γ E ↔
    ∃ (L : Loss Y E) (φ : E → A) (m M : ℝ), 0 < m ∧
      (∀ y, StrongConvexOn univ m (L y) ∧ Smooth M (L y)) ∧ Calibrated P Γ L φ := by
  constructor
  · intro h
    obtain ⟨D,ψ,_,hd,_⟩ := finite_polyhedral hp h
    obtain ⟨M,hM,R,hR⟩ := Polyhedral.smooth D.panels (α := 1/2) (by norm_num) (by norm_num)
    let K := Polyhedral.moreau D.panels M
    obtain ⟨_,hh⟩ := hR M le_rfl
    have hc := hh.calibration hp hd
    choose v ε hε hv using fun i => (hc i).2
    let a (i : I) (x : E) := ∑ y, P i y * ‖x‖^2
    have hn (i : I) (x : E) : 0 ≤ a i x :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hp _ _) (sq_nonneg _)
    obtain ⟨m,hm,h⟩ := (finite_range (fun i => ε i / (a i (v i)+1))).isCompact.exists_forall_le'
      continuous_id.continuousOn (a := (0 : ℝ)) (by
        rintro _ ⟨i,rfl⟩; exact div_pos (hε _) (by linarith [hn i (v i)]))
    let L (y : Y) (x : E) := K y x + m*‖x‖^2
    have he (i : I) (x : E) : risk L (P i) x = risk K (P i) x + m * a i x := by
      simp only [risk,L,a,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm m]
    refine ⟨L,ψ ∘ R,2*m,2*(M+m),by positivity,fun y => ?_,fun i => ?_⟩
    · have hw := (Polyhedral.window D.panels hM y).shift m
      rw [zero_add] at hw
      exact (window_iff hm.le (by positivity)).mp hw
    have hl (x : E) : risk K (P i) x ≤ risk L (P i) x := by
      rw [he]; exact le_add_of_nonneg_right (mul_nonneg hm.le (hn i x))
    refine ⟨⟨_,forall_mem_range.mpr fun u => (base_le (hc i).1 u).trans (hl u)⟩,v i,m,hm,fun u hu => ?_⟩
    have hj : m ≤ ε i / (a i (v i)+1) := h _ (mem_range_self i)
    rw [le_div_iff₀ (by linarith [hn i (v i)])] at hj
    rw [he]; linarith [hv i u hu,hl u]
  · rintro ⟨L,φ,m,_,hm,h,hc⟩
    exact ⟨L,φ,fun y => ((h y).1.strictConvexOn hm).convexOn,hc⟩

omit [Nonempty I] in
/-- On a finite experiment calibration controls every finite decision penalty
vanishing on correct actions, with one positive coefficient. -/
theorem finite_transfer [Finite A] {U : Type*} {L : Loss Y U} {φ : U → A}
    (hc : Calibrated P Γ L φ) (Δ : I → A → ℝ) (hz : ∀ i a, a ∈ Γ i → Δ i a = 0) :
    ∃ c, Transfer P Δ L φ c := by
  choose v ε hε hv using fun i => (hc i).2
  obtain ⟨c,hc',h⟩ := (finite_range (fun z : I × A => ε z.1 / (|Δ z.1 z.2|+1))).isCompact.exists_forall_le'
    continuous_id.continuousOn (a := (0 : ℝ)) (by
      rintro _ ⟨⟨i,a⟩,rfl⟩; exact div_pos (hε _) (by positivity))
  refine ⟨c,hc',fun i => (hc i).1,fun i b hb u => ?_⟩
  by_cases he : φ u ∈ Γ i
  · rw [hz i _ he,mul_zero,add_zero]; exact hb u
  have he' : c ≤ ε i / (|Δ i (φ u)|+1) := h _ (mem_range_self (i,φ u))
  rw [le_div_iff₀ (by positivity)] at he'
  linarith [hb (v i),hv i u he,mul_le_mul_of_nonneg_left (le_abs_self (Δ i (φ u))) hc'.le]

end SmoothRates
