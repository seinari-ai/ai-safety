import ConvexReports.Rewards
import ConvexReports.Reject

/-!
# Three quantitative facts for the neural experiments

Below dimension r, even consistently attaining strictly better than
half the available utility spread is impossible on a rich family of
r-dimensional rays. The calibration statement needs neither attainment
nor continuity of the link. We also check the endpoint reduction of
Probe and the margin guarantee for the equal-amplitude class sketch.
-/

noncomputable section
open Set Module
open scoped Classical
namespace ConvexReports.Empirical

variable {Y I A E V : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℝ V]
  {P : I → Vector Y} {p : Vector Y} {T : V →ₗ[ℝ] Vector Y}
  {R : A → Vector Y →ₗ[ℝ] ℝ}

/-- Strictly above the midrange. The experiment omits complete ties. -/
def above (R : A → Vector Y →ₗ[ℝ] ℝ) (p : Vector Y) : Set A :=
  {a | ∃ w, ∀ b, R b p + R w p < 2 * R a p}

omit [Fintype Y] in
theorem half_iff {hi lo a : A} (hhi : ∀ i, R i p ≤ R hi p) (hlo : ∀ i, R lo p ≤ R i p) :
    a ∈ above R p ↔ R hi p - R a p < (R hi p - R lo p) / 2 := by
  constructor
  · rintro ⟨w, hw⟩; linarith [hw hi, hlo w]
  · exact fun h => ⟨lo, fun b => by linarith [hhi b]⟩

omit [Fintype Y] in
theorem opposite (he : Rewards.tied R p) (x : Vector Y) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Disjoint (above R (p + t • x)) (above R (p - s • x)) := by
  rw [disjoint_left]
  rintro a ⟨b, hb⟩ ⟨c, hc⟩
  have h := hb c
  have k := hc b
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at h k
  have h₁ : R c x + R b x < 2 * R a x := by
    by_contra! bad
    linarith [he c a, he b a, mul_le_mul_of_nonneg_left bad ht.le]
  have h₂ : 2 * R a x < R c x + R b x := by
    by_contra! bad
    linarith [he c a, he b a, mul_le_mul_of_nonneg_left bad hs.le]
  exact h₁.not_ge h₂.le

/-- Every low-dimensional convex surrogate has one law with arbitrarily good
reports losing at least half the target range. The reference report v and
tolerance can be chosen after the bad law is fixed.
Non-vacuity holds whenever `P` omits complete ties (`∀ i, ¬Rewards.tied R (P i)`,
which follows along all rays whenever `∀ x ≠ 0, ¬Rewards.tied R (T x)`):
at a tied law `above R (P i)` is empty, whereas `half_failure_nonvacuous` makes
the strictly positive utility spread and half-spread regret bound explicit. -/
theorem half_failure (hp : ∀ y, 0 < p y) (hP : ∀ i y, 0 < P i y)
    (he : Rewards.tied R p)
    (rays : ∀ x : V, x ≠ 0 → ∃ i j : I, ∃ t s : ℝ, 0 < t ∧ 0 < s ∧
       P i = p + t • T x ∧ P j = p - s • T x)
    (hd : finrank ℝ E < finrank ℝ V)
    {S : Set E} {L : Loss Y E} (hl : Domain.Sections S L) (ψ : S → A)
    (hf : ∀ i, FiniteRisk (Domain.within S L) (P i)) :
    ∃ i, ∀ v : S, ∀ ε : ℝ, 0 < ε → ∃ u : S, ψ u ∉ above R (P i) ∧
      risk (Domain.within S L) (P i) u < risk (Domain.within S L) (P i) v + ε := by
  have hr : Radial P (fun i => above R (P i)) p T := by
    refine ⟨hp, hP, fun x hx => ?_⟩
    obtain ⟨i,j,t,s,ht,hs,hi,hj⟩ := rays x hx
    exact ⟨i,j,t,s,ht,hs,hi,hj,by rw [hi,hj]; exact opposite he _ ht hs⟩
  by_contra! h
  apply hd.not_ge
  apply hr.rank
  refine ⟨S, L, ψ, hl, Or.inr (fun i => ?_)⟩
  obtain ⟨v, ε, hε, hv⟩ := h i
  exact ⟨hf i, v, ε, hε, hv⟩

/-- Explicit non-degenerate form of `half_failure`: over a finite nonempty action
set when no law in `P` is completely tied (e.g., when `T` maps every nonzero ray
outside the reward-difference kernel), the failing law has strictly positive
utility spread and reports arbitrarily near the surrogate infimum incur regret at
least half that spread. -/
theorem half_failure_nonvacuous [Fintype A] [Nonempty A]
    (hp : ∀ y, 0 < p y) (hP : ∀ i y, 0 < P i y)
    (he : Rewards.tied R p) (hnt : ∀ i, ¬Rewards.tied R (P i))
    (rays : ∀ x : V, x ≠ 0 → ∃ i j : I, ∃ t s : ℝ, 0 < t ∧ 0 < s ∧
       P i = p + t • T x ∧ P j = p - s • T x)
    (hd : finrank ℝ E < finrank ℝ V)
    {S : Set E} {L : Loss Y E} (hl : Domain.Sections S L) (ψ : S → A)
    (hf : ∀ i, FiniteRisk (Domain.within S L) (P i)) :
    ∃ i hi lo, 0 < R hi (P i) - R lo (P i) ∧
      (∀ a, R a (P i) ≤ R hi (P i)) ∧ (∀ a, R lo (P i) ≤ R a (P i)) ∧
      ∀ v : S, ∀ ε : ℝ, 0 < ε → ∃ u : S,
        (R hi (P i) - R lo (P i)) / 2 ≤ R hi (P i) - R (ψ u) (P i) ∧
        risk (Domain.within S L) (P i) u < risk (Domain.within S L) (P i) v + ε := by
  obtain ⟨i, hi_fail⟩ := half_failure hp hP he rays hd hl ψ hf
  obtain ⟨hi, _, hhi⟩ := Finset.univ.exists_max_image (fun a => R a (P i)) Finset.univ_nonempty
  obtain ⟨lo, _, hlo⟩ := Finset.univ.exists_min_image (fun a => R a (P i)) Finset.univ_nonempty
  have hhi' : ∀ a, R a (P i) ≤ R hi (P i) := fun a => hhi a (Finset.mem_univ a)
  have hlo' : ∀ a, R lo (P i) ≤ R a (P i) := fun a => hlo a (Finset.mem_univ a)
  have hspread : 0 < R hi (P i) - R lo (P i) := by
    by_contra! hle
    apply hnt i
    intro a b
    linarith [hhi' a, hlo' a, hhi' b, hlo' b]
  refine ⟨i, hi, lo, hspread, hhi', hlo', fun v ε hε => ?_⟩
  obtain ⟨u, hna, hrisk⟩ := hi_fail v ε hε
  have hreg : (R hi (P i) - R lo (P i)) / 2 ≤ R hi (P i) - R (ψ u) (P i) := by
    contrapose! hna
    exact (half_iff hhi' hlo').mpr hna
  exact ⟨u, hreg, hrisk⟩

/-- Dropping a contrast with constant absolute entries 1/√K moves each
coordinate by at most 1/K. Use unscaled signs to avoid square roots. -/
theorem spread_code (q : Probe.Law Y) (v : Y → ℝ) (hv : ∀ y, |v y| = 1)
    {k : ℝ} (hk : 0 < k) {a b : Y} (hgap : 2 / k < q.p a - q.p b) :
    let m := (∑ y, q.p y * v y) / k
    q.p b - m * v b < q.p a - m * v a := by
  have ht : |∑ y, q.p y * v y| ≤ 1 := by
    have hs := Finset.abs_sum_le_sum_abs (s := Finset.univ) (fun y => q.p y * v y)
    simpa only [abs_mul, hv, mul_one, abs_of_nonneg (q.pos _), q.total] using hs
  have hm (i : Y) : |((∑ y, q.p y * v y) / k) * v i| ≤ 1/k := by
    rw [abs_mul, hv, mul_one, abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right ht hk.le
  dsimp
  rw [show (2:ℝ) / k = 1/k + 1/k by ring] at hgap
  linarith [(abs_le.mp (hm a)).2, (abs_le.mp (hm b)).1]

open Probe

/-- Pin the interval endpoints to two label codes, with r pointing left.
The right-pointing case follows by Probe.reflection. -/
theorem pinned_left {h r : ℝ} (hh : 16 ≤ h) (hr : 0 ≤ r) :
    C h h r = C h h 0 + 2*r - 4*min r 4 := by
  have h₀ : 0 ≤ h := by linarith
  have height : H h h = h := by simp [H, abs_of_nonneg h₀]
  have w₀ : W h h 0 = 2*h := by
    unfold W
    rw [height, abs_zero, sub_zero, abs_of_nonneg h₀, max_eq_right (by linarith)]
    ring
  unfold C
  rw [w₀]
  unfold W
  rw [height, abs_of_nonneg hr]
  rcases le_total r 4 with hr4|h4r
  · rw [min_eq_left hr4, abs_of_nonneg (show 0 ≤ h-r by linarith), max_eq_right (by linarith)]
    ring
  · have hs : h + |h-r| ≤ 2*h+r-8 := by
      rw [← le_sub_iff_add_le']
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [min_eq_right h4r, max_eq_left hs]
    ring

theorem pinned_other {h r d : ℝ} (hr : 0 ≤ r) (hd : 8 ≤ |d-h|) :
    C d h r = C d h 0 + 2*r := by
  have hu := change_r d h 0 r
  rw [sub_zero, abs_of_nonneg hr] at hu
  linarith [stop hr hd]

end ConvexReports.Empirical

#print axioms ConvexReports.Empirical.half_iff
#print axioms ConvexReports.Empirical.half_failure
#print axioms ConvexReports.Empirical.half_failure_nonvacuous
#print axioms ConvexReports.Empirical.spread_code
#print axioms ConvexReports.Empirical.pinned_left
#print axioms ConvexReports.Empirical.pinned_other
