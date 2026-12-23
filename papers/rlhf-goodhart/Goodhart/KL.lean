import Goodhart.Experiment

/-! Finite KL balls, including boundary policies with zero mass, and exact tilt certificates.
The second argument of KL has full support throughout the optimization theorems. -/

noncomputable section
namespace Goodhart
open Finset Real
variable {A : Type} [Fintype A]

def kl (p q : A → ℝ) := ∑ i, (p i * log (p i) - p i * log (q i))

@[simp] lemma kl_self (p : A → ℝ) : kl p p = 0 := by simp [kl]

lemma continuous_kl (q : A → ℝ) : Continuous (fun p => kl p q) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_mul_log.comp (continuous_apply i)).sub ((continuous_apply i).mul continuous_const)

lemma convexOn_kl (q : A → ℝ) : ConvexOn ℝ (simplex A) (fun p => kl p q) := by
  refine ⟨convex_stdSimplex _ _, ?_⟩
  intro p hp r hr a b ha hb hab
  simp only [kl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := convexOn_mul_log.2 (show p i ∈ Set.Ici (0:ℝ) from hp.1 i)
    (show r i ∈ Set.Ici (0:ℝ) from hr.1 i) ha hb hab
  simp only [smul_eq_mul] at h
  linarith

private lemma term_strict {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    x - y < x * log x - x * log y := by
  rcases hx.eq_or_lt with h|h
  · subst x; simpa using hy
  have hl := Real.log_lt_sub_one_of_pos (div_pos hy h) (mt (div_eq_one_iff_eq h.ne').mp hne.symm)
  rw [Real.log_div hy.ne' h.ne'] at hl
  have hm := mul_lt_mul_of_pos_left hl h
  rw [mul_sub x (y/x), mul_div_cancel₀ _ h.ne'] at hm
  linarith

lemma kl_pos {p q : A → ℝ} (hp : p ∈ simplex A) (hq : q ∈ simplex A)
    (hpos : ∀ i, 0 < q i) (hne : p ≠ q) : 0 < kl p q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have h : (∑ j, (p j - q j)) < kl p q := by
    apply sum_lt_sum _ ⟨i, mem_univ i, term_strict (hp.1 i) (hpos i) hi⟩
    intro j _
    by_cases hj : p j = q j
    · simp [hj]
    · exact (term_strict (hp.1 j) (hpos j) hj).le
  simpa [sum_sub_distrib, hp.2, hq.2] using h

lemma kl_nonneg {p q : A → ℝ} (hp : p ∈ simplex A) (hq : q ∈ simplex A)
    (hpos : ∀ i, 0 < q i) : 0 ≤ kl p q := by
  by_cases he : p = q
  · simp [he]
  · exact (kl_pos hp hq hpos he).le

/-- A full-support reference. -/
structure Reference (A : Type) [Fintype A] where
  p : A → ℝ
  prob : p ∈ simplex A
  pos : ∀ i, 0 < p i

namespace Reference
variable (q : Reference A)

/-- The budget holds at every terminal history, including unlikely histories. -/
def ball (K : ℝ) (hK : 0 ≤ K) : Menu A where
  carrier := simplex A ∩ {p | kl p q.p ≤ K}
  inhabited := ⟨q.p, q.prob, by change kl _ _ ≤ _; simpa using hK⟩
  compact := (isCompact_stdSimplex ℝ A).inter_right (isClosed_le (continuous_kl q.p) continuous_const)
  convex := (convexOn_kl q.p).convex_le K

@[simp] lemma ball_mem {K : ℝ} {hK : 0 ≤ K} {p : A → ℝ} :
    p ∈ (q.ball K hK).carrier ↔ p ∈ simplex A ∧ kl p q.p ≤ K := Iff.rfl

lemma ball_zero {p} (hp : p ∈ (q.ball 0 le_rfl).carrier) : p = q.p := by
  by_contra h
  exact (kl_pos hp.1 q.prob q.pos h).not_ge hp.2

lemma nested {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (h : K ≤ L) :
    (q.ball K hK).carrier ⊆ (q.ball L hL).carrier :=
  fun _ hp => ⟨hp.1, le_trans hp.2 h⟩

lemma kl_point [DecidableEq A] (i : A) : kl (Pi.single i 1) q.p = -log (q.p i) := by
  rw [kl, sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

lemma saturated (K : ℝ) (hK : 0 ≤ K) (h : ∀ i, -log (q.p i) ≤ K) :
    (q.ball K hK).carrier = simplex A := by
  classical
  refine Set.Subset.antisymm (fun _ hp => hp.1) ?_
  intro p hp
  have hs : (∑ i, p i • (Pi.single i (1 : ℝ) : A → ℝ)) = p := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hs]
  exact (q.ball K hK).convex.sum_mem (fun i _ => hp.1 i) hp.2 fun i _ =>
    ⟨single_mem_stdSimplex ℝ i, by change kl _ _ ≤ _; rw [kl_point]; exact h i⟩

def utility (r : A → ℝ) (β : ℝ) (p : A → ℝ) := dot p r - kl p q.p / β

def Z (r : A → ℝ) (β : ℝ) := ∑ i, q.p i * exp (β * r i)

def gibbs (r : A → ℝ) (β : ℝ) (i : A) := q.p i * exp (β * r i) / q.Z r β

/-- Log-affine certificate. Its intercept is independent of the response. -/
structure Tilt (r : A → ℝ) (β : ℝ) (g : A → ℝ) : Prop where
  prob : g ∈ simplex A
  pos : ∀ i, 0 < g i
  offset : ∃ c : ℝ, ∀ i, log (g i) = log (q.p i) + β * r i - c

lemma Z_pos [Nonempty A] (r : A → ℝ) (β : ℝ) : 0 < q.Z r β :=
  sum_pos (fun i _ => mul_pos (q.pos i) (exp_pos _)) univ_nonempty

lemma log_gibbs [Nonempty A] (r : A → ℝ) (β : ℝ) (i : A) :
    log (q.gibbs r β i) = log (q.p i) + β * r i - log (q.Z r β) := by
  rw [gibbs, log_div (mul_pos (q.pos i) (exp_pos _)).ne' (q.Z_pos r β).ne',
    log_mul (q.pos i).ne' (exp_pos _).ne', log_exp]

lemma gibbs_tilt [Nonempty A] (r : A → ℝ) (β : ℝ) : q.Tilt r β (q.gibbs r β) := by
  have hz := q.Z_pos r β
  have hp : ∀ i, 0 < q.gibbs r β i := fun i => div_pos (mul_pos (q.pos i) (exp_pos _)) hz
  refine ⟨⟨fun i => (hp i).le, ?_⟩, hp, log (q.Z r β), ?_⟩
  · simp only [gibbs, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hz.ne'
  · exact q.log_gibbs _ _

namespace Tilt
variable {q : Reference A} {g r p : A → ℝ} {β : ℝ}

/-- The optimality gap *is* a KL, with the same β for every competitor. -/
theorem gap (hg : q.Tilt r β g) (hp : p ∈ simplex A) :
    β * (dot g r - dot p r) - (kl g q.p - kl p q.p) = kl p g := by
  obtain ⟨c,hc⟩ := hg.offset
  have e (x : A → ℝ) (hx : x ∈ simplex A) :
      kl x g = kl x q.p - β * dot x r + c := by
    conv_rhs => arg 2; rw [← one_mul c, ← hx.2, sum_mul]
    simp only [kl, dot, hc, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h := e g hg.prob
  rw [kl_self] at h
  rw [e p hp]; linarith

theorem regularized (hg : q.Tilt r β g) (hβ : 0 < β) (hp : p ∈ simplex A) (hne : p ≠ g) :
    q.utility r β p < q.utility r β g := by
  have h := kl_pos hp hg.prob hg.pos hne
  rw [← hg.gap hp] at h
  unfold utility
  field_simp
  linarith

theorem constrained (hg : q.Tilt r β g) (hβ : 0 ≤ β) (hp : p ∈ simplex A)
    (hk : kl p q.p ≤ kl g q.p) (hne : p ≠ g) : dot p r < dot g r := by
  have h := kl_pos hp hg.prob hg.pos hne
  rw [← hg.gap hp] at h
  by_contra! hle
  linarith [mul_nonpos_of_nonneg_of_nonpos hβ (sub_nonpos.mpr hle)]

theorem unique (hg : q.Tilt r β g) (hp : q.Tilt r β p) : g = p := by
  by_contra h
  have a := kl_pos hp.prob hg.prob hg.pos (Ne.symm h)
  have b := kl_pos hg.prob hp.prob hp.pos h
  rw [← hg.gap hp.prob] at a
  rw [← hp.gap hg.prob] at b
  linarith

theorem increasing (hg : q.Tilt r β g) {γ : ℝ} (hp : q.Tilt r γ p)
    (hβ : 0 ≤ β) (h : β < γ) (hne : p ≠ g) :
    dot g r < dot p r ∧ kl g q.p < kl p q.p := by
  have h₁ := kl_pos hp.prob hg.prob hg.pos hne
  have h₂ := kl_pos hg.prob hp.prob hp.pos hne.symm
  rw [← hg.gap hp.prob] at h₁
  rw [← hp.gap hg.prob] at h₂
  have hr : dot g r < dot p r := by
    by_contra! hh
    linarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hh)]
  exact ⟨hr, by linarith [mul_nonneg hβ (sub_nonneg.mpr hr.le)]⟩

end Tilt
end Reference
end Goodhart
