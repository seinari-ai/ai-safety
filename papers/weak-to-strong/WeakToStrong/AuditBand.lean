import WeakToStrong.Distill

/-! A blind one-bit release test. The budgets and count cutoffs are fixed
before the audit. The two streams may be dependent. -/
noncomputable section
open Finset
namespace WeakToStrong.Bins

/-- Probability of strictly fewer than `k` successes in `n` Bernoulli trials. -/
def tail (p : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | 0, _+1 => 1
  | n+1, k+1 => (1-p)*tail p n (k+1) + p*tail p n k

private theorem tail_zero (p : ℝ) (n : ℕ) : tail p n 0 = 0 := by cases n <;> rfl

private theorem step {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (n k : ℕ) :
    tail p n k ≤ tail p n (k+1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [tail]
  | succ n ih =>
    have h := sub_nonneg.mpr hu
    cases k with
    | zero =>
      have hl := ih 0
      rw [tail_zero] at hl
      rw [tail_zero, tail, tail_zero, mul_zero, add_zero]
      exact mul_nonneg h hl
    | succ k =>
      simp only [tail]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) h) (mul_le_mul_of_nonneg_left (ih _) hp)

theorem tail_anti {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (n k : ℕ) :
    tail q n k ≤ tail p n k := by
  induction n generalizing k with
  | zero => cases k <;> exact le_rfl
  | succ n ih =>
    cases k with
    | zero => exact le_rfl
    | succ k =>
      simp only [tail]
      apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih (k+1)) (sub_nonneg.mpr hq))
        (mul_le_mul_of_nonneg_left (ih k) (hp.trans hpq)))
      linarith [mul_le_mul_of_nonneg_left (step hp (hpq.trans hq) n k) (sub_nonneg.mpr hpq)]

/-- Weighted contribution to disagreement of a conditionally independent pair.
The zero-mass case contributes zero. -/
def pair (x y : ℝ) := 2*x*y/(x+y)

private theorem pair_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y ≤ pair x y ∧ pair x y ≤ x+y := by
  unfold pair
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · have ex : x = 0 := by linarith
    have ey : y = 0 := by linarith
    simp [ex,ey]
  rw [le_div_iff₀ h, div_le_iff₀ h]
  refine ⟨?_, by linarith [sq_nonneg x,sq_nonneg y]⟩
  rcases le_total x y with hxy|hxy
  · rw [min_eq_left hxy]; linarith [mul_le_mul_of_nonneg_left hxy hx]
  · rw [min_eq_right hxy]; linarith [mul_le_mul_of_nonneg_left hxy hy]

variable {I : Type} [Fintype I] [DecidableEq I] (D : Design (I × Bool)) (z : I × Bool → ℝ)

-- Truth masses opposite to and aligned with the weak majority.
def against (i : I) := D.w (i,true) - z (i,true) + z (i,false)
def aligned (i : I) := z (i,true) + (D.w (i,false) - z (i,false))
def mismatch := ∑ i, pair (against D z i) (aligned D z i)

theorem pair_certificate (hn : ∀ i, 0 ≤ z i) (hc : ∀ i, z i ≤ D.w i) :
    mismatch D z ≤ 1 ∧ ∃ s, D.risk (hard (head s)) z ≤ mismatch D z := by
  have bounds (i) := pair_bounds (x := against D z i) (y := aligned D z i)
    (add_nonneg (sub_nonneg.mpr (hc _)) (hn _)) (add_nonneg (hn _) (sub_nonneg.mpr (hc _)))
  constructor
  · rw [← D.total, mass, pairs]
    refine sum_le_sum fun i _ => (bounds i).2.trans_eq ?_
    unfold against aligned; ring
  · let s := univ.filter fun i => aligned D z i ≤ against D z i
    refine ⟨s, ?_⟩
    rw [Design.risk, pairs]
    refine sum_le_sum fun i _ => le_trans ?_ (bounds i).1
    by_cases h : aligned D z i ≤ against D z i
    · rw [min_eq_right h]
      have hi : i ∈ s := by simp [s,h]
      simp [hard,hi,aligned]
    · rw [min_eq_left (le_of_not_ge h)]
      have hi : i ∉ s := by simp [s,h]
      simp [hard,hi,against]

/-- The probability of release when the promised world is false is at most
`α`. Marginal count laws at the two preregistered cutoffs suffice. -/
theorem release {Ω : Type} [Fintype Ω] [DecidableEq Ω] (obs : Observed D)
    (hn : ∀ i, 0 ≤ z i) (hc : ∀ i, z i ≤ D.w i) (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (teacher pairsOK : Finset Ω) (n k m l : ℕ) (α : ℝ)
    (teacherLaw : mass μ teacher = tail (mass z univ) n k)
    (pairLaw : mass μ pairsOK = tail (mismatch D z) m l)
    (tTest : tail D.hi n k ≤ α) (pTest : tail D.δ m l ≤ α) :
    D.Compatible (heads I) z ∨ mass μ (teacher ∩ pairsOK) ≤ α := by
  obtain ⟨hb,s,hs⟩ := pair_certificate D z hn hc
  by_cases he : mass z univ ≤ D.hi
  · by_cases hj : mismatch D z ≤ D.δ
    · exact Or.inl ⟨head s, mem_image.mpr ⟨s,mem_univ _,rfl⟩, hn,hc,
        obs.oneSided ▸ mass_nonneg hn _,he,hs.trans hj⟩
    · right
      apply (mass_subset hμ inter_subset_right).trans
      rw [pairLaw]
      exact (tail_anti D.δ_nonneg (not_le.mp hj).le hb _ _).trans pTest
  · right
    apply (mass_subset hμ inter_subset_left).trans
    rw [teacherLaw]
    exact (tail_anti (D.lo_nonneg.trans D.ordered) (not_le.mp he).le
      ((mass_le hc _).trans_eq D.total) _ _).trans tTest

/-- End-to-end composition. The trained policy and its obstruction depend on
the weak observation and fixed budgets, before the true world or the audit
outcome. All audits satisfying the two marginal laws have the same bound. -/
theorem audited_learn (obs : Observed D) (consistent : B D ≤ D.hi + D.δ) :
    ∃ v r a', Saddle (fun t => D.matrix (D.centers (heads I)) (gate t)) v r a' ∧
      (∀ p, Policy p → ∃ y, D.Compatible (heads I) y ∧ D.gain p y ≤ v) ∧
      ∀ (y : I × Bool → ℝ), (∀ i, 0 ≤ y i) → (∀ i, y i ≤ D.w i) →
      ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) →
      ∀ (teacher pairsOK : Finset Ω) (n k m l : ℕ) (α : ℝ),
      mass μ teacher = tail (mass y univ) n k → mass μ pairsOK = tail (mismatch D y) m l →
      tail D.hi n k ≤ α → tail D.δ m l ≤ α →
      D.gain (Design.mix gate r) y < v → mass μ (teacher ∩ pairsOK) ≤ α := by
  obtain ⟨v,r,a',cert,lo,optimal⟩ := learn D obs consistent
  refine ⟨v,r,a',cert,optimal.2,?_⟩
  intro y hn hc Ω _ _ μ hμ t p n k m l α ht hp testT testP bad
  exact (release D y obs hn hc μ hμ t p n k m l α ht hp testT testP).resolve_left
    (fun h => bad.not_ge (lo y h))

end WeakToStrong.Bins
