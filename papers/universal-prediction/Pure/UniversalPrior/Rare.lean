import Pure.UniversalPrior.Semimeasure

/-! A cylinder bound for overprediction of rare alternatives.
A capped potential pays for all visits, without selecting an enumerable
antichain of first bad children. Zero-mass alternatives are included. -/
namespace UniversalPrior
open Finset
open scoped Classical

/-- The prefix-free inequality, also for potentials of arbitrary root mass. -/
theorem antichain_sum_le {Q : Word → ℝ} (hn : ∀ x, 0 ≤ Q x)
    (hs : ∀ x, Q (x ++ [false]) + Q (x ++ [true]) ≤ Q x)
    {F : Finset Word} (hF : IsAntichain List.IsPrefix (F : Set Word)) :
    ∑ w ∈ F, Q w ≤ Q [] := by
  suffices aux : ∀ (n : ℕ) (x : Word), (∀ w ∈ F, w.length ≤ x.length + n) →
      (∑ w ∈ F, if x <+: w then Q w else 0) ≤ Q x by
    simpa using aux (F.sup List.length) [] (fun _ hw => by simpa using le_sup (f := List.length) hw)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    by_cases hf : x ∈ F
    · rw [sum_eq_single_of_mem x hf, if_pos (List.prefix_refl _)]
      intro w hw ne
      exact if_neg (hF hf hw (Ne.symm ne))
    have neq (w) (hw : w ∈ F) : x ≠ w := fun eq => hf (eq.symm ▸ hw)
    cases n with
    | zero =>
      refine le_trans (le_of_eq (sum_eq_zero fun w hw => if_neg fun hp => ?_)) (hn _)
      exact neq w hw (hp.eq_of_length_le (by simpa using hx w hw))
    | succ n =>
      have descend (b : Bool) := ih n (Nat.lt_succ_self n) (x ++ [b])
        (fun w hw => by simp only [List.length_append, List.length_singleton]; have := hx w hw; omega)
      refine le_trans (le_of_eq ?_) ((add_le_add (descend false) (descend true)).trans (hs x))
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro w hw
      by_cases hp : x <+: w
      · rw [if_pos hp]
        obtain ⟨l, rfl⟩ := hp
        cases l with
        | nil => exact (neq _ hw (List.append_nil x).symm).elim
        | cons b l => cases b <;> simp [List.prefix_append_right_inj, List.cons_prefix_cons]
      · have no (b : Bool) : ¬ x ++ [b] <+: w := fun h => hp ((List.prefix_append _ _).trans h)
        simp [hp, no]

theorem Semimeasure.kraft {M : Word → ℝ} (hm : Semimeasure M) {F : Finset Word}
    (hF : IsAntichain List.IsPrefix (F : Set Word)) : ∑ x ∈ F, M x ≤ 1 :=
  (antichain_sum_le hm.nonneg hm.step hF).trans hm.root

namespace Rare
variable {μ M : Word → ℝ} {δ ε : ℝ} {N : ℕ}

/-- An unusually large prediction in units of the source's parent mass. -/
def Bad (μ M : Word → ℝ) (δ ε : ℝ) (x : Word) : Prop :=
  ∃ b : Bool, μ (x ++ [b]) < δ * μ x ∧ ε * μ x < M (x ++ [b])

/-- Number of distinct bad parents among the first `n` prefixes of `x`.
We use `n = x.length + 1` to include `x` itself. -/
noncomputable def visits (μ M : Word → ℝ) (δ ε : ℝ) (x : Word) (n : ℕ) : ℕ :=
  ((range n).filter fun i => Bad μ M δ ε (x.take i)).card

theorem visits_self (x : Word) : visits μ M δ ε x (x.length + 1) =
    visits μ M δ ε x x.length + if Bad μ M δ ε x then 1 else 0 := by
  simp only [visits, card_filter, sum_range_succ, List.take_length]

theorem visits_child (x : Word) (b : Bool) :
    visits μ M δ ε (x ++ [b]) (x ++ [b]).length = visits μ M δ ε x (x.length + 1) := by
  simp only [visits, List.length_append, List.length_singleton]
  congr 1
  exact filter_congr fun i hi => by rw [List.take_append_of_le_length (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- Stop paying for a cylinder as soon as its full target mass is covered. -/
noncomputable def Q (μ M : Word → ℝ) (δ ε : ℝ) (N : ℕ) (x : Word) : ℝ :=
  min (N * ε * μ x) ((1 + N * δ) * M x + visits μ M δ ε x x.length * ε * μ x)

/-- On a bad split the rare child costs at most `N * δ * M (x ++ [b])`.
Its remaining `M (x ++ [b])` pays for incrementing the visit count on the
other child. If both qualify, either witness suffices. -/
theorem Q_step (hμ : Semimeasure μ) (hm : Semimeasure M) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (N : ℕ) (x : Word) : Q μ M δ ε N (x ++ [false]) + Q μ M δ ε N (x ++ [true]) ≤ Q μ M δ ε N x := by
  have cap (b : Bool) : Q μ M δ ε N (x ++ [b]) ≤ N * ε * μ (x ++ [b]) := min_le_left _ _
  have active (b : Bool) : Q μ M δ ε N (x ++ [b]) ≤ (1 + N * δ) * M (x ++ [b]) +
      visits μ M δ ε x (x.length+1) * ε * μ (x ++ [b]) := by
    unfold Q; rw [visits_child]; exact min_le_right _ _
  have hv := mul_le_mul_of_nonneg_left (hμ.step x)
    (show 0 ≤ (visits μ M δ ε x x.length : ℝ) * ε by positivity)
  have hm' := mul_le_mul_of_nonneg_left (hm.step x) (show 0 ≤ 1 + (N:ℝ) * δ by positivity)
  apply le_min
  · refine (add_le_add (cap _) (cap _)).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hμ.step x) (by positivity)
  by_cases h : Bad μ M δ ε x
  · obtain ⟨b, hr, hp⟩ := h
    have ha := active (!b)
    rw [visits_self, if_pos (show Bad μ M δ ε x from ⟨b,hr,hp⟩), Nat.cast_add, Nat.cast_one] at ha
    have pay : (N:ℝ) * ε * μ (x ++ [b]) ≤ N * δ * M (x ++ [b]) := by
      linarith only [mul_le_mul_of_nonneg_left hr.le (show 0 ≤ (N:ℝ) * ε by positivity),
        mul_le_mul_of_nonneg_left hp.le (show 0 ≤ (N:ℝ) * δ by positivity)]
    have hc := (cap b).trans pay
    have cost := mul_nonneg (show 0 ≤ ((visits μ M δ ε x x.length : ℝ) + 1) * ε by positivity)
      (hμ.nonneg (x ++ [b]))
    have db := mul_le_mul_of_nonneg_left (hμ.step x) hε.le
    cases b <;> simp only [Bool.not_false, Bool.not_true] at ha <;>
      linarith only [ha, hc, cost, db, hv, hm', hp]
  · have ha := add_le_add (active false) (active true)
    rw [visits_self, if_neg h, Nat.add_zero] at ha
    linarith only [ha, hv, hm']

theorem Q_nonneg (hμ : Semimeasure μ) (hm : Semimeasure M) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (N : ℕ) (x : Word) : 0 ≤ Q μ M δ ε N x := by
  have := hm.nonneg x; have := hμ.nonneg x
  unfold Q; positivity

theorem Q_root (hm : Semimeasure M) (hδ : 0 ≤ δ) (ε : ℝ) (N : ℕ) : Q μ M δ ε N [] ≤ 1 + N * δ := by
  refine (min_le_right _ _).trans ?_
  simpa [visits] using mul_le_mul_of_nonneg_left hm.root (show 0 ≤ 1 + (N:ℝ) * δ by positivity)

theorem Q_hit (hμ : Semimeasure μ) (hm : Semimeasure M) (hδ : 0 ≤ δ) (hε : 0 < ε)
    {x : Word} (hit : N ≤ visits μ M δ ε x (x.length + 1)) : (N:ℝ) * ε * μ x ≤ Q μ M δ ε N x := by
  apply le_min le_rfl
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hit)
    (mul_nonneg hε.le (hμ.nonneg x))
  have hp := mul_nonneg (show 0 ≤ (N:ℝ) * δ by positivity) (hm.nonneg x)
  rw [visits_self] at he
  split at he
  · rename_i hb
    obtain ⟨b, _, hp'⟩ := hb
    rw [Nat.cast_add, Nat.cast_one] at he
    have hchild : M (x ++ [b]) ≤ M x := by
      cases b
      · exact (le_add_of_nonneg_right (hm.nonneg _)).trans (hm.step _)
      · exact (le_add_of_nonneg_left (hm.nonneg _)).trans (hm.step _)
    linarith only [hp, he, hp', hchild]
  · rw [Nat.add_zero] at he
    linarith only [hp, he, hm.nonneg x]

/-- Every finite antichain of cylinders witnessing at least `N` distinct
bad parents has source mass at most `(δ + 1/N)/ε`. -/
theorem bound (hμ : Semimeasure μ) (hm : Semimeasure M) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hN : 0 < N) {F : Finset Word} (hF : IsAntichain List.IsPrefix (F : Set Word))
    (hit : ∀ x ∈ F, N ≤ visits μ M δ ε x (x.length + 1)) :
    ∑ x ∈ F, μ x ≤ (δ + 1/(N:ℝ)) / ε := by
  have total := (sum_le_sum fun x hx => Q_hit hμ hm hδ hε (hit x hx)).trans
    (antichain_sum_le (Q_nonneg hμ hm hδ hε N) (Q_step hμ hm hδ hε N) hF)
  rw [← mul_sum] at total
  have root := Q_root (μ := μ) hm hδ ε N
  have hN' : 0 < (N:ℝ) := by positivity
  rw [le_div_iff₀ hε, ← sub_le_iff_le_add', le_div_iff₀ hN']
  linarith only [total.trans root]

theorem visits_of_often {α : ℕ → Bool} (h : ∀ n, ∃ m ≥ n, Bad μ M δ ε (pref α m)) (N : ℕ) :
    ∃ n, N ≤ visits μ M δ ε (pref α n) ((pref α n).length + 1) := by
  have mono : Monotone fun n => visits μ M δ ε (pref α n) (pref α n).length := by
    apply monotone_nat_of_le_succ
    intro n
    rw [pref_succ, visits_child, visits_self]
    exact Nat.le_add_right _ _
  induction N with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj, hb⟩ := h (i+1)
    have he := mono hj
    dsimp only at he
    rw [pref_succ, visits_child] at he
    refine ⟨j, ?_⟩
    rw [visits_self, if_pos hb]
    exact Nat.succ_le_succ (hi.trans he)

end Rare
end UniversalPrior
