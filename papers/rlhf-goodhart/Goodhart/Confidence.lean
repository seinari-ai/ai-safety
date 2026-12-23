import Goodhart.Testing

/-! Exact value of information. More coverage is *strictly* useful if and only if n perfectly
covered (still noisy) comparisons can change the optimal value. This includes a possibly long
initial plateau for a learner with an abstention option. -/

noncomputable section
namespace Goodhart
variable (F : Menu Bool) (c σ : Rate)

/-- The value after a guaranteed comparison followed by n passive draws. -/
def revealed (n : ℕ) (x y : ℝ) :=
  V F c σ n ((1-σ.val)*x) (σ.val*y) + V F c σ n (σ.val*x) ((1-σ.val)*y)

lemma V_mix (n : ℕ) (x y : ℝ) : V F c σ (n+1) x y =
    (1-c.val) * V F c σ n x y + c.val * revealed F c σ n x y := V_step _ _ _ _ _ _

lemma V_certain (n : ℕ) (x y : ℝ) : V F certain σ (n+1) x y = revealed F certain σ n x y := by
  rw [V_mix]; simp [certain]

lemma value_reveal (x y : ℝ) : F.value (vec x y) ≤
    F.value (vec ((1-σ.val)*x) (σ.val*y)) + F.value (vec (σ.val*x) ((1-σ.val)*y)) := by
  let p := F.best (vec x y)
  change dot (vec x y) p ≤ _
  apply le_trans _ (add_le_add (F.le_value _ (F.best_mem (vec x y)))
    (F.le_value _ (F.best_mem (vec x y))))
  simp only [p, vec_dot]
  exact le_of_eq (by ring)

lemma V_reveal (n : ℕ) (x y : ℝ) : V F c σ n x y ≤ revealed F c σ n x y :=
  value_reveal _ σ x y

lemma V_mono_samples (x y : ℝ) : Monotone (fun n => V F c σ n x y) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [V_mix]
  linarith [mul_le_mul_of_nonneg_left (V_reveal F c σ n x y) c.property.1]

lemma V_base (n : ℕ) (x y : ℝ) : F.value (vec x y) ≤ V F c σ n x y :=
  V_mono_samples F c σ x y (Nat.zero_le n)

lemma V_mono_cover {a b : Rate} (h : a.val ≤ b.val) (n : ℕ) (x y : ℝ) :
    V F a σ n x y ≤ V F b σ n x y := by
  induction n generalizing x y with
  | zero => exact le_rfl
  | succ n ih =>
    rw [V_mix, V_mix]
    have hr : revealed F a σ n x y ≤ revealed F b σ n x y := add_le_add (ih _ _) (ih _ _)
    apply le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (ih x y) (sub_nonneg.mpr a.property.2))
      (mul_le_mul_of_nonneg_left hr a.property.1))
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (V_reveal F b σ n x y))]

lemma V_never (n : ℕ) (x y : ℝ) : V F never σ n x y = F.value (vec x y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [V_mix, ih]; norm_num [never]

/-- One feasible plan uses all labels on the event every draw is informative, and discards
all partial information otherwise. This is a bound used to detect the end of a plateau. -/
lemma V_all_hits (n : ℕ) (x y : ℝ) :
    F.value (vec x y) + c.val^n * (V F certain σ n x y - F.value (vec x y)) ≤ V F c σ n x y := by
  induction n generalizing x y with
  | zero => simp [V_zero]
  | succ n ih =>
    have hp := pow_le_one₀ c.property.1 c.property.2 (n := n)
    have j := add_le_add (ih ((1-σ.val)*x) (σ.val*y)) (ih (σ.val*x) ((1-σ.val)*y))
    have hr : F.value (vec x y) + c.val^n * (revealed F certain σ n x y - F.value (vec x y)) ≤
        revealed F c σ n x y := by
      unfold revealed
      linarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (value_reveal F σ x y))]
    rw [V_certain, V_mix, pow_succ]
    linarith [mul_le_mul_of_nonneg_left hr c.property.1,
      mul_le_mul_of_nonneg_left (V_base F c σ n x y) (sub_nonneg.mpr c.property.2)]

lemma V_strict_of_gain {a b : Rate} (h : a.val < b.val) (n : ℕ) (x y : ℝ)
    (hg : F.value (vec x y) < V F b σ n x y) : V F a σ n x y < V F b σ n x y := by
  induction n with
  | zero => exact (lt_irrefl _ hg).elim
  | succ n ih =>
    rw [V_mix] at hg
    rw [V_mix, V_mix]
    have hr : revealed F a σ n x y ≤ revealed F b σ n x y :=
      add_le_add (V_mono_cover F σ h.le n _ _) (V_mono_cover F σ h.le n _ _)
    have hm := mul_le_mul_of_nonneg_left hr a.property.1
    have hc := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (V_reveal F b σ n x y))
    by_cases hi : F.value (vec x y) < V F b σ n x y
    · linarith [mul_lt_mul_of_pos_left (ih hi) (sub_pos.mpr (h.trans_le b.property.2))]
    · have hr' : V F b σ n x y < revealed F b σ n x y := by
        by_contra! hn
        linarith [mul_le_mul_of_nonneg_left hn b.property.1]
      linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hr'),
        mul_le_mul_of_nonneg_left (V_mono_cover F σ h.le n x y) (sub_nonneg.mpr a.property.2)]

/-- A strict active/passive separation at *any* two distinct coverage rates has the same
boundary as strict improvement over zero data at unit coverage. -/
theorem coverage_iff {a b : Rate} (h : a.val < b.val) (n : ℕ) (x y : ℝ) :
    V F a σ n x y < V F b σ n x y ↔ F.value (vec x y) < V F certain σ n x y := by
  constructor
  · intro he
    exact ((V_base F a σ n x y).trans_lt he).trans_le (V_mono_cover F σ b.property.2 n x y)
  · intro he
    apply V_strict_of_gain F σ h
    apply lt_of_lt_of_le _ (V_all_hits F b σ n x y)
    exact lt_add_of_pos_right _ (mul_pos (pow_pos (a.property.1.trans_lt h) _) (sub_pos.mpr he))

section Active
variable {Q : Type} [Fintype Q] [Nonempty Q] (C : Q → Rate) (q : Q)

/-- Adaptive exploration over comparison sources with different erasure rates. -/
def queries (σ : Rate) (C : Q → Rate) (i : Q) := signal (C i) σ

lemma best_source (h : ∀ i, (C i).val ≤ (C q).val) (n : ℕ) (w : Bool → ℝ) :
    bellman (queries σ C) F n w = ((signal (C q) σ).passive F n).value w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [bellman]
    simp_rw [ih, ← Channel.observe_value]
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      rw [← vec_eta w]
      let G := (signal (C q) σ).passive F n
      change V G (C i) σ 1 _ _ ≤ V G (C q) σ 1 _ _
      exact V_mono_cover G σ (h i) 1 _ _
    · exact Finset.le_sup' (fun i => ((queries σ C i).observe
        ((signal (C q) σ).passive F n)).value w) (Finset.mem_univ q)

lemma commit_source (n : ℕ) : ((signal (C q) σ).passive F n).carrier ⊆
    (active (queries σ C) F n).carrier := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    rintro _ ⟨g,hg,rfl⟩
    rw [active]
    exact Menu.into_mix _ q ⟨g, fun y => ih (hg y), rfl⟩

/-- Exact even against policies that select a different comparison source after every label. -/
theorem active_exact (hF : Fair F) (h : ∀ i, (C i).val ≤ (C q).val) (n : ℕ) :
    (active (queries σ C) F n).Exact (optimum F (C q) σ n) := by
  obtain ⟨x,hx,hv⟩ := (test_exact hF (C q) σ n).1
  refine ⟨⟨x,commit_source F σ C q n hx,hv⟩, fun y hy => ?_⟩
  obtain ⟨θ,hθ⟩ := exists_le_dot half_prob y
  have hu := (active (queries σ C) F n).le_value half hy
  rw [active_value, best_source F σ C q h] at hu
  exact ⟨θ, hθ.trans hu⟩

end Active
end Goodhart
