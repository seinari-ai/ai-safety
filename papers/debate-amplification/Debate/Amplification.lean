import Debate.Signal
import Mathlib.Tactic.FieldSimp

/-!
# One verifier for all explanations

Each local two-world game may choose a different best challenge. We charge
one pair per interaction, average the resulting bounds and recurse on the
whole risk vector. This is where the quantifier order changes from pairwise
experiments to a single verifier unaware of the hidden state.
-/
noncomputable section
namespace Debate.Block
open Real Arena Finset
variable {W : Type} [Fintype W]

abbrev Links (W : Type) := Finset (W × W)

def pairs (truth : W → Bool) : Links W :=
  (univ.filter (fun w => truth w = true)) ×ˢ (univ.filter (fun w => truth w = false))

@[simp] lemma mem_pairs {truth : W → Bool} {i : W × W} :
    i ∈ pairs truth ↔ truth i.1 = true ∧ truth i.2 = false := by simp [pairs]

def geo (m : Vec W) (i : W × W) := √(m i.1) * √(m i.2)

def Controls (g : Arena W) (S : Links W) (k : Vec (W × W)) : Prop :=
  ∀ m : Vec W, 0 ≤ m → g.value m ≤ ∑ i ∈ S, k i * geo m i

omit [Fintype W] in
private lemma sum_sqrt (m : Vec W) (hm : 0 ≤ m) (s : Finset W) :
    √(∑ w ∈ s, m w) ≤ ∑ w ∈ s, √(m w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have h := sum_nonneg (s := s) (fun i _ => hm i)
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [add_sq,sq_sqrt (hm a),sq_sqrt h]
    linarith [mul_nonneg (sqrt_nonneg (m a)) (sqrt_nonneg (∑ i ∈ s, m i))]

lemma decide_cost (truth : W → Bool) {m : Vec W} (hm : 0 ≤ m) :
    (Arena.decide truth).value m = min (∑ w with truth w = false, m w)
      (∑ w with truth w = true, m w) := by
  rw [Arena.decide, value_pick _ _ hm, value_pay _ hm, value_pay _ hm,
    sum_filter, sum_filter]
  congr 1 <;> apply sum_congr rfl <;> intro w _ <;> cases h : truth w <;> simp [h,zero,one]

lemma start_controls (truth : W → Bool) : Controls (Arena.decide truth) (pairs truth) 1 := by
  intro m hm
  rw [decide_cost truth hm]
  let A := univ.filter (fun w => truth w = true)
  let B := univ.filter (fun w => truth w = false)
  have ha : 0 ≤ ∑ w ∈ A, m w := sum_nonneg fun w _ => hm w
  have hb : 0 ≤ ∑ w ∈ B, m w := sum_nonneg fun w _ => hm w
  have h : min (∑ w ∈ B, m w) (∑ w ∈ A, m w) ≤ √(∑ w ∈ A, m w) * √(∑ w ∈ B, m w) := by
    rw [← sqrt_mul ha, le_sqrt (le_min hb ha) (mul_nonneg ha hb),pow_two]
    exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (le_min hb ha) ha
  refine (h.trans (mul_le_mul (sum_sqrt m hm A) (sum_sqrt m hm B) (sqrt_nonneg _)
    (sum_nonneg fun _ _ => sqrt_nonneg _))).trans ?_
  rw [sum_mul_sum, pairs, sum_product]
  simp [geo,A,B]

variable {S : Links W} {k : Vec (W × W)} {g : Arena W}

omit [Fintype W] in
private lemma split_geo {m p : Vec W} (hm : 0 ≤ m) (i : W × W) (a b : ℝ) :
    a * geo (leftMass m p) i + b * geo (rightMass m p) i =
      cross (p i.1) (p i.2) a b * geo m i := by
  simp only [geo,leftMass,rightMass,sqrt_mul (hm i.1),sqrt_mul (hm i.2),cross]
  ring

private lemma priced_read (I : W → Band) {l r : Arena W} {a b c : Vec (W × W)}
    (hk : 0 ≤ k) (hl : Controls l S (fun i => k i * a i))
    (hr : Controls r S (fun i => k i * b i))
    (h : ∀ p ∈ box I, ∀ i ∈ S, cross (p i.1) (p i.2) (a i) (b i) ≤ c i) :
    Controls (.hear I l r) S (fun i => k i * c i) := by
  intro m hm
  obtain ⟨p,hp,he⟩ := value_hear I l r hm
  obtain ⟨hx,hy⟩ := split_nonneg hm hp
  rw [he]
  refine (add_le_add (hl _ hx) (hr _ hy)).trans ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [mul_assoc, mul_assoc, ← mul_add, split_geo hm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h p hp i hi)
    (by unfold geo; positivity)) (hk i)

lemma idle (T : Block W) (hk : 0 ≤ k) (h : Controls g S k) : Controls (T.thenPlay g) S k := by
  induction T with
  | exit => exact h
  | choose l r ih _ =>
    intro m hm
    rw [thenPlay,value_pick _ _ hm]
    exact (min_le_left _ _).trans (ih _ hm)
  | read I l r ih jh =>
    have h' := priced_read (S := S) (l := l.thenPlay g) (r := r.thenPlay g)
      (a := fun _ => 1) (b := fun _ => 1) (c := fun _ => 1) I hk
      (by simpa using ih) (by simpa using jh)
      (fun _ hp _ _ => cross_one ⟨(box_unit hp).1 _,(box_unit hp).2 _⟩
        ⟨(box_unit hp).1 _,(box_unit hp).2 _⟩)
    simpa [thenPlay] using h'

section Target
variable [DecidableEq W]

def aimed (T : Block W) (j i : W × W) : ℝ := if i = j then T.fog i.1 i.2 else 1

omit [Fintype W] in
private lemma focus_mono {l r : Block W} {j : W × W} (h : l.fog j.1 j.2 ≤ r.fog j.1 j.2)
    (hk : 0 ≤ k) {m : Vec W} :
    (∑ i ∈ S, k i * l.aimed j i * geo m i) ≤ ∑ i ∈ S, k i * r.aimed j i * geo m i := by
  apply sum_le_sum
  intro i _
  have hi : l.aimed j i ≤ r.aimed j i := by
    by_cases he : i = j <;> simp [aimed,he,h]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (hk i)) (by unfold geo; positivity)

/-- Resolve picks in favor of one pair. Other pairs cannot get worse. -/
theorem focus (T : Block W) (hk : 0 ≤ k) (h : Controls g S k) (j : W × W) :
    Controls (T.thenPlay g) S (fun i => k i * T.aimed j i) := by
  induction T with
  | exit => simpa [aimed,fog,thenPlay] using h
  | choose l r ih jh =>
    intro m hm
    rw [thenPlay,value_pick _ _ hm]
    rcases le_total (l.fog j.1 j.2) (r.fog j.1 j.2) with he | he
    · exact (min_le_left _ _).trans ((ih m hm).trans (focus_mono (by rw [fog,min_eq_left he]) hk))
    · exact (min_le_right _ _).trans ((jh m hm).trans (focus_mono (by rw [fog,min_eq_right he]) hk))
  | read I l r ih jh =>
    rw [thenPlay]
    apply priced_read I hk ih jh
    intro p hp i _
    have h₁ := mem_box.mp hp i.1
    have h₂ := mem_box.mp hp i.2
    by_cases he : i = j
    · simpa [aimed,he,fog] using Band.le_overlap h₁ h₂ (l.fog i.1 i.2) (r.fog i.1 i.2)
    · simpa [aimed,he] using cross_one ((I i.1).bounds h₁) ((I i.2).bounds h₂)

end Target

section Weights
omit [Fintype W]

def count (S : Links W) := max 1 (S.card : ℝ)
lemma count_ge (S : Links W) : 1 ≤ count S := le_max_left _ _
lemma count_pos (S : Links W) : 0 < count S := lt_of_lt_of_le zero_lt_one (count_ge S)

def share (T : Block W) (S : Links W) (i : W × W) : ℝ :=
  1 - (1-T.fog i.1 i.2)/count S

lemma share_bounds (T : Block W) (S : Links W) (i : W × W) : T.share S i ∈ Set.Icc (0:ℝ) 1 := by
  have h := T.fog_bounds i.1 i.2
  unfold share
  exact ⟨sub_nonneg.mpr ((div_le_one (count_pos S)).mpr (by linarith [count_ge S,h.1])),
    sub_le_self _ (div_nonneg (sub_nonneg.mpr h.2) (count_pos S).le)⟩

private lemma sum_aimed [DecidableEq W] (T : Block W) (S : Links W) (i : W × W) (hi : i ∈ S) :
    ∑ j ∈ S, T.aimed j i = (S.card : ℝ) * T.share S i := by
  have h : 1 ≤ (S.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
  have h' : (S.card : ℝ) ≠ 0 := by linarith
  have he (j : W × W) : T.aimed j i = 1 - (if i = j then 1-T.fog i.1 i.2 else 0) := by
    by_cases e : i = j <;> simp [aimed,e]
  simp_rw [he]
  rw [sum_sub_distrib, sum_ite_eq, if_pos hi]
  simp only [sum_const,nsmul_eq_mul,mul_one,share,count,max_eq_right h]
  field_simp

end Weights

/-- All targets charged at once. The denominator is the number of opposing
ordered pairs, even when the branches of the interaction have different costs. -/
theorem amortize (T : Block W) (hk : 0 ≤ k) (h : Controls g S k) :
    Controls (T.thenPlay g) S (fun i => k i * T.share S i) := by
  classical
  intro m hm
  rcases S.eq_empty_or_nonempty with he | hn
  · simpa [he] using T.idle hk h m hm
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  have hall := sum_le_sum (s := S) fun j _ => T.focus hk h j m hm
  rw [sum_const,nsmul_eq_mul,sum_comm] at hall
  apply (mul_le_mul_iff_right₀ hp).mp
  refine hall.trans (le_of_eq ?_)
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← sum_mul, ← mul_sum, sum_aimed T S i hi]
  ring

end Debate.Block
