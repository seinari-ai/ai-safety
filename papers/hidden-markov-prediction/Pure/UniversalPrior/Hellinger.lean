import Pure.UniversalPrior.Source
import Mathlib.Analysis.Real.Sqrt

/-! Computable randomness relative to the jump: Hellinger bound, exact
martingale completion and both fair-coin forecasts. -/
namespace UniversalPrior.Hellinger
open Filter Finset Real
open scoped Topology
noncomputable section

def past (f : Word → ℝ) (x : Word) := ∑ i ∈ range x.length, f (x.take i)

theorem past_step (f : Word → ℝ) (x : Word) (b : Bool) :
    past f (x++[b]) = past f x + f x := by
  simp only [past,List.length_append,List.length_singleton,sum_range_succ,
    List.take_append_of_le_length (le_refl x.length),List.take_length]
  congr 1
  exact sum_congr rfl fun i hi => by rw [List.take_append_of_le_length (mem_range.mp hi).le]

theorem past_pref (f : Word → ℝ) (α : ℕ → Bool) (n : ℕ) :
    past f (pref α n) = ∑ i ∈ range n, f (pref α i) := by
  induction n with
  | zero => simp [pref,past]
  | succ n ih => rw [sum_range_succ,pref_succ,past_step,ih]

def slack (s : Word → ℝ) (x : Word) := s x - (s (x++[false])+s (x++[true]))/2

def complete (s : Word → ℝ) (x : Word) := s x + past (slack s) x

structure Fair (t : Word → ℝ) : Prop extends Super t where
  exactStep : ∀ x, t (x++[false]) + t (x++[true]) = 2*t x

variable {s M : Word → ℝ} {α : ℕ → Bool}

theorem slack_nonneg (hs : Super s) (x : Word) : 0 ≤ slack s x := by
  unfold slack; linarith [hs.step x]

theorem majorant (hs : Super s) (x : Word) : s x ≤ complete s x :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => slack_nonneg hs _)

theorem completion (hs : Super s) : Fair (complete s) := by
  have eq (x : Word) : complete s (x++[false])+complete s (x++[true]) = 2*complete s x := by
    simp only [complete,past_step,slack]; ring
  exact ⟨⟨fun x => (hs.nonneg x).trans (majorant hs x), by simpa [complete,past] using hs.root,
    fun x => (eq x).le⟩,eq⟩

def prob (M : Word → ℝ) (b : Bool) (x : Word) := M (x++[b])/M x

def loss (M : Word → ℝ) (x : Word) :=
  (√(prob M false x) - √(1/2))^2 + (√(prob M true x) - √(1/2))^2

def capital (M : Word → ℝ) (x : Word) := √(ratio M x) * (1 + past (loss M) x / 2)

theorem nn (M : Word → ℝ) (x : Word) : 0 ≤ loss M x := by unfold loss; positivity

theorem probs (hu : Universal M) (x : Word) : prob M false x + prob M true x ≤ 1 := by
  rw [prob,prob,← add_div,div_le_iff₀ (hu.pos _),one_mul]; exact hu.1.step x

theorem prob_pos (hu : Universal M) (b : Bool) (x : Word) : 0 < prob M b x :=
  div_pos (hu.pos _) (hu.pos _)

theorem affinity (hu : Universal M) (x : Word) :
    √(1/2) * (√(prob M false x) + √(prob M true x)) ≤ 1 - loss M x / 2 := by
  unfold loss
  linarith [sq_sqrt (prob_pos hu false x).le,sq_sqrt (prob_pos hu true x).le,
    sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),probs hu x]

theorem ratio_step (hu : Universal M) (x : Word) (b : Bool) :
    √(ratio M (x++[b])) = 2 * √(ratio M x) * (√(1/2) * √(prob M b x)) := by
  have hr := (universal_iff.mp hu).2.2.toDominant.pos x
  have hp := prob_pos hu b x
  have eq : ratio M (x ++ [b]) = (2 * √(ratio M x) * (√(1/2) * √(prob M b x)))^2 := by
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt hr.le,sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),sq_sqrt hp.le]
    simp only [ratio,prob,List.length_append,List.length_singleton,pow_succ]
    field_simp [(hu.pos x).ne']
  rw [eq,sqrt_sq (by positivity)]

/-- The linear cumulative factor suffices; no exponential oracle is needed. -/
theorem super (hu : Universal M) : Super (capital M) := by
  have pa (x : Word) : 0 ≤ past (loss M) x := sum_nonneg fun i _ => nn _ _
  refine ⟨fun x => mul_nonneg (sqrt_nonneg _) (by have := pa x; positivity), ?_, ?_⟩
  · simpa [capital,ratio,past] using sqrt_le_one.mpr hu.1.root
  intro x
  have hp := pa x
  have hl := nn M x
  have ha := mul_le_mul_of_nonneg_right (affinity hu x)
    (by positivity : (0:ℝ) ≤ 1 + (past (loss M) x + loss M x) / 2)
  have hb : (1 - loss M x / 2) * (1 + (past (loss M) x + loss M x) / 2) ≤
      1 + past (loss M) x / 2 := by nlinarith [mul_nonneg hl hp]
  simp only [capital,past_step,ratio_step hu]
  convert mul_le_mul_of_nonneg_left (ha.trans hb) (by positivity : 0 ≤ 2 * √(ratio M x)) using 1 <;> first | rfl | ring

theorem floor (hu : Universal M) : ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ ratio M x := by
  have hs : Super (fun _ => 1) := ⟨fun _ => zero_le_one, le_rfl, fun _ => by norm_num⟩
  have hl : Lower (fun _ : Word => 1) := by
    refine ⟨fun _ => (1,0), Primrec.const _, fun _ _ => ?_, fun _ q hq => ⟨0, ?_⟩⟩
    · simp [val]
    · simpa [val] using hq
  simpa using (universal_iff.mp hu).2.2.toDominant _ hs hl

theorem finite_loss (hu : Universal M) (hb : ∃ C, ∀ n, complete (capital M) (pref α n) ≤ C) :
    Summable (fun n => loss M (pref α n)) := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨c,hc,h⟩ := floor hu
  apply summable_of_sum_range_le (c := 2*(C/√c)) (fun n => nn M _)
  intro n
  have hp : 0 ≤ past (loss M) (pref α n) := sum_nonneg fun i _ => nn _ _
  have ht := (majorant (super hu) (pref α n)).trans (hC n)
  have he := (le_div_iff₀' (sqrt_pos_of_pos hc)).mpr
    ((mul_le_mul_of_nonneg_right (sqrt_le_sqrt (h (pref α n)))
      (by positivity : 0 ≤ 1 + past (loss M) (pref α n) / 2)).trans ht)
  rw [past_pref] at he; linarith

theorem sq_bound (hu : Universal M) (x : Word) (b : Bool) :
    (prob M b x - 1/2)^2 ≤ 4 * (√(prob M b x) - √(1/2))^2 := by
  have hp : prob M b x ≤ 1 := by
    cases b <;> linarith [probs hu x,prob_pos hu false x,prob_pos hu true x]
  have he : prob M b x - 1/2 = (√(prob M b x) - √(1/2)) * (√(prob M b x) + √(1/2)) := by
    linarith [sq_sqrt (prob_pos hu b x).le,sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [he,mul_pow,mul_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have ht := add_le_add (sqrt_le_one.mpr hp) (sqrt_le_one.mpr (by norm_num : (1:ℝ)/2 ≤ 1))
  nlinarith [show 0 ≤ √(prob M b x) + √((1:ℝ)/2) by positivity]

theorem finite_sq (hu : Universal M) (hs : Summable (fun n => loss M (pref α n))) :
    Summable (fun n => (prob M false (pref α n) - 1/2)^2 + (prob M true (pref α n) - 1/2)^2) := by
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ (hs.mul_left 4)
  intro n
  simp only [loss,mul_add]
  exact add_le_add (sq_bound hu _ false) (sq_bound hu _ true)

theorem forecasts (hu : Universal M) (hs : Summable (fun n => loss M (pref α n))) :
    Tendsto (raw M α) atTop (𝓝 (1/2)) ∧ Tendsto (normalized M α) atTop (𝓝 (1/2)) := by
  have lim (b : ℕ → Bool) : Tendsto (fun n => prob M (b n) (pref α n)) atTop (𝓝 (1/2)) := by
    have ht : Summable (fun n => (prob M (b n) (pref α n) - 1/2)^2) := by
      apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ (finite_sq hu hs)
      intro n
      cases b n <;> simp [sq_nonneg]
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Real.dist_eq,sqrt_sq_eq_abs,sqrt_zero] using ht.tendsto_atTop_zero.sqrt
  constructor
  · unfold raw; simpa only [raw,prob,pref_succ] using lim α
  have hn := (lim α).div ((lim (fun _ => false)).add (lim (fun _ => true))) (by norm_num)
  have id (n : ℕ) : normalized M α n = prob M (α n) (pref α n) /
      (prob M false (pref α n) + prob M true (pref α n)) := by
    simp only [normalized,prob,pref_succ,← add_div]
    rw [div_div_div_cancel_right₀ (hu.pos _).ne']
  rw [funext id]
  norm_num at hn
  exact hn

#print axioms super
#print axioms completion
#print axioms finite_loss
#print axioms finite_sq
#print axioms forecasts
end
end UniversalPrior.Hellinger
