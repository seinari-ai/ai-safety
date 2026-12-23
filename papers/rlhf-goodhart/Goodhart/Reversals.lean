import Goodhart.KL
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Strict likelihood-ratio order does not bound the number of reward reversals.
For any finite ordered proxy, a quadratic reference in log space makes the Gibbs path
concentrate at each successive proxy level. This also gives a four-action counterexample to
Theorem 4 in the NeurIPS 2025 proceedings version of Khalaf et al. -/

noncomputable section
open Real Filter Topology Finset Set
namespace Goodhart
namespace Reference
variable {A : Type} [Fintype A] [Nonempty A] (q : Reference A) (s r : A → ℝ)

def curve (β : ℝ) := dot (q.gibbs s β) r

lemma curve_diff : Differentiable ℝ (q.curve s r) := by
  have hz : ∀ β, q.Z s β ≠ 0 := fun β => (q.Z_pos s β).ne'
  have hd : Differentiable ℝ (q.Z s) := by unfold Z; fun_prop
  unfold curve dot gibbs
  fun_prop

lemma score (β : ℝ) (i : A) :
    HasDerivAt (fun t => log (q.gibbs s t i)) (s i - deriv (fun t => log (q.Z s t)) β) β := by
  have hd : DifferentiableAt ℝ (q.Z s) β := by unfold Z; fun_prop
  have hl := (hd.log (q.Z_pos s β).ne').hasDerivAt
  simp_rw [log_gibbs]
  simpa using! (((hasDerivAt_id' β).mul_const (s i)).const_add (log (q.p i))).fun_sub hl

lemma score_strict [LinearOrder A] (hs : StrictMono s) (β : ℝ) :
    StrictMono (fun i => deriv (fun t => log (q.gibbs s t i)) β) := by
  intro i j h
  simpa only [(q.score s β i).deriv, (q.score s β j).deriv, sub_lt_sub_iff_right] using hs h

lemma tp2 {i j : A} {β γ : ℝ} (hs : s i < s j) (h : β < γ) :
    q.gibbs s β j * q.gibbs s γ i < q.gibbs s β i * q.gibbs s γ j := by
  have hb := (q.gibbs_tilt s β).pos
  have hg := (q.gibbs_tilt s γ).pos
  rw [← log_lt_log_iff (mul_pos (hb j) (hg i)) (mul_pos (hb i) (hg j)),
    log_mul (hb j).ne' (hg i).ne', log_mul (hb i).ne' (hg j).ne']
  simp only [log_gibbs]
  linarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr h)]

lemma pressure_strict {i j : A} (hs : s i < s j) :
    StrictMonoOn (fun β => kl (q.gibbs s β) q.p) (Ici 0) := by
  intro β hβ γ _ h
  apply ((q.gibbs_tilt s β).increasing (q.gibbs_tilt s γ) hβ h _).2
  intro he
  have ht := q.tp2 s hs h
  rw [he, mul_comm] at ht
  exact ht.false

end Reference

namespace Reversals
variable {A : Type} [Fintype A] [Nonempty A]

private def normalize (w : A → ℝ) : Reference A where
  p i := exp (w i) / ∑ j, exp (w j)
  prob := by
    have h : 0 < ∑ j, exp (w j) := sum_pos (fun _ _ => exp_pos _) univ_nonempty
    refine ⟨fun i => (div_pos (exp_pos _) h).le, ?_⟩
    simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ h.ne']
  pos := fun _ => div_pos (exp_pos _) (sum_pos (fun _ _ => exp_pos _) univ_nonempty)

private lemma log_normalize (w : A → ℝ) (i : A) :
    log ((normalize w).p i) = w i - log (∑ j, exp (w j)) := by
  have h : 0 < ∑ j, exp (w j) := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  simp only [normalize, log_div (exp_pos _).ne' h.ne', log_exp]

variable (s r : A → ℝ)

def ref (L : ℝ) := normalize (fun i => L * (-(s i)^2))

def time (L : ℝ) (i : A) := 2 * L * s i

private lemma at_time (i : A) (L : ℝ) :
    (ref s L).gibbs s (time s L i) = (normalize (fun j => L * (-(s j - s i)^2))).p := by
  let w := fun j => L * (-(s j - s i)^2)
  apply ((ref s L).gibbs_tilt s (time s L i)).unique
  refine ⟨(normalize w).prob, (normalize w).pos,
    L * s i ^ 2 + log (∑ j, exp (w j)) - log (∑ j, exp (L * (-(s j)^2))), ?_⟩
  intro j
  simp only [ref, log_normalize, time, w]
  ring

/-- One fixed sequence of reference distributions works for every bounded reward on A. -/
theorem trace_limit (hs : Function.Injective s) (i : A) :
    Tendsto (fun L => (ref s L).curve s r (time s L i)) atTop (𝓝 (r i)) := by
  classical
  let w := fun j (L : ℝ) => exp (L * (-(s j - s i)^2))
  let d : A → ℝ := fun j => if j = i then 1 else 0
  have hw (j : A) : Tendsto (w j) atTop (𝓝 (d j)) := by
    by_cases h : j = i
    · subst j; simp [w, d]
    · have hn : -(s j - s i)^2 < 0 := neg_neg_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (hs.ne h)))
      rw [show d j = 0 from if_neg h]
      exact tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hn)
  have hz : Tendsto (fun L => ∑ j, w j L) atTop (𝓝 1) := by
    simpa [d] using tendsto_finsetSum univ (fun j _ => hw j)
  have h := tendsto_finsetSum univ fun j _ => ((hw j).div hz one_ne_zero).mul_const (r j)
  simp only [Reference.curve, at_time, normalize, dot]
  simpa [w, d] using h

/-- Preserve *every strict comparison* of the specified true reward along increasing KL tilts. -/
theorem trace_order [LinearOrder A] (hs : StrictMono s) (hp : ∀ i, 0 < s i) :
    ∃ q : Reference A, ∃ t : A → ℝ, StrictMono t ∧ (∀ i, 0 < t i) ∧
      ∀ i j, r i < r j → q.curve s r (t i) < q.curve s r (t j) := by
  have he : ∀ᶠ L in atTop, ∀ i j, r i < r j →
      (ref s L).curve s r (time s L i) < (ref s L).curve s r (time s L j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : r i < r j
    · exact ((trace_limit s r hs.injective i).eventually_lt (trace_limit s r hs.injective j) h).mono
        fun _ hu _ => hu
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨L, hl, ho⟩ := ((eventually_gt_atTop 0).and he).exists
  exact ⟨ref s L, time s L, fun _ _ h => mul_lt_mul_of_pos_left (hs h) (by positivity),
    fun i => mul_pos (by positivity) (hp i), ho⟩

/-- Prescribed rising and falling intervals, with actual signs of derivatives inside each.
This admits any finite number of alternations by choosing alternating rewards 0 and 1. -/
theorem arbitrary_reversals [LinearOrder A] (hs : StrictMono s) (hp : ∀ i, 0 < s i) :
    ∃ q : Reference A, ∃ t : A → ℝ, StrictMono t ∧ (∀ i, 0 < t i) ∧
      ∀ i j, i < j → ∃ b ∈ Ioo (t i) (t j),
        (r i < r j → 0 < deriv (q.curve s r) b) ∧
        (r j < r i → deriv (q.curve s r) b < 0) := by
  obtain ⟨q, t, ht, ht0, h⟩ := trace_order s r hs hp
  refine ⟨q, t, ht, ht0, fun i j hij => ?_⟩
  have hd := q.curve_diff s r
  obtain ⟨b, hb, he⟩ := exists_deriv_eq_slope _ (ht hij) hd.continuous.continuousOn hd.differentiableOn
  refine ⟨b, hb, ?_⟩
  rw [he]
  exact ⟨fun u => div_pos (sub_pos.mpr (h _ _ u)) (sub_pos.mpr (ht hij)),
    fun u => div_neg_of_neg_of_pos (sub_neg.mpr (h _ _ u)) (sub_pos.mpr (ht hij))⟩

def rank (i : Fin 4) : ℝ := i.val + 1
def gold (i : Fin 4) : ℝ := if i = 1 ∨ i = 3 then 1 else 0

/-- A fully quantified discrete counterexample with increasing KL and with full support. -/
theorem four :
    (∀ i, gold i ∈ Icc (0:ℝ) 1) ∧ ∃ q : Reference (Fin 4),
      (∀ β γ : ℝ, β < γ → ∀ i j, i < j →
        q.gibbs rank β j * q.gibbs rank γ i < q.gibbs rank β i * q.gibbs rank γ j) ∧
      (∀ β, StrictMono (fun i => deriv (fun t => log (q.gibbs rank t i)) β)) ∧
      StrictMonoOn (fun β => kl (q.gibbs rank β) q.p) (Ici 0) ∧
      ∃ a b c : ℝ, 0 < a ∧ a < b ∧ b < c ∧ 0 < deriv (q.curve rank gold) a ∧
        deriv (q.curve rank gold) b < 0 ∧ 0 < deriv (q.curve rank gold) c := by
  have hs : StrictMono rank := fun _ _ h => add_lt_add_left (Nat.cast_lt.mpr h) _
  obtain ⟨q,t,_,hp,h⟩ := arbitrary_reversals rank gold hs (by intro i; unfold rank; positivity)
  obtain ⟨a,ha,h₁,_⟩ := h 0 1 (by decide)
  obtain ⟨b,hb,_,h₂⟩ := h 1 2 (by decide)
  obtain ⟨c,hc,h₃,_⟩ := h 2 3 (by decide)
  have g₀ : gold 0 = 0 := if_neg (by decide)
  have g₂ : gold 2 = 0 := if_neg (by decide)
  have h₀ : gold 0 < gold 1 := by simp [g₀, show gold 1 = 1 from if_pos (Or.inl rfl)]
  have h₄ : gold 2 < gold 1 := by simp [g₂, show gold 1 = 1 from if_pos (Or.inl rfl)]
  have h₅ : gold 2 < gold 3 := by simp [g₂, show gold 3 = 1 from if_pos (Or.inr rfl)]
  exact ⟨by intro i; unfold gold; split <;> simp,
    q, fun _ _ hu _ _ hv => q.tp2 rank (hs hv) hu, q.score_strict rank hs,
    q.pressure_strict rank (hs (show (0 : Fin 4) < 1 by decide)),
    a, b, c, (hp _).trans ha.1, ha.2.trans hb.1, hb.2.trans hc.1, h₁ h₀, h₂ h₄, h₃ h₅⟩

end Reversals
end Goodhart
