import Pure.UniversalPrior.EffectiveTest
import Pure.UniversalPrior.LeftCE

/-! Lattimore–Hutter, journal §7, question 1. The definitions below use
strict multiplicative domination (p. 4), the fair-coin randomness criterion
(3) and the posterior of the bit actually seen. `n` is the length of its
past, so the first trial has index zero. -/
namespace UniversalPrior
open Filter
open scoped Topology Classical

/-- Strict universality in the paper, including comparison with zero masses. -/
def Universal (M : Word → ℝ) : Prop := Semimeasure M ∧ LowerCut M ∧
  ∀ S, Semimeasure S → LowerCut S → ∃ c : ℝ, 0 < c ∧ ∀ x, c * S x < M x

def FairRandom (M : Word → ℝ) (α : ℕ → Bool) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c < (1 / (2:ℝ)^n) / M (pref α n)

variable {M : Word → ℝ} {α : ℕ → Bool}

theorem universal_iff : Universal M ↔ Semimeasure M ∧ Lower M ∧ DominantM M := by
  constructor
  · rintro ⟨hm,hl,hd⟩
    refine ⟨hm,hl.lower hm.nonneg,fun S hs he => ?_⟩
    obtain ⟨c,hc,h⟩ := hd S hs he.cut
    exact ⟨c,hc,fun x => (h x).le⟩
  · rintro ⟨hm,hl,hd⟩
    refine ⟨hm,hl.cut,fun S hs he => ?_⟩
    obtain ⟨c,hc,h⟩ := hd S hs (he.lower hs.nonneg)
    refine ⟨c/2,by positivity,fun x => ?_⟩
    have hp := hd.toDominant.pos x
    unfold ratio at hp
    have hpos := pos_of_mul_pos_right hp (by positivity)
    linarith [h x]

theorem fairRandom_iff (hu : Universal M) : FairRandom M α ↔ Random α := by
  obtain ⟨hm,hl,hd⟩ := universal_iff.mp hu
  refine ⟨?_,fun h => h.fair_lower hm hl hd⟩
  rintro ⟨c,hc,h⟩
  apply hd.toDominant.random
  refine ⟨1/c, fun n => ?_⟩
  have he := h n
  rw [div_div] at he
  apply (le_div_iff₀' hc).mpr
  have hp := hd.toDominant.pos (pref α n)
  simpa [ratio, pref] using ((lt_div_iff₀ (by simpa [ratio,pref] using hp)).mp he).le

/-- The affine counting certificate implies a genuinely positive liminf. -/
theorem positive_frequency {P : ℕ → Prop} [DecidablePred P] {B K : ℕ}
    (h : ∀ n, n ≤ B * (((Finset.range n).filter P).card + K)) :
    0 < liminf (fun n : ℕ => (((Finset.range n).filter P).card : ℝ) / n) atTop := by
  have hb : 0 < B := Nat.pos_of_ne_zero fun he => by simpa [he] using h 1
  refine lt_of_lt_of_le (show (0:ℝ) < 1 / (2 * B) by positivity) (le_liminf_of_le ?_ ?_)
  · apply isCoboundedUnder_ge_of_le _ (x := 1)
    intro n
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast (Finset.card_filter_le _ P).trans_eq (Finset.card_range n)
  · filter_upwards [eventually_ge_atTop (2 * (B*K) + 1)] with n hn
    have hn' : 0 < n := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h' := h n
    rw [Nat.mul_add] at h'
    rw [mul_comm _ (2 * (B:ℝ)), mul_assoc]
    exact_mod_cast (show n ≤ 2 * (B * ((Finset.range n).filter P).card) by omega)

/-- Both forecasts overshoot by a fixed positive amount on a set of positive
lower density, on one left-c.e. fair-coin Martin-Löf random history. -/
theorem published (hu : Universal M) :
    ∃ α, LeftCE α ∧ FairRandom M α ∧ PassesTests α ∧
      (∃ ε : ℝ, 0 < ε ∧ 0 < liminf (fun n : ℕ =>
        (((Finset.range n).filter (MassErrorAt M α ε)).card : ℝ) / n) atTop) ∧
      ¬ Tendsto (raw M α) atTop (𝓝 (1/2)) ∧ ¬ Tendsto (normalized M α) atTop (𝓝 (1/2)) := by
  obtain ⟨hm,hl,hd⟩ := universal_iff.mp hu
  obtain ⟨α,hce,hr,⟨ε,hε,_,_,count⟩,hraw,hnorm,hfair⟩ :=
    nonconvergence_leftCE hm hl.cut fun S hs he => hd S hs (he.lower hs.nonneg)
  exact ⟨α,hce,hfair,hr.passesTests,⟨ε,hε,positive_frequency count⟩,hraw,hnorm⟩

/-- The answer to §7 question 1 is negative, even without excluding mixtures. -/
theorem question_one : ¬ ∃ M, Universal M ∧ ∀ α, FairRandom M α →
    Tendsto (fun n => M (pref α n ++ [α n]) / M (pref α n)) atTop (𝓝 (1/2)) := by
  rintro ⟨M,hu,h⟩
  obtain ⟨α,_,hfair,_,_,hraw,_⟩ := published hu
  apply hraw
  unfold raw
  simpa only [pref_succ] using h α hfair

#print axioms question_one
#print axioms published
end UniversalPrior
