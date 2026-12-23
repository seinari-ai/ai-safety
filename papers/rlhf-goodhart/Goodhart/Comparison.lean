import Goodhart.Allocation

/-! Sharp advantage of active over reference sampling. The raw reference pairs can be
used without information loss. In particular the strict-gain test holds for every choice of
test distribution, any number of prompts and every common noise and abstention cost. -/

noncomputable section
namespace Goodhart
open Finset Function
namespace Cube
variable {I : Type} [Fintype I]

lemma survey_inv {M : Menu (I → Bool)} (h : Invariant M) (D : Survey I) (n : ℕ) :
    Invariant (D.data.passive M n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rintro s _ ⟨g,hg,rfl⟩
    let changeLabel := fun a : I × Reply => (a.1,a.2.map (fun t => t ^^ s a.1))
    refine ⟨fun a => g (changeLabel a) ∘ flip s, fun a => ih s _ (hg _), ?_⟩
    funext θ
    rw [comp_apply,Survey.data_run,Survey.data_run]
    apply sum_congr rfl
    intro i _
    congr 1
    simp only [comp_apply, changeLabel, Survey.localTest, signal, Fintype.sum_option, Fintype.sum_bool,
      tri, Option.map_none, Option.map_some, flip]
    cases s i <;> cases θ i <;> simp <;> ring

variable [DecidableEq I] [Nonempty I]

lemma uniform_passive (S : Source) (μ : I → ℝ) (hμ : μ ∈ simplex I) (F : Menu Bool) (hf : Fair F)
    (σ : Rate) (n : ℕ) :
    (((S.survey (uniform I) (uniform_prob I) (fun _ => σ)).data.passive
      (Survey.tasks μ (fun _ => F)) n).value (uniform (I → Bool))) = optimum F (S.coverage I) σ n := by
  have h := S.uniform_exact I σ F hf n μ hμ
  have h' : ((S.survey (uniform I) (uniform_prob I) (fun _ => σ)).data.passive
      (Survey.tasks μ (fun _ => F)) n).Exact (optimum F (S.coverage I) σ n) := by
    unfold Menu.Exact Source.sample Source.training at h
    rw [Channel.tagged_eq I _ _ decode S.decode_expand] at h; exact h
  exact (survey_inv (tasks_inv μ _ (fun _ => hf)) _ _).exact.unique h'

variable (S : Source) (μ : I → ℝ) (F : Menu Bool) (σ : Rate)

def interactive (n : ℕ) :=
  bellman (ask (fun _ => σ)) (Survey.tasks μ (fun _ => F)) n (uniform (I → Bool))

theorem bounds (hμ : μ ∈ simplex I) (hf : Fair F) (n : ℕ) :
    optimum F (S.coverage I) σ n ≤ (1-S.hit)^n * F.value half +
      (1-(1-S.hit)^n) * interactive μ F σ n ∧
    interactive μ F σ n ≤ optimum F certain σ n := by
  let D := S.survey (uniform I) (uniform_prob I) (fun _ => σ)
  let M := Survey.tasks μ (fun _ => F)
  let w := uniform (I → Bool)
  have hb : blank D = 1-S.hit := by
    change (∑ i, uniform I i * (1-S.hit)) = _
    rw [← sum_mul, (uniform_prob I).2, one_mul]
  have ha : (active (ask D.noise) M n).value w = interactive μ F σ n := active_value _ _ _ _
  have h₀ : M.value w = F.value half := uniform_passive S μ hμ F hf σ 0
  have he : (D.data.passive M n).value w = optimum F (S.coverage I) σ n := uniform_passive S μ hμ F hf σ n
  constructor
  · have h := offline_bound M D n w
    rwa [hb, ha, h₀, he] at h
  · have hv : valid (fun _ : I => half) := fun _ => half_prob.1
    unfold interactive; rw [uniform_joint]
    apply le_trans (all_queries_bound _ _ _ hμ _ hv)
    rw [cost_half, ← sum_mul, hμ.2, one_mul]

/-- The same one-context test controls the strict preference for adaptively chosen prompts
at every terminal restriction, including per-prompt KL balls. -/
theorem gain (hμ : μ ∈ simplex I) (hf : Fair F) (n : ℕ) :
    optimum F (S.coverage I) σ n < interactive μ F σ n ↔ F.value half < optimum F certain σ n := by
  obtain ⟨hl,hu⟩ := bounds S μ F σ hμ hf n
  have he : F.value half ≤ optimum F (S.coverage I) σ n := V_base _ _ _ _ _ _
  constructor
  · intro h; exact (he.trans_lt h).trans_le hu
  · intro h
    have ho : F.value half < optimum F (S.coverage I) σ n :=
      lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (pow_pos (S.coverage_pos I) n) (sub_pos.mpr h)))
        (V_all_hits F (S.coverage I) σ n _ _)
    have hp := pow_pos (sub_pos.mpr S.hit_lt) n
    have hq := pow_le_one₀ (sub_nonneg.mpr S.hit_lt.le) (sub_le_self _ S.hit_pos.le) (n := n)
    by_contra! hn
    linarith [mul_lt_mul_of_pos_left ho hp, mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hq)]

/-- With free terminal abstention, the active gain is exactly the odds test, regardless of d.
Frequency and dimension still control the *size* of the improvement through the exact values. -/
theorem ready_iff (hμ : μ ∈ simplex I) (R : Stakes) (hs : σ.val ≤ 1-σ.val) (n : ℕ) :
    optimum (R.payoff allPolicies) (S.coverage I) σ n < interactive μ (R.payoff allPolicies) σ n ↔
      R.b * σ.val^n < R.a * (1-σ.val)^n := by
  rw [gain S μ _ σ hμ R.fair_all, R.blind_all, R.full_iff σ hs]; rfl

end Cube
end Goodhart
