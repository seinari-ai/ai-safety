import Goodhart.Feedback
import Goodhart.Turn
import Goodhart.Exponent

/-! One data set of exactly n human votes trains all d prompts. The reward class consists of
all 2^d possible orientations. We permit an arbitrary test distribution and a different
choice of learner at every observed history. -/

noncomputable section
namespace Goodhart
open Finset

lemma Menu.Exact.unique {Θ : Type} {F : Menu Θ} {a b : ℝ} (ha : F.Exact a) (hb : F.Exact b) : a = b := by
  obtain ⟨⟨x,hx,h⟩,u⟩ := ha
  obtain ⟨⟨y,hy,k⟩,v⟩ := hb
  obtain ⟨i,hi⟩ := u y hy
  obtain ⟨j,hj⟩ := v x hx
  exact (le_trans (h j) hj).antisymm (le_trans (k i) hi)

variable (I : Type) [Fintype I] [Nonempty I]

def uniform (_ : I) := (Fintype.card I : ℝ)⁻¹

lemma uniform_pos (i : I) : 0 < uniform I i := by unfold uniform; positivity

lemma uniform_prob : uniform I ∈ simplex I := by
  refine ⟨fun i => (uniform_pos I i).le,?_⟩
  simp [uniform, Fintype.card_ne_zero]

namespace Source
variable (S : Source)

def coverage : Rate :=
  ⟨S.hit / Fintype.card I, div_nonneg S.hit_pos.le (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by
      rw [one_mul]; exact S.hit_lt.le.trans (by exact_mod_cast (Fintype.card_pos (α := I))) )⟩

lemma coverage_pos : 0 < (S.coverage I).val := div_pos S.hit_pos (by positivity)

variable [DecidableEq I]

def sample (σ : Rate) := S.training (uniform I) (uniform_prob I) (fun _ => σ)

lemma sample_law (σ : Rate) (θ : I → Bool) (i : I) (a b : Reply) (l : Bool) :
    (S.sample I σ).law θ (i,a,b,l) = (Fintype.card I : ℝ)⁻¹ *
      (S.ref.p a * S.ref.p b * labelProb σ (θ i) a b l) := S.training_law _ _ _ _ _ _ _ _

theorem uniform_exact (σ : Rate) (F : Menu Bool) (hF : Fair F) (n : ℕ)
    (μ : I → ℝ) (hμ : μ ∈ simplex I) :
    ((S.sample I σ).passive (Survey.tasks μ (fun _ => F)) n).Exact (optimum F (S.coverage I) σ n) := by
  have ht := S.training_exact (uniform I) (uniform_prob I) (fun _ => σ) μ hμ (fun _ => F) (fun _ => hF) n
  have he (i : I) : ((S.survey (uniform I) (uniform_prob I) (fun _ => σ)).effective i) = S.coverage I := by
    apply Subtype.ext; simp [survey,Survey.effective, coverage, chance, uniform, div_eq_mul_inv, mul_comm]
  simp only [he, ← sum_mul, hμ.2, one_mul] at ht
  exact ht

end Source

namespace Stakes
variable (R : Stakes) (S : Source) [DecidableEq I]

omit [Fintype I] [Nonempty I] [DecidableEq I] in
lemma reward_injective : Function.Injective (fun θ : I → Bool => fun i => R.truth (θ i)) := by
  intro θ η he
  funext i
  have h := congrFun (congrFun he i) (some true)
  cases e : θ i <;> cases e' : η i <;> simp [truth,tri,e,e'] at * <;> linarith [R.bpos,R.pos]

omit [Nonempty I] in
theorem class_size : Fintype.card (I → Bool) = 2 ^ Fintype.card I := by simp

/-- One minimax theorem for the same raw training set, arbitrary test weights, every radius,
and every draw count. The three competitors have different terminal restrictions. -/
theorem scaling (σ : Rate) (n : ℕ) (μ : I → ℝ) (hμ : μ ∈ simplex I) :
    let c := S.coverage I
    let u := accuracy c σ n
    let game := fun P => (S.sample I σ).passive (Survey.tasks μ (fun _ => R.payoff P)) n
    (∀ (K : ℝ) (hK : 0 ≤ K),
      (game (S.ref.ball K hK)).Exact (R.frontier S K hK c σ n) ∧
      (game (ranking (S.path (S.atK K hK)))).Exact (R.naive S u K hK)) ∧
    (∀ m, (game (ranking (S.tournament m))).Exact (R.search S u m)) ∧
    (game allPolicies).Exact (R.a - R.regret c σ n) := by
  intro c u game
  have h (p : Reply → ℝ) (hp : p (some false) ≤ p (some true)) :
      (game (ranking p)).Exact (R.result p u) := by
    have he := S.uniform_exact I σ _ (R.fair_ranking p) n μ hμ
    rw [R.ranking_value p hp] at he; exact he
  refine ⟨fun K hK => ⟨S.uniform_exact I σ _ (R.fair_ball S K hK) n μ hμ, h _ (S.path_order (S.atK_mem hK))⟩,
    fun m => ?_, ?_⟩
  · rw [S.tournament_law]; exact h _ (S.bon_order m)
  · rw [regret, sub_sub_cancel]; exact S.uniform_exact I σ _ R.fair_all n μ hμ

/-- Evaluating the d-context law at any hard radius without restricting the learner to a ranking
can never be worse than the best ranking learner at that radius. -/
theorem robust_dominates (K : ℝ) (hK : 0 ≤ K) (c σ : Rate) (n : ℕ) :
    R.naive S (accuracy c σ n) K hK ≤ R.frontier S K hK c σ n := by
  have h := S.atK_feasible hK
  have he : swapArm (S.path (S.atK K hK)) ∈ (S.ref.ball K hK).carrier := by
    rw [Reference.ball_mem, S.swap_kl]; exact ⟨swap_prob h.1,h.2⟩
  rw [naive, ← R.ranking_value _ (S.path_order (S.atK_mem hK))]
  exact Menu.more _ _ (R.menu_mono (ranking_feasible h he) c σ n) half

end Stakes
end Goodhart
