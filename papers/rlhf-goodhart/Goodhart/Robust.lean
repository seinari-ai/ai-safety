import Goodhart.TiltSolver
import Goodhart.Uniform

/-! An explicit pessimistic decision rule. The ambiguity ball is centered on the hard
likelihood prediction. Its radius is the posterior error of that prediction at equal prior.
We prove a saddle certificate at every history, including ties and impossible histories. -/

noncomputable section
namespace Goodhart.Stakes
open Finset
variable (R : Stakes) (S : Source) (K : ℝ) (hK : 0 ≤ K)

/-- Unnormalized ambiguity set. For x ≥ y, it is exactly the total variation ball of
radius y/(x+y) about the true-label point mass, multiplied by x+y. Reverse for x < y. -/
def Ambiguous (x y u v : ℝ) := 0 ≤ u ∧ 0 ≤ v ∧ u+v = x+y ∧ (if y ≤ x then v ≤ y else u ≤ x)

lemma ambiguity_center {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Ambiguous x y (if y ≤ x then x+y else 0) (if y ≤ x then 0 else x+y) := by
  unfold Ambiguous; split <;> simp [hx,hy,add_nonneg hx hy]

lemma ambiguity_boundary {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Ambiguous x y x y := by
  simp [Ambiguous,hx,hy]

/-- A policy whose larger risky mass agrees with the likelihood test. -/
def Ordered (x y : ℝ) (p : Reply → ℝ) :=
  if y ≤ x then p (some false) ≤ p (some true) else p (some true) ≤ p (some false)

open scoped Classical
def orient (x y : ℝ) (p : Reply → ℝ) := if Ordered x y p then p else swapArm p

lemma oriented (x y : ℝ) (p : Reply → ℝ) : Ordered x y (orient x y p) := by
  unfold orient Ordered
  split <;> split <;> simp_all [swapArm,tri] <;> linarith

lemma orient_mem (x y : ℝ) {p} (hp : p ∈ (S.ref.ball K hK).carrier) :
    orient x y p ∈ (S.ref.ball K hK).carrier := by
  unfold orient; split
  · exact hp
  · rw [Reference.ball_mem, S.swap_kl]; exact ⟨swap_prob hp.1,hp.2⟩

lemma score_swap (x y : ℝ) (p : Reply → ℝ) :
    dot (R.score x y) p - dot (R.score x y) (swapArm p) =
    (R.a+R.b)*(x-y)*(p (some true)-p (some false)) := by
  simp [tri_dot,score,swapArm,tri]; ring

lemma orient_better (x y : ℝ) (p : Reply → ℝ) :
    dot (R.score x y) p ≤ dot (R.score x y) (orient x y p) := by
  unfold orient
  split
  · exact le_rfl
  next h =>
    rw [← sub_nonpos,score_swap,mul_assoc]
    apply mul_nonpos_of_nonneg_of_nonpos (add_pos R.pos R.bpos).le
    unfold Ordered at h
    split at h
    next he => exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he) (sub_nonpos.mpr (le_of_not_ge h))
    next he => exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge he)) (sub_nonneg.mpr (le_of_not_ge h))

/-- Compute the pessimistic response from likelihoods alone. -/
def protect (x y : ℝ) := orient x y (S.ref.solve (R.score x y) K hK)

lemma protect_spec (x y : ℝ) : R.protect S K hK x y ∈ (S.ref.ball K hK).carrier ∧
    dot (R.score x y) (R.protect S K hK x y) = (R.payoff (S.ref.ball K hK)).value (vec x y) := by
  have h := S.ref.solution (R.score x y) K hK
  have hp := orient_mem S K hK x y h.1
  rw [posterior]
  exact ⟨hp,((S.ref.ball K hK).le_value _ hp).antisymm (h.2.symm.trans_le (R.orient_better _ _ _))⟩

lemma worst {x y u v : ℝ} {p : Reply → ℝ} (h : Ordered x y p) (h' : Ambiguous x y u v) :
    dot (R.score x y) p ≤ dot (R.score u v) p := by
  obtain ⟨_,_,e,he⟩ := h'
  have hv : v = x+y-u := by linarith
  have eq : dot (R.score u v) p - dot (R.score x y) p =
      (R.a+R.b)*((u-x)*(p (some true)-p (some false))) := by
    simp [score,tri,tri_dot,hv]; ring
  rw [← sub_nonneg,eq]
  apply mul_nonneg (add_pos R.pos R.bpos).le
  unfold Ordered at h
  split at he <;> rename_i hh <;> simp only [hh, if_true, if_false] at h
  · exact mul_nonneg (by linarith) (sub_nonneg.mpr h)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he) (sub_nonpos.mpr h)

/-- Every competitor loses to this policy against some member of the ball. The policy
itself attains the same certificate against every member. The adversary is explicit. -/
theorem robust_saddle {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let P := S.ref.ball K hK
    let p := R.protect S K hK x y
    let val := (R.payoff P).value (vec x y)
    p ∈ P.carrier ∧ (∀ u v, Ambiguous x y u v → val ≤ dot (R.score u v) p) ∧
      ∀ q ∈ P.carrier, ∃ u v, Ambiguous x y u v ∧ dot (R.score u v) q ≤ val := by
  obtain ⟨hm,he⟩ := R.protect_spec S K hK x y
  exact ⟨hm,fun u v h => he.symm.trans_le (R.worst (oriented _ _ _) h),fun q hq =>
    ⟨x,y,ambiguity_boundary hx hy,by rw [posterior]; exact (S.ref.ball K hK).le_value _ hq⟩⟩

/-- Apply the same rule after every history; only the likelihood vector changes. -/
def deploy (c σ : Rate) : ℕ → (Bool → ℝ) → Bool → ℝ
  | 0,w => fun t => dot (R.protect S K hK (w true) (w false)) (R.truth t)
  | n+1,w => (signal c σ).run fun z => deploy c σ n ((signal c σ).update w z)

theorem deploy_spec (c σ : Rate) (n : ℕ) (w : Bool → ℝ) :
    let F := (signal c σ).passive (R.payoff (S.ref.ball K hK)) n
    R.deploy S K hK c σ n w ∈ F.carrier ∧ dot w (R.deploy S K hK c σ n w) = F.value w := by
  induction n generalizing w with
  | zero =>
    rw [← vec_eta w]
    obtain ⟨hp,he⟩ := R.protect_spec S K hK (w true) (w false)
    refine ⟨⟨_,hp,rfl⟩,?_⟩
    rw [Channel.passive, ← he]
    simp [deploy,tri_dot,score,truth,tri,vec_dot]; ring
  | succ n ih =>
    simp only [deploy,Channel.passive_succ,Channel.dot_run]
    exact ⟨⟨_,fun z => (ih _).1,rfl⟩, sum_congr rfl fun z _ => (ih _).2⟩

/-- Randomly relabel the two actions before training and undo that relabelling at deployment.
This is an equalizer, with the matching lower bound over the entire KL ball. -/
theorem robust_minimax (c σ : Rate) (n : ℕ) :
    let F := (signal c σ).passive (R.payoff (S.ref.ball K hK)) n
    let z := dot half (R.deploy S K hK c σ n half)
    z = R.frontier S K hK c σ n ∧ (fun _ => z) ∈ F.carrier ∧ ∀ x ∈ F.carrier, ∃ t, x t ≤ z := by
  obtain ⟨hm,he⟩ := R.deploy_spec S K hK c σ n half
  exact ⟨he,((R.fair_ball S K hK).passive c σ n).constant hm,by rw [he]; exact (R.frontier_exact S K hK c σ n).2⟩

end Goodhart.Stakes
