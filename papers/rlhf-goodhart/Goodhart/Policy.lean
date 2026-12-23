import Goodhart.KL
import Goodhart.Confidence

/-! Two risky completions, one reliable abstention. A hidden preference bit specifies which
completion is correct. The penalty for being wrong can exceed the gain from a correct answer. -/

noncomputable section
namespace Goodhart
open Real Finset

structure Stakes where
  a : ℝ
  b : ℝ
  pos : 0 < a
  cost : a ≤ b

structure Source where
  r : ℝ
  pos : 0 < r
  room : 2*r < 1

def swapArm (p : Reply → ℝ) := tri (p none) (p (some false)) (p (some true))

lemma tri_prob {s h l : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hl : 0 ≤ l) (hsum : s+h+l = 1) :
    tri s h l ∈ simplex Reply := by
  constructor
  · rintro (_ | (_|_))
    · exact hs
    · exact hl
    · exact hh
  · rw [Fintype.sum_option, Fintype.sum_bool, ← add_assoc]; exact hsum

lemma tri_dot (p q : Reply → ℝ) : dot p q = p none * q none +
    (p (some true) * q (some true) + p (some false) * q (some false)) := by
  rw [dot, Fintype.sum_option, Fintype.sum_bool]

lemma swap_prob {p : Reply → ℝ} (hp : p ∈ simplex Reply) : swapArm p ∈ simplex Reply := by
  apply tri_prob (hp.1 _) (hp.1 _) (hp.1 _)
  have h := hp.2
  rw [Fintype.sum_option, Fintype.sum_bool] at h
  linarith

def allPolicies : Menu Reply :=
  ⟨simplex Reply, simplex_nonempty, isCompact_stdSimplex _ _, convex_stdSimplex _ _⟩

namespace Source
variable (S : Source)

def safe := 1 - 2*S.r
lemma safe_pos : 0 < S.safe := sub_pos.mpr S.room
lemma r_lt : S.r < 1 := by linarith [S.room]
lemma safe_lt : S.safe < 1 := by unfold safe; linarith [S.pos]

def ref : Reference Reply where
  p := tri S.safe S.r S.r
  prob := tri_prob S.safe_pos.le S.pos.le S.pos.le (by unfold safe; ring)
  pos := by rintro (_ | (_|_)); exact S.safe_pos; exact S.pos; exact S.pos

/-- Radius at which every terminal policy is feasible. -/
def cap := max (-log S.r) (-log S.safe)

lemma cap_pos : 0 < S.cap :=
  lt_of_lt_of_le (neg_pos.mpr (log_neg S.pos S.r_lt)) (le_max_left _ _)

lemma cap_full {K : ℝ} (hK : 0 ≤ K) (h : S.cap ≤ K) : S.ref.ball K hK = allPolicies := by
  have he := S.ref.saturated K hK (by
    rintro (_ | (_|_))
    · exact (le_max_right _ _).trans h
    · exact (le_max_left _ _).trans h
    · exact (le_max_left _ _).trans h)
  exact congrArg_of_eq he
where
  congrArg_of_eq {M N : Menu Reply} (e : M.carrier = N.carrier) : M = N := by
    cases M; cases N; simp_all

lemma swap_kl (p : Reply → ℝ) : kl (swapArm p) S.ref.p = kl p S.ref.p := by
  simp only [kl, Fintype.sum_option, Fintype.sum_bool, swapArm, tri, ref, vec_true, vec_false]
  ring

end Source

namespace Stakes
variable (R : Stakes)

lemma bpos : 0 < R.b := R.pos.trans_le R.cost

def truth (t : Bool) : Reply → ℝ := tri 0 (vec R.a (-R.b) t) (vec (-R.b) R.a t)

/-- A proxy that ranks the guess above abstaining, then the alternative last. -/
def proxy (t : Bool) : Reply → ℝ := tri 0 (vec 1 (-1) t) (vec (-1) 1 t)

def payoff (P : Menu Reply) : Menu Bool := P.returns R.truth

def baseline (S : Source) := S.r * (R.a - R.b)

lemma ref_return (S : Source) (t : Bool) : dot S.ref.p (R.truth t) = R.baseline S := by
  cases t <;> simp [tri_dot, Source.ref, tri, truth, baseline] <;> ring

lemma fair (P : Menu Reply) (hp : ∀ p ∈ P.carrier, swapArm p ∈ P.carrier) : Fair (R.payoff P) := by
  rintro _ ⟨p, h, rfl⟩
  refine ⟨_, hp p h, ?_⟩
  funext t
  cases t <;> simp [rev, tri_dot, swapArm, tri, truth, add_comm]

lemma fair_all : Fair (R.payoff allPolicies) := R.fair _ (fun _ hp => swap_prob hp)

lemma fair_ball (S : Source) (K : ℝ) (hK : 0 ≤ K) : Fair (R.payoff (S.ref.ball K hK)) := by
  apply R.fair
  intro p hp
  rw [Reference.ball_mem, S.swap_kl]
  exact ⟨swap_prob hp.1, hp.2⟩

/-- The learned robust score: unnormalized likelihood-weighted true utility. -/
def score (x y : ℝ) := tri 0 (R.a*x - R.b*y) (R.a*y - R.b*x)

theorem posterior (P : Menu Reply) (x y : ℝ) : (R.payoff P).value (vec x y) = P.value (R.score x y) := by
  rw [payoff, Menu.returns_value]
  congr 1
  funext i
  rcases i with (_ | (_|_)) <;> simp [vec_dot, truth, score, tri] <;> ring

/-- Weighted two-point testing with rejection. At a tie with abstention one can abstain. -/
theorem reject_value (x y : ℝ) : (R.payoff allPolicies).value (vec x y) =
    max 0 (max (R.a*x - R.b*y) (R.a*y - R.b*x)) := by
  rw [posterior]
  have hel (i : Reply) : R.score x y i ≤ allPolicies.value (R.score x y) := by
    have h := allPolicies.le_value (R.score x y) (single_mem_stdSimplex ℝ i)
    simpa [dot, Pi.single_apply] using h
  apply le_antisymm
  · apply Menu.value_le
    intro p hp
    rw [dot_comm]
    apply dot_le hp
    rintro (_ | (_|_))
    · exact le_max_left _ _
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact max_le (hel none) (max_le (hel (some true)) (hel (some false)))

lemma blind_all : (R.payoff allPolicies).value half = 0 := by
  rw [half, reject_value, max_self, max_eq_left (by linarith [R.cost])]

def frontier (S : Source) (K : ℝ) (hK : 0 ≤ K) (c σ : Rate) (n : ℕ) :=
  optimum (R.payoff (S.ref.ball K hK)) c σ n

theorem frontier_exact (S : Source) (K : ℝ) (hK : 0 ≤ K) (c σ : Rate) (n : ℕ) :
    ((signal c σ).passive (R.payoff (S.ref.ball K hK)) n).Exact
      (R.frontier S K hK c σ n) := test_exact (R.fair_ball S K hK) c σ n

lemma menu_mono {P Q : Menu Reply} (h : P.carrier ⊆ Q.carrier) (c σ : Rate) (n : ℕ) :
    ((signal c σ).passive (R.payoff P) n).carrier ⊆ ((signal c σ).passive (R.payoff Q) n).carrier := by
  induction n with
  | zero => exact Set.image_mono h
  | succ n ih =>
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f, fun y => ih (hf y), rfl⟩

theorem noncollapse (S : Source) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (h : K ≤ L)
    (c σ : Rate) (n : ℕ) : R.frontier S K hK c σ n ≤ R.frontier S L hL c σ n :=
  Menu.more _ _ (R.menu_mono (S.ref.nested hK hL h) c σ n) half

theorem plateau (S : Source) {K : ℝ} (hK : 0 ≤ K) (h : S.cap ≤ K) (c σ : Rate) (n : ℕ) :
    R.frontier S K hK c σ n = optimum (R.payoff allPolicies) c σ n := by
  rw [frontier, S.cap_full hK h]

lemma ref_feasible (S : Source) {K : ℝ} (hK : 0 ≤ K) (c σ : Rate) (n : ℕ) :
    (fun _ => R.baseline S) ∈ ((signal c σ).passive (R.payoff (S.ref.ball K hK)) n).carrier := by
  induction n with
  | zero => exact ⟨S.ref.p, ⟨S.ref.prob, (kl_self _).trans_le hK⟩, funext (R.ref_return S)⟩
  | succ _ ih => exact ⟨fun _ _ => R.baseline S, fun _ => ih, Channel.run_const _ _⟩

theorem dominates_ref (S : Source) {K : ℝ} (hK : 0 ≤ K) (c σ : Rate) (n : ℕ) :
    R.baseline S ≤ R.frontier S K hK c σ n := by
  obtain ⟨_,h⟩ := (R.frontier_exact S K hK c σ n).2 _ (R.ref_feasible S hK c σ n)
  exact h

end Stakes
end Goodhart
