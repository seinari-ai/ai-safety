import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Sion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Public debate, hidden truth

`W` names persistent worlds, not histories. An arena is a public finite game
form. The verifier chooses at `pick`; at `hear` it observes a bit. The law is
chosen in the current world's interval *at this particular history*. This
includes prescribed truthful replies, unconstrained strategic replies, noisy
judgments and public chance. Neither a verifier plan nor a verdict can read W.
-/
noncomputable section
namespace Debate
open Set

abbrev Coin := Icc (0 : ℝ) 1

def zero : Coin := ⟨0, le_rfl, zero_le_one⟩
def one : Coin := ⟨1, zero_le_one, le_rfl⟩
def half : Coin := ⟨1/2, by norm_num, by norm_num⟩

def avg (p a b : ℝ) : ℝ := p * a + (1-p) * b

lemma avg_mono {p a b c d : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (ha : a ≤ c) (hb : b ≤ d) :
    avg p a b ≤ avg p c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha hp.1)
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp.2))

@[simp] lemma avg_same (p a : ℝ) : avg p a a = a := by unfold avg; ring

lemma avg_bounds {p a b : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) : avg p a b ∈ Icc (0:ℝ) 1 := by
  simpa using And.intro (avg_mono hp ha.1 hb.1) (avg_mono hp ha.2 hb.2)

structure Band where
  lo : ℝ
  hi : ℝ
  left : 0 ≤ lo
  ordered : lo ≤ hi
  right : hi ≤ 1

namespace Band

def fixed (p : Coin) : Band := ⟨p,p,p.2.1,le_rfl,p.2.2⟩
def free : Band := ⟨0,1,le_rfl,zero_le_one,le_rfl⟩
def allows (I : Band) := Icc I.lo I.hi

variable (I : Band)
lemma low : I.lo ∈ I.allows := ⟨le_rfl, I.ordered⟩
lemma high : I.hi ∈ I.allows := ⟨I.ordered, le_rfl⟩
lemma bounds {p : ℝ} (hp : p ∈ I.allows) : p ∈ Icc (0:ℝ) 1 :=
  ⟨I.left.trans hp.1, hp.2.trans I.right⟩

def worst (x y : ℝ) := max (avg I.lo x y) (avg I.hi x y)

lemma le_worst {p : ℝ} (hp : p ∈ I.allows) (x y : ℝ) : avg p x y ≤ I.worst x y := by
  rcases le_total x y with h | h
  · apply le_max_of_le_left
    unfold avg
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr h)]
  · apply le_max_of_le_right
    unfold avg
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr h)]

lemma attains (x y : ℝ) : ∃ p ∈ I.allows, avg p x y = I.worst x y := by
  rcases le_total (avg I.lo x y) (avg I.hi x y) with h | h
  · exact ⟨_,I.high,(max_eq_right h).symm⟩
  · exact ⟨_,I.low,(max_eq_left h).symm⟩

end Band

inductive Arena (W : Type) where
  | pay (loss : W → Coin)
  | pick (l r : Arena W)
  | hear (law : W → Band) (yes no : Arena W)

namespace Arena
variable {W : Type}

/-- Behavioral plan on the public tree. Coin outcomes choose public branches. -/
inductive Plan : Arena W → Type where
  | done {f} : Plan (.pay f)
  | mix {l r} (p : Coin) (s : Plan l) (t : Plan r) : Plan (.pick l r)
  | follow {I l r} (s : Plan l) (t : Plan r) : Plan (.hear I l r)

/-- A behavioral opponent can know the world and adapt on *both* branches. -/
inductive Play (w : W) : Arena W → Type where
  | done {f} : Play w (.pay f)
  | see {l r} (s : Play w l) (t : Play w r) : Play w (.pick l r)
  | send {I : W → Band} {l r} (p : ℝ) (hp : p ∈ (I w).allows)
      (s : Play w l) (t : Play w r) : Play w (.hear I l r)

variable {g l r : Arena W}

def loss (w : W) : {g : Arena W} → Plan g → Play w g → ℝ
  | .pay f, .done, .done => f w
  | .pick _ _, .mix p s t, .see u v => avg p (loss w s u) (loss w t v)
  | .hear _ _ _, .follow s t, .send p _ u v => avg p (loss w s u) (loss w t v)

def risk : {g : Arena W} → Plan g → W → ℝ
  | .pay f, .done, w => f w
  | .pick _ _, .mix p s t, w => avg p (risk s w) (risk t w)
  | .hear I _ _, .follow s t, w => (I w).worst (risk s w) (risk t w)

lemma loss_le (w : W) (s : Plan g) (u : Play w g) : loss w s u ≤ risk s w := by
  induction s with
  | done => cases u; exact le_rfl
  | mix p s t ih jh =>
    cases u with | see x y => exact avg_mono p.2 (ih x) (jh y)
  | @follow I l r s t ih jh =>
    cases u with | send p hp x y =>
      exact (avg_mono ((I w).bounds hp) (ih x) (jh y)).trans ((I w).le_worst hp _ _)

lemma worst_play (w : W) (s : Plan g) : ∃ u : Play w g, loss w s u = risk s w := by
  induction s with
  | done => exact ⟨.done,rfl⟩
  | mix p s t ih jh =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := jh
    exact ⟨.see x y, by simp only [loss, risk, hx, hy]⟩
  | @follow I l r s t ih jh =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := jh
    obtain ⟨p,hp,h⟩ := (I w).attains (risk s w) (risk t w)
    exact ⟨.send p hp x y, by simp only [loss, risk, hx, hy, h]⟩

lemma risk_bounds (s : Plan g) (w : W) : risk s w ∈ Icc (0:ℝ) 1 := by
  induction s with
  | @done f => exact (f w).2
  | mix p _ _ ih jh => exact avg_bounds p.2 ih jh
  | @follow I l r s t ih jh =>
    obtain ⟨p,hp,h⟩ := (I w).attains (risk s w) (risk t w)
    rw [risk, ← h]
    exact avg_bounds ((I w).bounds hp) ih jh

def defaultPlan : (g : Arena W) → Plan g
  | .pay _ => .done
  | .pick l r => .mix half (defaultPlan l) (defaultPlan r)
  | .hear _ l r => .follow (defaultPlan l) (defaultPlan r)

/-- A common plan, chosen before the hidden state, guaranteed against every play. -/
def Meets (g : Arena W) (b : W → ℝ) : Prop :=
  ∃ s : Plan g, ∀ w, ∀ u : Play w g, loss w s u ≤ b w

theorem meets_iff (g : Arena W) (b : W → ℝ) : g.Meets b ↔ ∃ s : Plan g, risk s ≤ b := by
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s, fun w => ?_⟩
    obtain ⟨u,hu⟩ := worst_play w s
    exact hu ▸ h w u
  · rintro ⟨s,h⟩
    exact ⟨s, fun w u => (loss_le w s u).trans (h w)⟩

/-- Two-sided classification. `true` means the challenged claim is true. -/
def decide (truth : W → Bool) : Arena W :=
  .pick (.pay fun w => if truth w then zero else one)
        (.pay fun w => if truth w then one else zero)

/-- Referral is a third action, charged in each world. -/
def review (truth : W → Bool) (charge : W → Coin) : Arena W :=
  .pick (decide truth) (.pay charge)

/-- In the true world the proponent answers as specified; in the other
world the challenger does. A deceptive speaker can randomize arbitrarily. -/
def statement (truth : W → Bool) (speaker : Bool) (honest : W → Bool) (l r : Arena W) : Arena W :=
  .hear (fun w => if truth w = speaker then Band.fixed (if honest w then one else zero)
                  else Band.free) l r

end Arena
end Debate
