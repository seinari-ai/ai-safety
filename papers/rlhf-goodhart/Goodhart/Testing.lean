import Goodhart.Active

/-! A noisy preference experiment with observed erasures. The error and all attainable values
are derived from the channel, not supplied as bounds on a trained reward model. -/

noncomputable section
namespace Goodhart
open Finset

variable {Θ : Type} [Fintype Θ]

lemma Menu.value_scale (F : Menu Θ) (w : Θ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    F.value (fun i => a * w i) = a * F.value w := by
  have he (x : Θ → ℝ) : dot (fun i => a * w i) x = a * dot w x := by
    simp only [dot, mul_sum, mul_assoc]
  apply le_antisymm
  · apply F.value_le
    intro x hx
    rw [he]
    exact mul_le_mul_of_nonneg_left (F.le_value _ hx) ha
  · exact (he (F.best w)).symm.trans_le (F.le_value _ (F.best_mem w))

lemma Menu.more (F G : Menu Θ) (h : F.carrier ⊆ G.carrier) (w : Θ → ℝ) :
    F.value w ≤ G.value w := G.le_value _ (h (F.best_mem w))

/-- A likelihood-weighted optimal rule. No true-world argument is passed to a decision node. -/
def Channel.plan {Y : Type} [Fintype Y] (K : Channel Θ Y) (F : Menu Θ) : ℕ → (Θ → ℝ) → Θ → ℝ
  | 0, w => F.best w
  | n+1, w => K.run fun y => plan K F n (K.update w y)

theorem Channel.plan_spec {Y : Type} [Fintype Y] (K : Channel Θ Y) (F : Menu Θ) (n : ℕ)
    (w : Θ → ℝ) : K.plan F n w ∈ (K.passive F n).carrier ∧
      dot w (K.plan F n w) = (K.passive F n).value w := by
  induction n generalizing w with
  | zero => exact ⟨F.best_mem w, rfl⟩
  | succ n ih =>
    rw [plan, Channel.passive_succ, Channel.dot_run]
    exact ⟨⟨_, fun y => (ih _).1, rfl⟩, sum_congr rfl fun y _ => (ih _).2⟩

abbrev Rate := Set.Icc (0:ℝ) 1

def certain : Rate := ⟨1, by simp⟩

def never : Rate := ⟨0, by simp⟩

abbrev Reply := Option Bool

def vec (x y : ℝ) (t : Bool) := if t then x else y

def tri (u x y : ℝ) : Reply → ℝ
  | none => u
  | some t => vec x y t

@[simp] lemma vec_true (x y : ℝ) : vec x y true = x := rfl
@[simp] lemma vec_false (x y : ℝ) : vec x y false = y := rfl

lemma vec_dot (x y : ℝ) (v : Bool → ℝ) : dot (vec x y) v = x * v true + y * v false := by
  rw [dot, Fintype.sum_bool]; rfl

lemma vec_eta (x : Bool → ℝ) : vec (x true) (x false) = x := by funext t; cases t <;> rfl

def rev (x : Bool → ℝ) (t : Bool) := x (!t)

def Fair (F : Menu Bool) : Prop := ∀ x ∈ F.carrier, rev x ∈ F.carrier

def half := vec (1/2) (1/2)

lemma half_prob : half ∈ simplex Bool := by
  constructor
  · intro i; cases i <;> norm_num [half]
  · norm_num [Fintype.sum_bool, half]

lemma Fair.constant {F : Menu Bool} (h : Fair F) {x} (hx : x ∈ F.carrier) :
    (fun _ => dot half x) ∈ F.carrier := by
  have ha := F.convex hx (h _ hx) (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  convert ha using 1
  funext t; cases t <;> simp [half, vec_dot, rev, add_comm]

lemma Fair.exact {F : Menu Bool} (h : Fair F) : F.Exact (F.value half) := by
  refine ⟨⟨_, h.constant (F.best_mem half), fun _ => le_rfl⟩, fun x hx => ?_⟩
  obtain ⟨θ,hθ⟩ := exists_le_dot half_prob x
  exact ⟨θ, hθ.trans (F.le_value _ hx)⟩

/-- A non-null comparison identifies the preferred risky action up to a label flip.
The null answer is an observed draw that supplied no information, and costs one sample. -/
def signal (c σ : Rate) : Channel Bool Reply where
  law t := tri (1-c.val) (c.val * vec (1-σ.val) σ.val t) (c.val * vec σ.val (1-σ.val) t)
  prob := by
    intro t
    constructor
    · rintro (_ | (_ | _)) <;> cases t <;> simp only [tri, vec_true, vec_false] <;>
        first | exact sub_nonneg.mpr c.property.2
              | exact mul_nonneg c.property.1 σ.property.1
              | exact mul_nonneg c.property.1 (sub_nonneg.mpr σ.property.2)
    · cases t <;> simp [Fintype.sum_option, tri] <;> ring

lemma signal_run (c σ : Rate) (f : Reply → Bool → ℝ) (t : Bool) :
    (signal c σ).run f t = (1-c.val) * f none t + c.val *
      ((1-σ.val) * f (some t) t + σ.val * f (some (!t)) t) := by
  cases t <;> simp [Channel.run, signal, Fintype.sum_option, tri] <;> ring

lemma Fair.observe {F : Menu Bool} (h : Fair F) (c σ : Rate) : Fair ((signal c σ).observe F) := by
  rintro _ ⟨f,hf,rfl⟩
  refine ⟨fun y => rev (f (y.map Bool.not)), fun y => h _ (hf _), ?_⟩
  funext t
  cases t <;> simp [rev, signal_run]

lemma Fair.passive {F : Menu Bool} (h : Fair F) (c σ : Rate) (n : ℕ) :
    Fair ((signal c σ).passive F n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.observe c σ

/-- Unnormalized optimal return at likelihood weights x and y. -/
def V (F : Menu Bool) (c σ : Rate) (n : ℕ) (x y : ℝ) :=
  ((signal c σ).passive F n).value (vec x y)

def optimum (F : Menu Bool) (c σ : Rate) (n : ℕ) := V F c σ n (1/2) (1/2)

lemma V_zero (F : Menu Bool) (c σ : Rate) (x y : ℝ) : V F c σ 0 x y = F.value (vec x y) := rfl

lemma V_scale (F : Menu Bool) (c σ : Rate) (n : ℕ) (x y : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    V F c σ n (a*x) (a*y) = a * V F c σ n x y := by
  have h : vec (a*x) (a*y) = fun t => a * vec x y t := by funext t; cases t <;> rfl
  rw [V, h, Menu.value_scale _ _ ha]; rfl

/-- The sample-size recursion, including erased samples. -/
theorem V_step (F : Menu Bool) (c σ : Rate) (n : ℕ) (x y : ℝ) :
    V F c σ (n+1) x y = (1-c.val) * V F c σ n x y + c.val *
      (V F c σ n ((1-σ.val)*x) (σ.val*y) + V F c σ n (σ.val*x) ((1-σ.val)*y)) := by
  let K := signal c σ
  have hn : K.update (vec x y) none = vec ((1-c.val)*x) ((1-c.val)*y) := by
    funext i; cases i <;> simp [K, Channel.update, signal, tri, mul_comm]
  have ht : K.update (vec x y) (some true) = vec (c.val*((1-σ.val)*x)) (c.val*(σ.val*y)) := by
    funext i; cases i <;> simp [K, Channel.update, signal, tri] <;> ring
  have hf : K.update (vec x y) (some false) = vec (c.val*(σ.val*x)) (c.val*((1-σ.val)*y)) := by
    funext i; cases i <;> simp [K, Channel.update, signal, tri] <;> ring
  change (K.passive F (n+1)).value (vec x y) = _
  rw [K.passive_succ, Fintype.sum_option, Fintype.sum_bool, hn, ht, hf]
  change V F c σ n _ _ + (V F c σ n _ _ + V F c σ n _ _) = _
  rw [V_scale _ _ _ _ _ _ (sub_nonneg.mpr c.property.2), V_scale _ _ _ _ _ _ c.property.1,
    V_scale _ _ _ _ _ _ c.property.1, mul_add]

theorem test_exact {F : Menu Bool} (h : Fair F) (c σ : Rate) (n : ℕ) :
    ((signal c σ).passive F n).Exact (optimum F c σ n) := (h.passive c σ n).exact

/-- Binary prediction pays one for the correct sign and zero for the other. The attainable
payoff pair is exactly the pair of probabilities assigned to the two guesses. -/
def guess : Menu Bool :=
  ⟨simplex Bool, simplex_nonempty, isCompact_stdSimplex _ _, convex_stdSimplex _ _⟩

lemma guess_fair : Fair guess := by
  intro x hx
  refine ⟨fun t => hx.1 _, ?_⟩
  simpa [Fintype.sum_bool, rev, add_comm] using hx.2

lemma guess_value (x y : ℝ) : guess.value (vec x y) = max x y := by
  apply le_antisymm
  · apply Menu.value_le
    intro p hp
    rw [dot_comm]
    exact dot_le hp (by intro t; cases t <;> simp)
  · apply max_le
    · simpa [vec_dot, Pi.single_apply] using guess.le_value (vec x y) (single_mem_stdSimplex ℝ true)
    · simpa [vec_dot, Pi.single_apply] using guess.le_value (vec x y) (single_mem_stdSimplex ℝ false)

def accuracy (c σ : Rate) (n : ℕ) := optimum guess c σ n

/-- An exact two-point lower bound on the error of *any* learner and an attaining equalizer. -/
theorem prediction_minimax (c σ : Rate) (n : ℕ) :
    (fun _ => accuracy c σ n) ∈ ((signal c σ).passive guess n).carrier ∧
    ∀ x ∈ ((signal c σ).passive guess n).carrier, ∃ t, x t ≤ accuracy c σ n := by
  have h := (signal c σ).plan_spec guess n half
  have ha := (guess_fair.passive c σ n).constant h.1
  rw [h.2] at ha
  exact ⟨ha, (test_exact guess_fair c σ n).2⟩

end Goodhart
