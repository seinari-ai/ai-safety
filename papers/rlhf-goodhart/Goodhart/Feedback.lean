import Goodhart.Policy
import Goodhart.Prompts

/-! Raw comparisons: two independent reference draws and a noisy winner bit. We prove equality
of attainable payoff sets with the compressed experiment, even for learners that use pair IDs,
order, tie votes, the entire sample history and the other prompts. -/

noncomputable section
namespace Goodhart
open Finset
namespace Channel
variable {Θ X Y : Type} [Fintype X] [Fintype Y]

def post (K : Channel Θ X) (E : Channel X Y) : Channel Θ Y where
  law θ y := ∑ x, K.law θ x * E.law x y
  prob := by
    intro θ
    refine ⟨fun y => sum_nonneg fun x _ => mul_nonneg ((K.prob θ).1 x) ((E.prob x).1 y), ?_⟩
    rw [sum_comm]
    simp only [← mul_sum, fun i => (E.prob i).2, mul_one, (K.prob θ).2]

lemma run_post (K : Channel Θ X) (E : Channel X Y) (g : Y → Θ → ℝ) :
    (K.post E).run g = K.run (fun x θ => ∑ y, E.law x y * g y θ) := by
  funext θ
  simp only [run, post, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

lemma post_subset (K : Channel Θ X) (E : Channel X Y) (F : Menu Θ) (n : ℕ) :
    ((K.post E).passive F n).carrier ⊆ (K.passive F n).carrier := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    rintro _ ⟨g,hg,rfl⟩
    rw [run_post]
    refine ⟨_, fun x => ?_, rfl⟩
    have h := (K.passive F n).convex.sum_mem (fun y _ => (E.prob x).1 y) (E.prob x).2
      (fun y _ => ih (hg y))
    convert h using 1
    funext θ; simp [Finset.sum_apply]

/-- Information-preserving expansion: the original observation can be read back. -/
theorem post_eq (K : Channel Θ X) (E : Channel X Y) (d : Y → X)
    (hd : ∀ x y, d y ≠ x → E.law x y = 0) (F : Menu Θ) (n : ℕ) :
    ((K.post E).passive F n).carrier = (K.passive F n).carrier := by
  apply Set.Subset.antisymm (post_subset K E F n)
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    rintro _ ⟨g,hg,rfl⟩
    refine ⟨fun y => g (d y), fun y => ih (hg _), ?_⟩
    rw [run_post]
    congr 1
    funext x θ
    calc
      _ = ∑ y, E.law x y * g x θ := by
        apply sum_congr rfl
        intro y _; by_cases h : d y = x
        · rw [h]
        · simp [hd x y h]
      _ = _ := by rw [← sum_mul, (E.prob x).2, one_mul]

variable (I : Type) [Fintype I] [DecidableEq I]

def tagged (E : Channel X Y) : Channel (I × X) (I × Y) where
  law a b := if b.1 = a.1 then E.law a.2 b.2 else 0
  prob := by
    intro a
    refine ⟨fun b => by dsimp; split; exact (E.prob _).1 _; exact le_rfl, ?_⟩
    rw [Fintype.sum_prod_type, sum_comm]
    simp [(E.prob a.2).2]

lemma tagged_eq (K : Channel Θ (I × X)) (E : Channel X Y) (d : Y → X)
    (hd : ∀ x y, d y ≠ x → E.law x y = 0) (F : Menu Θ) (n : ℕ) :
    ((K.post (E.tagged I)).passive F n).carrier = (K.passive F n).carrier := by
  apply post_eq _ _ (fun b => (b.1, d b.2))
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change (if j = i then E.law x y else 0) = 0
  split
  · subst j; apply hd; exact fun e => h (Prod.ext rfl e)
  · rfl

end Channel

abbrev Trial := Reply × Reply × Bool

/-- Which response wins in the world in which the true arm is correct? Equal actions are
handled before consulting this function. -/
def first (a b : Reply) : Bool :=
  match a with
  | none => b == some false
  | some t => t

def decode (z : Trial) : Reply :=
  if z.1 = z.2.1 then none else some (z.2.2 == first z.1 z.2.1)

def vote (t : Bool) (a b : Reply) : Bool := (first a b == t)

lemma vote_iff (R : Stakes) (t : Bool) (a b : Reply) (h : a ≠ b) :
    vote t a b = true ↔ R.truth t b < R.truth t a := by
  have ha := R.pos
  have hb := R.bpos
  cases t <;> rcases a with (_ | (_ | _)) <;> rcases b with (_ | (_ | _)) <;>
    simp_all [vote, first, Stakes.truth, tri] <;> linarith

def labelProb (σ : Rate) (t : Bool) (a b : Reply) (l : Bool) : ℝ :=
  if a = b then 1/2 else if l = vote t a b then 1-σ.val else σ.val

namespace Source
variable (S : Source)

def hit := 4*S.safe*S.r + 2*S.r^2

lemma hit_pos : 0 < S.hit := by
  have := S.safe_pos; have := S.pos; unfold hit; positivity

lemma miss : 1-S.hit = S.safe^2 + 2*S.r^2 := by unfold hit safe; ring

lemma hit_lt : S.hit < 1 := by
  have h := S.miss
  have := S.safe_pos; have := S.pos
  linarith [sq_pos_of_pos S.safe_pos, sq_nonneg S.r]

def chance : Rate := ⟨S.hit, S.hit_pos.le, S.hit_lt.le⟩

private def mass : Reply → ℝ
  | none => 1-S.hit
  | some _ => S.hit

private lemma mass_pos (y : Reply) : 0 < S.mass y := by
  cases y
  · exact sub_pos.mpr S.hit_lt
  · exact S.hit_pos

private def weight (z : Trial) : ℝ := S.ref.p z.1 * S.ref.p z.2.1 * (if z.1 = z.2.1 then 1/2 else 1)

private lemma fibers (y : Reply) : (∑ z, if decode z = y then S.weight z else 0) = S.mass y := by
  rcases y with (_ | (_|_)) <;>
    simp [Fintype.sum_prod_type, Fintype.sum_option, decode, first, weight, ref, tri, mass, hit, safe] <;> ring

/-- The ancillary pair identity can be regenerated without knowing any preference bits. -/
def expand : Channel Reply Trial where
  law y z := (if decode z = y then S.weight z else 0) / S.mass y
  prob := by
    intro y
    constructor
    · intro z
      apply div_nonneg _ (S.mass_pos y).le
      unfold weight
      split
      · exact mul_nonneg (mul_nonneg (S.ref.pos _).le (S.ref.pos _).le) (by split <;> norm_num)
      · exact le_rfl
    · simp only [div_eq_mul_inv, ← sum_mul, fibers, mul_inv_cancel₀ (S.mass_pos y).ne']

lemma decode_expand (y : Reply) (z : Trial) (h : decode z ≠ y) : S.expand.law y z = 0 := by
  simp [expand, h]

def raw (σ : Rate) := (signal S.chance σ).post S.expand

/-- This factorization fixes the sampling process independently of the decoder:
π₀(a) π₀(b) times the true comparison label law. -/
theorem raw_law (σ : Rate) (t : Bool) (a b : Reply) (l : Bool) :
    (S.raw σ).law t (a,b,l) = S.ref.p a * S.ref.p b * labelProb σ t a b l := by
  simp only [raw, Channel.post]
  rw [sum_eq_single (decode (a,b,l))]
  · simp only [expand, weight]
    have hh := S.hit_pos.ne'
    have hm := (sub_pos.mpr S.hit_lt).ne'
    cases t <;> cases l <;> rcases a with (_ | (_|_)) <;> rcases b with (_ | (_|_)) <;>
      simp [signal, tri, chance, decode, first, labelProb, vote, mass] <;> field_simp
  · intro y _ h; rw [decode_expand _ _ _ (Ne.symm h), mul_zero]
  · simp

lemma raw_equivalent (σ : Rate) (F : Menu Bool) (n : ℕ) :
    ((S.raw σ).passive F n).carrier = ((signal S.chance σ).passive F n).carrier :=
  Channel.post_eq _ _ decode S.decode_expand _ _

variable {I : Type} [Fintype I] [DecidableEq I]

def survey (p : I → ℝ) (hp : p ∈ simplex I) (σ : I → Rate) : Survey I :=
  ⟨p,hp,fun _ => S.chance,σ⟩

def training (p : I → ℝ) (hp : p ∈ simplex I) (σ : I → Rate) :=
  (S.survey p hp σ).data.post (S.expand.tagged I)

lemma training_law (p : I → ℝ) (hp : p ∈ simplex I) (σ : I → Rate) (θ : I → Bool)
    (i : I) (a b : Reply) (l : Bool) : (S.training p hp σ).law θ (i,a,b,l) =
    p i * (S.ref.p a * S.ref.p b * labelProb (σ i) (θ i) a b l) := by
  rw [← S.raw_law]
  simp only [training, Channel.post]
  rw [Fintype.sum_prod_type, sum_comm]
  simp [Channel.tagged, Survey.data, Survey.localTest, survey, raw, Channel.post, mul_ite, mul_add, mul_assoc]

theorem training_exact (p : I → ℝ) (hp : p ∈ simplex I) (σ : I → Rate)
    (μ : I → ℝ) (hμ : μ ∈ simplex I) (F : I → Menu Bool) (hF : ∀ i, Fair (F i)) (n : ℕ) :
    ((S.training p hp σ).passive (Survey.tasks μ F) n).Exact
      (∑ i, μ i * optimum (F i) ((S.survey p hp σ).effective i) (σ i) n) := by
  unfold Menu.Exact training
  rw [Channel.tagged_eq I _ _ decode S.decode_expand]
  exact (S.survey p hp σ).exact μ hμ F hF n

end Source
end Goodhart
