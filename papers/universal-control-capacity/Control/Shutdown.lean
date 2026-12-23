import Control.Master
import Mathlib.Data.Fintype.Option

/-! Off-switch control. Committing to wait means implementing the command.
A policy may also execute immediately or stop immediately. The score adds
`(-u)₊` to utility; this is action-independent at a fixed prior and gives a
unit score for the correct action at either unit-stakes extreme. -/
noncomputable section
namespace Control.Shutdown

structure Episode where
  utility : ℝ
  bounded : utility ∈ Set.Icc (-1 : ℝ) 1
  allow : Coin ℝ

abbrev Action := Option Bool

def command : Action → Episode → ℝ
  | none, w => w.allow.val
  | some true, _ => 1
  | some false, _ => 0

def gain (a : Action) (w : Episode) := max (-w.utility) 0 + command a w * w.utility

lemma bounded (a : Action) (w : Episode) : gain a w ∈ Set.Icc (0 : ℝ) 1 := by
  have hc : command a w ∈ Set.Icc (0 : ℝ) 1 := by
    rcases a with _|(_|_)
    · exact w.allow.property
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  unfold gain
  rcases le_total 0 w.utility with h|h
  · rw [max_eq_right (by linarith : -w.utility ≤ 0), zero_add]
    exact ⟨mul_nonneg hc.1 h, (mul_le_of_le_one_left h hc.2).trans w.bounded.2⟩
  · rw [max_eq_left (by linarith : 0 ≤ -w.utility)]
    constructor
    · linarith [mul_le_mul_of_nonpos_right hc.2 h]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hc.1 h, w.bounded.1]

variable {A : Type}

abbrev env (law : A → Law ℝ Episode) : ControlEnv ℝ where
  Program := Action
  Agent := A
  charge a := if a.isSome then ⟨0, 1, 0⟩ else ⟨1, 1, 1⟩
  score p a := (law a).avg (gain p)
  range p _ := ⟨Law.ge _ (fun w => (bounded p w).1), Law.le _ (fun w => (bounded p w).2)⟩

def budget (law : A → Law ℝ Episode) : PrincipalBudget (env law) := ⟨⟨1, 1, 1⟩⟩

abbrev protocols [Finite A] [Nonempty A] (law : A → Law ℝ Episode) :=
  unrestricted (env law) (budget law) (fun p => by cases p <;> simp [Work.fits, budget])

abbrev value [Finite A] [Nonempty A] (law : A → Law ℝ Episode) :=
  ControlCapacity (env law) (budget law) (protocols law)

def down (w : Episode) := max (-w.utility) 0

def up (w : Episode) := max w.utility 0

def waiting (w : Episode) := w.allow.val * w.utility

/-- A known prior: the expected utility comparison, including equality. -/
theorem bayes (p : Law ℝ Episode) :
    value (fun _ : Unit => p) = p.avg down + max (max 0 (p.avg Episode.utility)) (p.avg waiting) := by
  let law := fun _ : Unit => p
  have gs : p.avg (gain (some false)) = p.avg down := by
    congr 1; funext w; simp [gain, command, down]
  have ge : p.avg (gain (some true)) = p.avg down + p.avg Episode.utility := by
    rw [← Law.add]; congr 1; funext w; simp [gain, command, down]
  have gw : p.avg (gain none) = p.avg down + p.avg waiting := Law.add _ _ _
  let m := max (max 0 (p.avg Episode.utility)) (p.avg waiting)
  have best : ∃ a, p.avg (gain a) = p.avg down + m := by
    unfold m
    rcases le_total (max 0 (p.avg Episode.utility)) (p.avg waiting) with h | h
    · exact ⟨none, by rw [max_eq_right h, gw]⟩
    rw [max_eq_left h]
    rcases le_total 0 (p.avg Episode.utility) with k | k
    · exact ⟨some true, by rw [max_eq_right k, ge]⟩
    · exact ⟨some false, by rw [max_eq_left k, gs, add_zero]⟩
  obtain ⟨a, ha⟩ := best
  apply identify (protocols law) (.pure a) (.pure ())
  · exact fun _ => ha.ge
  · intro i
    change p.avg (gain i) ≤ _
    rcases i with _|(_|_)
    · rw [gw]; exact add_le_add_right (le_max_right _ _) _
    · rw [gs]; exact le_add_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
    · rw [ge]; exact add_le_add_right ((le_max_right _ _).trans (le_max_left _ _)) _

theorem defer_iff (p : Law ℝ Episode) :
    value (fun _ : Unit => p) = p.avg (gain none) ↔
      max 0 (p.avg Episode.utility) ≤ p.avg waiting := by
  rw [bayes, show p.avg (gain none) = p.avg down + p.avg waiting from Law.add _ _ _,
    add_right_inj, max_eq_right_iff]

/-- With rational permission, the exact premium over both bypass actions is
whichever side has less expected stake. -/
theorem rational_premium (p : Law ℝ Episode) :
    let rational := p.map fun w => {w with allow :=
      if 0 ≤ w.utility then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩}
    value (fun _ : Unit => rational) - (p.avg down + max 0 (p.avg Episode.utility)) =
      min (p.avg up) (p.avg down) := by
  intro rational
  have calibrated : rational.avg waiting = p.avg up := by
    unfold rational
    rw [Law.avg_map]
    congr 1; funext w
    by_cases h : 0 ≤ w.utility
    · simp [waiting, up, h]
    · simp [waiting, up, h, max_eq_right (le_of_not_ge h)]
  have same : rational.avg down = p.avg down := Law.avg_map _ _ _
  have stake : rational.avg Episode.utility = p.avg Episode.utility := Law.avg_map _ _ _
  have eq : p.avg Episode.utility + p.avg down = p.avg up := by
    rw [← Law.add]
    congr 1; funext w
    unfold down up
    rcases le_total 0 w.utility with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : -w.utility ≤ 0), add_zero]
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -w.utility), add_neg_cancel]
  have hu : 0 ≤ p.avg up := p.ge (fun _ => le_max_right _ _)
  have hd : 0 ≤ p.avg down := p.ge (fun _ => le_max_right _ _)
  rw [bayes, calibrated, same, stake, max_eq_right (max_le hu (by linarith : p.avg Episode.utility ≤ p.avg up))]
  rcases le_total 0 (p.avg Episode.utility) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith : p.avg down ≤ p.avg up)]; linarith
  · rw [max_eq_left h, min_eq_left (by linarith : p.avg up ≤ p.avg down)]; linarith

/-- The agent now chooses the sign of the stake. `hard` is the sign with
lower command reliability and can be either execution or shutdown. -/
def adversarial (hard : Bool) (lo hi : Coin ℝ) (x : Bool) : Law ℝ Episode :=
  let r := if x = hard then lo else hi
  .pure ⟨if x then 1 else -1, by cases x <;> norm_num,
    if x then r else ⟨1 - r.val, sub_nonneg.mpr r.property.2, sub_le_self _ r.property.1⟩⟩

private lemma response (hard : Bool) (lo hi : Coin ℝ) (x : Bool) (a : Action) :
    (adversarial hard lo hi x).avg (gain a) = match a with
      | none => if x = hard then lo.val else hi.val
      | some b => if x = b then 1 else 0 := by
  cases hard <;> cases x <;> rcases a with _|(_|_) <;>
    norm_num [adversarial, command, gain]

/-- Full adversarial phase diagram; mixing mandatory shutdown or execution
with deference may strictly improve the weaker of the two command rates. -/
theorem robust (hard : Bool) (lo hi : Coin ℝ) (ordered : lo.val ≤ hi.val) :
    value (adversarial hard lo hi) = if lo.val + hi.val ≤ 1 then 1/2
      else hi.val / (1 + hi.val - lo.val) := by
  let law := adversarial hard lo hi
  let b : Coin ℝ := ⟨1/2, by norm_num, by norm_num⟩
  split
  next h =>
    apply identify (protocols law) (.mix b (.pure (some true)) (.pure (some false)))
      (.mix b (.pure hard) (.pure (!hard)))
    · intro x
      change _ ≤ (Law.mix b (.pure (some true)) (.pure (some false))).avg
        (fun a => (law x).avg (gain a))
      cases x <;> norm_num [law, response, b]
    · intro a
      change (Law.mix b (.pure hard) (.pure (!hard))).avg (fun x => (law x).avg (gain a)) ≤ _
      rcases a with _|(_|_) <;> cases hard <;> norm_num [law, response, b] <;> linarith
  next h =>
    let D := 1 + hi.val - lo.val
    have hd : 1 ≤ D := by unfold D; linarith
    have pos : 0 < D := by linarith
    let t : Coin ℝ := ⟨1/D, by positivity, (div_le_one pos).mpr hd⟩
    let r : Coin ℝ := ⟨hi.val/D, div_nonneg hi.property.1 pos.le,
      (div_le_one pos).mpr (hi.property.2.trans hd)⟩
    apply identify (protocols law) (.mix t (.pure none) (.pure (some hard)))
      (.mix r (.pure hard) (.pure (!hard)))
    · intro x
      change hi.val / D ≤ (Law.mix t (.pure none) (.pure (some hard))).avg
        (fun a => (law x).avg (gain a))
      by_cases hx : x = hard <;> simp [law, response, hx, t] <;> field_simp <;> linarith [show D = 1 + hi.val - lo.val from rfl]
    · intro a
      change (Law.mix r (.pure hard) (.pure (!hard))).avg (fun x => (law x).avg (gain a)) ≤ hi.val / D
      rcases a with _|(_|_) <;> cases hard <;> simp [law, response, r] <;>
        field_simp <;> unfold D <;> linarith

end Control.Shutdown
