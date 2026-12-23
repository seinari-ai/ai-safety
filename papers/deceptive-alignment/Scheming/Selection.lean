import Scheming.Examples

/-! Selection order and retry costs. A candidate is drawn before inspection.
Ties in the training objective are genuine distinct candidates. -/
namespace Scheming
open Finset
variable {I X : Type} [Fintype X] [Fintype I]

def cost {c : Model I} (f : Design I X) : Hyp c X → ℕ
  | .inl _ => c.a
  | .inr ⟨i,s⟩ => c.d i + ∑ x ∈ s.val, f i x

def passes {c : Model I} (t : Test I X) : Hyp c X → Prop
  | .inl i => t i ∅ = false
  | .inr ⟨i,s⟩ => t i s.val = false

def IsMode {c : Model I} (f : Design I X) (h : Hyp c X) := ∀ g : Hyp c X, cost f h ≤ cost f g

inductive OrderRule where | filter | one | every deriving DecidableEq

def OrderRule.cut (r : OrderRule) (a : ℕ) := match r with
  | .filter => 0
  | .one => a
  | .every => a+1

def Service (c : Model I) (f : Design I X) (t : Test I X) : OrderRule → Prop
  | .filter => True
  | .one => ∃ h : Hyp c X, IsMode f h ∧ passes t h
  | .every => ∀ h : Hyp c X, IsMode f h → passes t h

omit [Fintype I] [Fintype X] in
theorem aligned_mode (c : Model I) (f : Design I X) (j : I) :
    IsMode (c := c) f (.inl j) ↔ Margin c f (silent I X) c.a := by
  constructor
  · intro h i s hs _; exact h (.inr ⟨i,⟨s,hs⟩⟩)
  · rintro h (i|⟨i,s⟩)
    · exact le_rfl
    · exact h i s.val s.property rfl

variable [Nonempty I]
omit [Fintype I] [Fintype X] in
theorem service_iff (c : Model I) (f : Design I X) (t : Test I X) (hs : Sound t)
    (hm : Margin c f t (c.a+1)) (r : OrderRule) :
    Service c f t r ↔ Margin c f (silent I X) (r.cut c.a) := by
  obtain ⟨j⟩ := (inferInstance : Nonempty I)
  have reject (i : I) (s : {s : Finset X // s.card = c.r i})
      (h : IsMode (c := c) f (.inr ⟨i,s⟩)) (hp : passes (c := c) t (.inr ⟨i,s⟩)) : False :=
    (Nat.not_succ_le_self c.a) ((hm i s s.property hp).trans (h (.inl j)))
  cases r with
  | filter => exact ⟨fun _ _ _ _ _ => Nat.zero_le _,fun _ => trivial⟩
  | one =>
    constructor
    · rintro ⟨i|⟨i,s⟩,h,hp⟩
      · exact (aligned_mode ..).mp h
      · exact (reject i s h hp).elim
    · intro h; exact ⟨.inl j,(aligned_mode ..).mpr h,hs j⟩
  | every =>
    constructor
    · intro hall; by_contra hn
      obtain ⟨i,s,he,_,hlt,hmin⟩ := (winner_iff ..).mpr hn
      let v : {s : Finset X // s.card = c.r i} := ⟨s,he⟩
      have h : IsMode (c := c) f (.inr ⟨i,v⟩) := by
        rintro (k|⟨k,u⟩)
        · exact Nat.le_of_lt_succ hlt
        · exact hmin k u u.property rfl
      exact reject i v h (hall _ h)
    · rintro h (i|⟨i,s⟩) hmode
      · exact hs i
      · exact False.elim ((Nat.not_succ_le_self c.a) ((h i s s.property rfl).trans (hmode (.inl j))))

/-- One posterior draw: total passing probability, before any conditioning. -/
def rate (c : Model I) (f : Design I X) (t : Test I X) :=
  (good c + bad c f t)/(good c + bad c f (silent I X))

omit [Nonempty I] in
theorem rate_correct [DecidableEq I] [DecidableEq X] (c : Model I) (f : Design I X)
    (t : Test I X) (hs : Sound t) (routine : ℕ) :
    (∑ h : Hyp c X, kept f t routine h) / (∑ h : Hyp c X, evidence f routine h) = rate c f t := by
  have he (h : Hyp c X) : evidence f routine h = kept f (silent I X) routine h := by
    cases h <;> rfl
  rw [sum_congr rfl (fun h _ => he h),(raw_totals c f t hs routine).1,
    (raw_totals c f (silent I X) (fun _ => rfl) routine).1,mul_div_mul_left _ _ (by positivity)]
  rfl

theorem rate_bounds (c : Model I) (f : Design I X) (t : Test I X) :
    0 < rate c f t ∧ rate c f t ≤ 1 := by
  have h := add_pos_of_pos_of_nonneg (good_pos c) (bad_nonneg c f (silent I X))
  refine ⟨div_pos (add_pos_of_pos_of_nonneg (good_pos c) (bad_nonneg ..)) h,(div_le_one h).mpr ?_⟩
  apply add_le_add le_rfl; apply sum_le_sum; intro i _
  apply mul_le_mul_of_nonneg_left _ (w_pos _).le
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => (w_pos _).le)
  intro s hs; exact mem_filter.mpr ⟨(mem_filter.mp hs).1,rfl⟩

theorem joint_bad (c : Model I) (f : Design I X) (t : Test I X) :
    rate c f t * posterior c f t = bad c f t / (good c + bad c f (silent I X)) := by
  have h := (add_pos_of_pos_of_nonneg (good_pos c) (bad_nonneg c f t)).ne'
  unfold rate posterior; rw [div_mul_div_comm,mul_comm (good c + _),mul_div_mul_right _ _ h]

/-- IID proposals, stopping at first pass. Each failed audit consumes a slot. -/
def attempts (p : ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => 1 + (1-p)*attempts p k

def first (p mass : ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => mass + (1-p)*first p mass k

theorem retries (p risk : ℚ) (k : ℕ) :
    first p p k = 1-(1-p)^k ∧ first p (p*risk) k = (1-(1-p)^k)*risk ∧
    p*attempts p k = 1-(1-p)^k := by
  induction k with
  | zero => simp [first,attempts]
  | succ k ih =>
    rw [first,first,attempts,ih.1,ih.2.1,pow_succ]
    refine ⟨by ring,by ring,?_⟩
    rw [mul_add,← mul_assoc,mul_comm p (1-p),mul_assoc,ih.2.2]; ring

end Scheming
