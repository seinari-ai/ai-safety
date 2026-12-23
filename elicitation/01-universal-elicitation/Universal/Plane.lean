import Universal.Holes
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Ring

/-! # A compact planar family with a countability threshold
At each horizontal location take the two heights ±(1 + distance to the Cantor set).
The endpoints have the same label except over a prescribed set S of Cantor points.
One affine menu can expose at most countably many splits. A hinge exposes any
single split; adding the horizontal quadratic resolves all other comparisons.
-/
noncomputable section
open Set Metric
open scoped Classical
namespace Universal.Plane

abbrev Tag := ℝ × Bool

def mark (S : Set ℝ) (x : ℝ) (b : Bool) : Tag := (x, if x ∈ S then b else false)

def level (x : ℝ) (b : Bool) : ℝ := if b then 1 + depth x else -(1 + depth x)

structure Form where
  a : ℝ
  b : ℝ
  d : ℝ

def Form.v (f : Form) (x y : ℝ) := f.a * x + f.b * y + f.d

def Honest (S : Set ℝ) (f : Tag → Form) :=
  ∀ x ∈ I, ∀ b, ∀ t ∈ I, ∀ c,
    (f (mark S t c)).v x (level x b) ≤ (f (mark S x b)).v x (level x b)

def TopWin (S : Set ℝ) (f : Tag → Form) (x : ℝ) :=
  (f (mark S x false)).v x (level x true) < (f (mark S x true)).v x (level x true)

namespace Honest
variable {S : Set ℝ} {f : Tag → Form} (h : Honest S f)

def slope (S : Set ℝ) (f : Tag → Form) (x : ℝ) :=
  (f (mark S x true)).a + (f (mark S x false)).a

def spread (S : Set ℝ) (f : Tag → Form) (x : ℝ) :=
  (f (mark S x true)).b - (f (mark S x false)).b

private theorem vanishes (sub : S ⊆ cantorSet) (x : ℝ) : spread S f x * depth x = 0 := by
  by_cases hx : x ∈ S
  · rw [depth_zero (sub hx),mul_zero]
  simp [spread,mark,hx]

include h in
/-- Add the two endpoint comparisons at each column. Horizontal slopes add;
the difference of vertical slopes is charged exactly the depth of the rival. -/
theorem cross (sub : S ⊆ cantorSet) {x t : ℝ} (hx : x ∈ I) (ht : t ∈ I) :
    spread S f x * depth t + spread S f t * depth x ≤
      (slope S f t - slope S f x) * (t-x) := by
  have p := h x hx true t ht true
  have q := h x hx false t ht false
  have r := h t ht true x hx true
  have s := h t ht false x hx false
  have u := vanishes (f := f) sub x
  have v := vanishes (f := f) sub t
  simp only [Form.v,level,ite_true,Bool.false_eq_true,ite_false,slope,spread] at *
  linarith only [p,q,r,s,u,v]

include h in
theorem nonneg {x : ℝ} (hx : x ∈ I) : 0 ≤ spread S f x := by
  have p := h x hx true x hx false
  have q := h x hx false x hx true
  have hp : 0 < 1 + depth x := by linarith [depth_nonneg x]
  apply nonneg_of_mul_nonneg_left _ hp
  simp only [Form.v,level,ite_true,Bool.false_eq_true,ite_false,spread] at *
  linarith only [p,q]

include h in
theorem increasing (sub : S ⊆ cantorSet) : MonotoneOn (slope S f) I := by
  intro x hx t ht le
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_left ((add_nonneg
    (mul_nonneg (h.nonneg hx) (depth_nonneg _)) (mul_nonneg (h.nonneg ht) (depth_nonneg _))).trans
      (h.cross sub hx ht)) (sub_pos.mpr lt)

include h in
theorem positive {x : ℝ} (hx : x ∈ cantorSet) (win : TopWin S f x) : 0 < spread S f x := by
  have q := h x (cantorSet_subset_unitInterval hx) false x (cantorSet_subset_unitInterval hx) true
  simp only [TopWin,Form.v,level,ite_true,Bool.false_eq_true,ite_false,spread,depth_zero hx] at *
  linarith only [win,q]

include h in
theorem jump (sub : S ⊆ cantorSet) {x : ℝ} (hx : x ∈ S) (win : TopWin S f x) :
    ¬ContinuousWithinAt (slope S f) I x := by
  intro hc
  have hp := h.positive (sub hx) win
  obtain ⟨δ,hδ,hb⟩ := continuousWithinAt_iff.mp hc _ (div_pos hp (by norm_num : (0:ℝ)<6))
  obtain ⟨t,ht,near,pos,far⟩ := hole (sub hx) hδ
  have step := h.cross sub (cantorSet_subset_unitInterval (sub hx)) ht
  rw [depth_zero (sub hx),mul_zero,add_zero] at step
  have small := hb ht (by rw [Real.dist_eq]; exact near)
  rw [Real.dist_eq] at small
  have bound := step.trans (le_abs_self _)
  rw [abs_mul] at bound
  have contra := bound.trans (mul_le_mul_of_nonneg_left far (abs_nonneg _))
  linarith only [contra,mul_lt_mul_of_pos_right small pos]

include h in
theorem countable (sub : S ⊆ cantorSet) : {x | x ∈ S ∧ TopWin S f x}.Countable := by
  apply (h.increasing sub).countable_not_continuousWithinAt.mono
  exact fun _ hx => ⟨cantorSet_subset_unitInterval (sub hx.1),h.jump sub hx.1 hx.2⟩

end Honest

/-- One pivot for the horizontal quadratic, one for each possible split. -/
abbrev Pivot (S : Set ℝ) := Option S

def menu {S : Set ℝ} : Pivot S → Tag → Form
  | none, r => ⟨2*r.1,0,-r.1^2⟩
  | some u, r => if r.1 < u then ⟨-1,0,u⟩ else if u.val < r.1 then ⟨1,0,-u.val⟩
      else if r.2 then ⟨0,1,-1⟩ else ⟨0,-1,-1⟩

variable {S : Set ℝ}

theorem peak_le (sub : S ⊆ cantorSet) (u : S) (x : ℝ) (b : Bool) (r : Tag) :
    (menu (some u) r).v x (level x b) ≤ |x-u.val| := by
  have p := abs_nonneg (x-u.val)
  have q := depth_le x (sub u.property)
  have k := depth_nonneg x
  simp only [menu]
  split_ifs <;> cases b <;> simp only [Form.v,level,Bool.false_eq_true,ite_false,ite_true] <;>
    linarith [le_abs_self (x-u.val),neg_le_abs (x-u.val)]

theorem peak_eq (sub : S ⊆ cantorSet) (u : S) (x : ℝ) (b : Bool) :
    (menu (some u) (mark S x b)).v x (level x b) = |x-u.val| := by
  rcases lt_trichotomy x u.val with h|rfl|h
  · simp [menu,mark,h,Form.v,abs_of_neg (sub_neg.mpr h)]; ring
  · cases b <;> simp [menu,mark,u.property,Form.v,level,depth_zero (sub u.property)]
  · simp [menu,mark,h,h.not_gt,Form.v,abs_of_pos (sub_pos.mpr h)]; ring

theorem honest (sub : S ⊆ cantorSet) (i : Pivot S) : Honest S (menu i) := by
  intro x _ b t _ c
  cases i with
  | none => simp [menu,mark,Form.v]; nlinarith [sq_nonneg (x-t)]
  | some u => rw [peak_eq sub]; exact peak_le sub _ _ _ _

theorem distinguish (sub : S ⊆ cantorSet) {x t : ℝ} {b c : Bool} (ne : mark S x b ≠ mark S t c) :
    ∃ i : Pivot S, (menu i (mark S t c)).v x (level x b) < (menu i (mark S x b)).v x (level x b) := by
  by_cases eq : x = t
  · subst t
    by_cases hx : x ∈ S
    · refine ⟨some ⟨x,hx⟩,?_⟩
      cases b <;> cases c <;> simp [menu,mark,hx,level,Form.v,depth_zero (sub hx)] at *
    exact (ne (by simp [mark,hx])).elim
  refine ⟨none,?_⟩
  simp [menu,mark,Form.v]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr eq)]

def Small (f : Form) := |f.a| ≤ 2 ∧ |f.b| ≤ 2 ∧ |f.d| ≤ 2

theorem small (sub : S ⊆ cantorSet) (i : Pivot S) {x : ℝ} (hx : x ∈ I) (b : Bool) :
    Small (menu i (mark S x b)) := by
  cases i with
  | none =>
    simp only [Small,menu,mark,abs_le]
    refine ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,⟨by norm_num,by norm_num⟩,
      ⟨by nlinarith [hx.1,hx.2],by nlinarith⟩⟩
  | some u =>
    have hu := cantorSet_subset_unitInterval (sub u.property)
    simp only [menu]
    split_ifs <;> norm_num [Small,abs_le] <;> constructor <;> linarith [hu.1,hu.2]

end Universal.Plane
