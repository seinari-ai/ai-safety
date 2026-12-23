import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A finite, non-strict theorem of alternatives. No interior-point condition:
a missing direction of intervention and a binding incentive work as written.
Rows are gains `g i` and changes `d i` in whatever the agent accounts for. -/

noncomputable section
namespace Strategic
open Finset

/-- One account. A zero shift must be unprofitable, and each lower quote
must lie below each upper quote. Either set of quotes may be empty. -/
theorem one_price_iff {I : Type} (s : Finset I) (g d : I → ℝ) :
    (∃ p : ℝ, ∀ i ∈ s, g i ≤ p * d i) ↔
    (∀ i ∈ s, d i = 0 → g i ≤ 0) ∧
    (∀ i ∈ s, ∀ j ∈ s, 0 < d i → d j < 0 → g i / d i ≤ g j / d j) := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨fun i hi h => by simpa [h] using hp i hi, ?_⟩
    intro i hi j hj h k
    exact ((div_le_iff₀ h).mpr (hp i hi)).trans ((le_div_iff_of_neg k).mpr (hp j hj))
  rintro ⟨hz, ho⟩
  let lo := s.filter (fun i => 0 < d i)
  let hi := s.filter (fun i => d i < 0)
  have aux : ∃ p : ℝ, (∀ i ∈ lo, g i / d i ≤ p) ∧ (∀ j ∈ hi, p ≤ g j / d j) := by
    by_cases hl : lo.Nonempty
    · obtain ⟨i, h, hmax⟩ := exists_max_image lo (fun i => g i / d i) hl
      refine ⟨_, hmax, fun j hj => ?_⟩
      have a := mem_filter.mp h
      have b := mem_filter.mp hj
      exact ho i a.1 j b.1 a.2 b.2
    by_cases hh : hi.Nonempty
    · obtain ⟨j, _, hmin⟩ := exists_min_image hi (fun j => g j / d j) hh
      exact ⟨_, fun i h => (hl ⟨i,h⟩).elim, hmin⟩
    exact ⟨0, fun i h => (hl ⟨i,h⟩).elim, fun j h => (hh ⟨j,h⟩).elim⟩
  obtain ⟨p, l, u⟩ := aux
  refine ⟨p, fun i h => ?_⟩
  rcases lt_trichotomy (d i) 0 with k | k | k
  · exact (le_div_iff_of_neg k).mp (u i (mem_filter.mpr ⟨h,k⟩))
  · simpa [k] using hz i h k
  · exact (div_le_iff₀ k).mp (l i (mem_filter.mpr ⟨h,k⟩))

variable {I D : Type} [Fintype I]

def dot (w f : I → ℝ) : ℝ := ∑ i, w i * f i

theorem dot_sub (w f g : I → ℝ) : dot w (fun i => f i - g i) = dot w f - dot w g := by
  simp [dot, mul_sub, sum_sub_distrib]

theorem dot_mono {w f g : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    dot w f ≤ dot w g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem dot_comm [Fintype D] (w : I → ℝ) (p : D → ℝ) (f : I → D → ℝ) :
    dot w (fun i => dot p (f i)) = dot p (fun k => dot w (fun i => f i k)) := by
  simp only [dot, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => mul_left_comm ..

private def cross (d : I → ℝ) (x y : I → ℝ) (i : I) :=
  -dot y d * x i + dot x d * y i

private theorem cross_eval (d x y f : I → ℝ) :
    dot (cross d x y) f = -dot y d * dot x f + dot x d * dot y f := by
  simp only [dot, cross, add_mul, sum_add_distrib, mul_sum, mul_assoc]

/-- Eliminate one coordinate by pairing opposite rows. `s` is a finite set
of nonnegative portfolios which have settled every account outside `K`. -/
private theorem eliminate (g : I → ℝ) (d : D → I → ℝ)
    (safe : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∀ k, dot w (d k) = 0) → dot w g ≤ 0)
    (K : Finset D) (s : Finset (I → ℝ))
    (hs : ∀ w ∈ s, (∀ i, 0 ≤ w i) ∧ (∀ k, k ∉ K → dot w (d k) = 0)) :
    ∃ p : D → ℝ, ∀ w ∈ s, dot w g ≤ ∑ k ∈ K, p k * dot w (d k) := by
  classical
  induction K using Finset.induction_on generalizing s with
  | empty =>
    refine ⟨fun _ => 0, fun w hw => ?_⟩
    simpa using safe w (hs w hw).1 (fun k => (hs w hw).2 k (notMem_empty k))
  | @insert j K hj ih =>
    let z := s.filter fun w => dot w (d j) = 0
    let pos := s.filter fun w => 0 < dot w (d j)
    let neg := s.filter fun w => dot w (d j) < 0
    let t := z ∪ (pos ×ˢ neg).image (fun a => cross (d j) a.1 a.2)
    have ht : ∀ w ∈ t, (∀ i, 0 ≤ w i) ∧ (∀ k, k ∉ K → dot w (d k) = 0) := by
      intro w hw
      rcases mem_union.mp hw with hz | hm
      · obtain ⟨h, eq⟩ := mem_filter.mp hz
        refine ⟨(hs w h).1, fun k hk => ?_⟩
        by_cases e : k = j
        · rwa [e]
        exact (hs w h).2 k (by simp [e,hk])
      obtain ⟨⟨x,y⟩, hp, rfl⟩ := mem_image.mp hm
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      obtain ⟨hx,px⟩ := mem_filter.mp ha
      obtain ⟨hy,ny⟩ := mem_filter.mp hb
      constructor
      · intro i
        exact add_nonneg (mul_nonneg (neg_nonneg.mpr ny.le) ((hs x hx).1 i))
          (mul_nonneg px.le ((hs y hy).1 i))
      · intro k hk
        rw [cross_eval]
        by_cases e : k = j
        · rw [e]; ring
        have h : k ∉ insert j K := by simp [e,hk]
        simp [(hs x hx).2 k h, (hs y hy).2 k h]
    obtain ⟨p, hp⟩ := ih t ht
    let r := fun w => dot w g - ∑ k ∈ K, p k * dot w (d k)
    have hprice : ∃ a : ℝ, ∀ w ∈ s, r w ≤ a * dot w (d j) := by
      apply (one_price_iff s r (fun w => dot w (d j))).mpr
      refine ⟨fun w hw he => sub_nonpos.mpr (hp w (mem_union_left _ (mem_filter.mpr ⟨hw,he⟩))), ?_⟩
      intro x hx y hy px ny
      have hc : cross (d j) x y ∈ t := mem_union_right _ (mem_image.mpr
        ⟨(x,y), mem_product.mpr ⟨mem_filter.mpr ⟨hx,px⟩,mem_filter.mpr ⟨hy,ny⟩⟩,rfl⟩)
      have he : r (cross (d j) x y) = -dot y (d j) * r x + dot x (d j) * r y := by
        simp only [r, cross_eval, mul_add, sum_add_distrib]
        simp only [mul_sub, mul_sum]
        simp only [← mul_assoc, mul_comm (p _ ) (-dot y (d j)), mul_comm (p _) (dot x (d j))]
        ring
      have hr : r (cross (d j) x y) ≤ 0 := sub_nonpos.mpr (hp _ hc)
      rw [he] at hr
      rw [div_le_iff₀ px, ← mul_div_right_comm, le_div_iff_of_neg ny]
      linarith
    obtain ⟨a,ha⟩ := hprice
    refine ⟨Function.update p j a, fun w hw => ?_⟩
    rw [sum_insert hj, Function.update_self]
    have e : ∑ k ∈ K, Function.update p j a k * dot w (d k) =
        ∑ k ∈ K, p k * dot w (d k) := by
      refine sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (show k ≠ j from fun e => hj (e ▸ hk))]
    rw [e]
    exact sub_le_iff_le_add.mp (ha w hw)

/-- Finite pricing alternative. The right hand side admits unnormalised bets. -/
theorem price_iff [Fintype D] (g : I → ℝ) (d : I → D → ℝ) :
    (∃ p : D → ℝ, ∀ i, g i ≤ dot p (d i)) ↔
    (∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∀ k, dot w (fun i => d i k) = 0) → dot w g ≤ 0) := by
  classical
  constructor
  · rintro ⟨p, hp⟩ w hw he
    refine (dot_mono hw hp).trans ?_
    rw [dot_comm]
    rw [show (fun k => dot w (fun i => d i k)) = fun _ => 0 from funext he]
    simp [dot]
  intro h
  let unit := fun i j : I => if i = j then (1 : ℝ) else 0
  let s := univ.image unit
  have hs : ∀ w ∈ s, (∀ i, 0 ≤ w i) ∧ (∀ k : D, k ∉ univ → dot w (fun i => d i k) = 0) := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    refine ⟨fun j => ?_, by simp⟩
    simp only [unit]; split <;> simp
  obtain ⟨p, hp⟩ := eliminate g (fun k i => d i k) h univ s hs
  refine ⟨p, fun i => ?_⟩
  simpa [dot, unit, ite_mul] using hp _ (mem_image_of_mem unit (mem_univ i))

/-- An arbitrary finite lottery; indices can also label distinct commitments
with identical consequences. -/
structure Lottery (I : Type) [Fintype I] where
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  mass : ∑ i, weight i = 1

theorem Lottery.sub_const (w : Lottery I) (f : I → ℝ) (c : ℝ) :
    dot w.weight (fun i => f i - c) = dot w.weight f - c := by
  rw [dot_sub]
  simp only [dot, ← sum_mul, w.mass, one_mul]

theorem price_lottery_iff [Fintype D] (g : I → ℝ) (d : I → D → ℝ) :
    (∃ p : D → ℝ, ∀ i, g i ≤ dot p (d i)) ↔
    (∀ w : Lottery I, (∀ k, dot w.weight (fun i => d i k) = 0) → dot w.weight g ≤ 0) := by
  rw [price_iff]
  constructor
  · exact fun h w => h w.weight w.nonneg
  intro h w hw he
  by_cases hpos : ∃ i, 0 < w i
  · obtain ⟨i, hi⟩ := hpos
    have hm : 0 < ∑ i, w i := sum_pos' (fun j _ => hw j) ⟨i, mem_univ i, hi⟩
    let q : Lottery I := ⟨fun j => w j / ∑ k, w k, fun j => div_nonneg (hw j) hm.le,
      by simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hm.ne']⟩
    have eq : ∀ f : I → ℝ, dot q.weight f = dot w f / ∑ i, w i := by
      intro f
      simp only [q, dot, div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun j _ => mul_right_comm ..
    have hc := h q (fun k => by rw [eq, he, zero_div])
    rw [eq, div_le_iff₀ hm, zero_mul] at hc
    exact hc
  have hz : ∀ i, w i = 0 := fun i => le_antisymm (not_lt.mp (fun a => hpos ⟨i,a⟩)) (hw i)
  simp [dot,hz]

end Strategic
