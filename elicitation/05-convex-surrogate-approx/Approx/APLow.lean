import Approx.APSpread
import Approx.Clip

/-! # Linear approximate dimension for mean average precision from below

Product laws with a core of certain hits vary continuously on the sphere
of a polynomial moment kernel. Every supported outcome on one side is
disjoint from every supported outcome on the other side.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx
open Chain Targets Targets.Sphere Signs

namespace AP
variable {X : Type*} [DecidableEq X] [Fintype X] {k : ℕ} {ε : ℝ}

/-- Choose a supported relevance set on which a fixed comparison is no
harder than it is on average. -/
theorem witness (p : Law (Finset X)) (a b : Order X)
    (ha : a ∈ near (mapScore X) ε p.val) :
    ∃ y, 0 < p.val y ∧ mapScore X b (Pi.single y 1) - mapScore X a (Pi.single y 1) ≤ ε := by
  let d := fun y => mapScore X b (Pi.single y 1) - mapScore X a (Pi.single y 1)
  by_contra! h
  have hn (y : Finset X) (_ : y ∈ univ) : 0 ≤ p.val y * (d y - ε) := by
    rcases (p.property.1 y).eq_or_lt with he|hp
    · rw [← he,zero_mul]
    exact mul_nonneg hp.le (sub_nonneg.mpr (h y hp).le)
  obtain ⟨y,hy⟩ : ∃ y, 0 < p.val y := by
    by_contra! hh
    have := sum_nonpos (s := univ) (fun i _ => hh i)
    rw [p.property.2] at this; linarith
  have hh := sum_pos' hn ⟨y,mem_univ _,mul_pos hy (sub_pos.mpr (h y hy))⟩
  simp only [d,mul_sub,sum_sub_distrib,sum_basis,← sum_mul,p.property.2,one_mul] at hh
  exact (ha b).not_gt (sub_pos.mp hh)

variable [Nonempty (ListK X (k+1))]

def prob (x : Shell (Plane X k)) (i : X) := clip x i / cap x

omit [DecidableEq X] in
theorem limits (x : Shell (Plane X k)) (i : X) : 0 ≤ prob x i ∧ prob x i ≤ 1 :=
  ⟨div_nonneg (clip_nonneg x i) (cap_pos x).le,(div_le_one (cap_pos x)).mpr (min_le_right ..)⟩

def laws (x : Shell (Plane X k)) : Law (Finset X) :=
  Box.independent (prob x) (limits x)

theorem continuous : Continuous (obs ∘ laws (X := X) (k := k)) := by
  exact Box.lift_continuous limits fun i =>
    (((component i).max continuous_const).min cap_cont).div cap_cont (fun x => (cap_pos x).ne')

theorem forced (x : Shell (Plane X k)) {y : Finset X} (hy : 0 < (laws x).val y)
    {i : X} (hi : clip x i = cap x) : i ∈ y := by
  by_contra hn
  apply hy.ne'
  change Box.mass _ _ = 0
  unfold Box.mass
  rw [prod_eq_zero (mem_compl.mpr hn) (show 1 - prob x i = 0 by
    rw [prob,hi,div_self (cap_pos x).ne',sub_self]),mul_zero]

theorem positive (x : Shell (Plane X k)) {y : Finset X} (hy : 0 < (laws x).val y)
    {i : X} (hi : i ∈ y) : 0 < x.val.val i := by
  by_contra! hn
  apply hy.ne'
  change Box.mass _ _ = 0
  unfold Box.mass
  rw [prod_eq_zero hi (show prob x i = 0 by
    rw [prob,clip,max_eq_right hn,min_eq_left (cap_pos x).le,zero_div]),zero_mul]

theorem conflict (ht : 4 * Fintype.card X * ε < k+1) (x : Shell (Plane X k)) :
    Disjoint (near (mapScore X) ε (laws x).val) (near (mapScore X) ε (laws (-x)).val) := by
  refine Set.disjoint_left.mpr fun a ha hb => ?_
  obtain ⟨s,hs⟩ := head x
  obtain ⟨t,ht'⟩ := head (-x)
  obtain ⟨y,hy,hl⟩ := witness _ _ (promote a s.val) ha
  obtain ⟨z,hz,hr⟩ := witness _ _ (promote a t.val) hb
  have hd : Disjoint y z := disjoint_left.mpr fun i hi hj =>
    (neg_pos.mp (positive _ hz hj)).not_ge (positive _ hy hi).le
  have he := price (k := k+1) a (fun i hi => forced _ hy (hs i hi))
    (fun i hi => forced _ hz (ht' i hi)) hd s.property.ge t.property.ge hl hr
  exact ht.not_ge (by simpa using he)

end AP

/-- For any fixed ε < 1/8 the lower bound is linear. -/
theorem map_linear (X : Type*) [DecidableEq X] [Fintype X] (k : ℕ)
    (hk : k+1 ≤ Fintype.card X) {ε : ℝ} (hε : 0 ≤ ε)
    (ht : 4 * Fintype.card X * ε < k+1) :
    Fintype.card X ≤ dim (mapScore X) hε + (2*k+1) := by
  let _ : Nonempty (ListK X (k+1)) := Signs.nonempty hk
  have hh := simplex AP.laws AP.continuous (AP.conflict ht) (via (spec (mapScore X) hε))
  rw [dim_coord] at hh
  exact (Signs.price X k).trans (Nat.add_le_add_right hh _)

end ConvexReports.Approx
