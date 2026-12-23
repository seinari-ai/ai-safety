import Perspective

/-! # An intrinsic rank for Bayes values

Whenever a potential realizes all lines on which a target is constant,
the largest codimension is attained on a germ and computes exact cost.
For the optimal expected score of an identifiable report this rank is
obtained by adjoining one row, the active score's slope, point by point.
-/
noncomputable section
open Set Module Filter
open scoped Topology Classical
namespace EDim

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A B : Type*} {G : X → A}
    {U W : Set X} {k d : ℕ}

namespace Atlas
variable (s : Atlas U G k)

/-- Every locally constant line belongs to the atlas. -/
def CompleteLines : Prop := ∀ x ∈ U, ∀ v : X, (∀ᶠ t : ℝ in 𝓝 0, G x = G (x+t • v)) → v ∈ s.K x

variable [FiniteDimensional ℝ X]

lemma local_bound (h : s.CompleteLines) {x : X} (hx : x ∈ U) :
    finrank ℝ X ≤ germ G x + finrank ℝ (s.K x) := by
  obtain ⟨T,ht,to',tc,⟨q⟩⟩ := germ_works G x
  let a := q.atlas tc
  have incl : a.K x ≤ s.K x := by
    intro v hv
    apply h x hx v
    filter_upwards [along to' ht v] with t hb
    apply a.refines x ht _ hb ((a.cell _ ht _ hb).mpr _)
    rw [add_sub_cancel_left]; exact (a.K _).smul_mem _ hv
  exact (a.size x ht).trans (Nat.add_le_add_left (Submodule.finrank_mono incl) _)

theorem complete_iff (h : s.CompleteLines) (ho : IsOpen U) :
    Feasible U G d ↔ ∀ x ∈ U, finrank ℝ X ≤ d + finrank ℝ (s.K x) := by
  constructor
  · intro q x hx
    exact (s.local_bound h hx).trans
      (Nat.add_le_add_right ((germ_le_cost ho s.cv.1 hx).trans q.bound) _)
  · intro size
    let a : Atlas U G d := { s with size := size }
    exact a.realize ho

theorem complete_germ (h : s.CompleteLines) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ x ∈ U, germ G x = cost U G := by
  obtain ⟨x,hx,hu⟩ := s.witness ho hn
  have hl := s.local_bound h hx
  exact ⟨x,hx,le_antisymm (germ_le_cost ho s.cv.1 hx) (by omega)⟩

theorem complete_pair [FiniteDimensional ℝ Y] {T : Set Y}
    (h : s.CompleteLines) (ho : IsOpen U) (hn : U.Nonempty)
    (to' : IsOpen T) (tc : Convex ℝ T) (tn : T.Nonempty) (H : Y → B) :
    cost (U ×ˢ T) (pair G H) = cost U G + cost T H := by
  obtain ⟨x,hx,eq⟩ := s.complete_germ h ho hn
  exact cost_pair ho s.cv.1 to' tc tn hx eq

end Atlas

/-- A strictly increasing, strictly convex change of scale leaves exactly
those affine intervals on which the original function is constant. -/
lemma exp_flat {f : X → ℝ} (hc : ConvexOn ℝ U f) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    Flat (Real.exp ∘ f) x y ↔ Flat f x y ∧ f x = f y := by
  let m := midpoint ℝ x y
  change 2 * Real.exp (f m) = Real.exp (f x) + Real.exp (f y) ↔
    2 * f m = f x + f y ∧ f x = f y
  have le : f m ≤ (1/2:ℝ) * f x + (1/2:ℝ) * f y := by
    linarith [show 2 * f m ≤ f x + f y from mid_le hc hx hy]
  constructor
  · intro h
    have he : f x = f y := by
      by_contra ne
      have he := strictConvexOn_exp.2 (mem_univ _) (mem_univ _) ne
        (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at he
      linarith [Real.exp_monotone le]
    rw [← he] at h
    have hh : f m = f x := Real.exp_injective (by linarith)
    exact ⟨by linarith,he⟩
  · rintro ⟨h,he⟩
    rw [show f m = f x by linarith,← he]; ring

namespace Scheme
variable (s : Scheme U G k)

/-- Joint kernel of the report equations and active score. -/
def cash (x : X) := (s.V (s.report x)).ker ⊓ (s.a (s.report x)).ker

lemma cash_iff {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    y-x ∈ s.cash x ↔ s.report x = s.report y ∧ s.value x = s.value y := by
  have he : y-x ∈ (s.V (s.report x)).ker ↔ s.report x = s.report y := by
    rw [← s.identify x hx y hy,LinearMap.mem_ker,map_sub]
    have hz := (s.identify x hx x hx).mpr rfl
    rw [sub_eq_zero,← hz,add_left_inj]
  rw [cash,Submodule.mem_inf,he,LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact and_congr_right fun h => by simp only [value,score,h,add_left_inj,eq_comm]

/-- An explicit potential realizing the joint kernel. -/
def reward (hc : Convex ℝ U) : Atlas U s.value (finrank ℝ X) where
  f := Real.exp ∘ s.value
  cv := by
    refine ⟨hc,fun x hx y hy a b ha hb hab => ?_⟩
    exact (Real.exp_monotone ((s.convex hc).2 hx hy ha hb hab)).trans
      (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)
  K := s.cash
  size x _ := Nat.le_add_right _ _
  cell x hx y hy := by
    rw [exp_flat (s.convex hc) hx hy,s.equal_iff hc hx hy,s.cash_iff hx hy]
  refines x hx y hy h := ((exp_flat (s.convex hc) hx hy).mp h).2

lemma reward_complete (ho : IsOpen U) (hc : Convex ℝ U) : (s.reward hc).CompleteLines := by
  intro x hx v he
  have ht : Tendsto (fun r : ℝ => (1/2:ℝ)*r) (𝓝 0) (𝓝 0) := by
    have c : Continuous (fun r : ℝ => (1/2:ℝ)*r) := continuous_const.mul continuous_id
    simpa using c.tendsto 0
  obtain ⟨t,ht',hy,hv,hm⟩ := ((along ho hx v).and (he.and (ht.eventually he))).exists_gt
  apply (((s.reward hc).K x).smul_mem_iff ht'.ne').mp
  rw [← add_sub_cancel_left x (t • v),← (s.reward hc).cell _ hx _ hy]
  have mid : midpoint ℝ x (x+t • v) = x+((1/2:ℝ)*t) • v := by rw [mid_smul]; module
  change 2 * Real.exp (s.value (midpoint ℝ x (x+t • v))) = Real.exp (s.value x) + Real.exp (s.value (x+t • v))
  rw [mid,← hm,← hv]; ring

variable [FiniteDimensional ℝ X]

/-- The cost of a Bayes reward is the largest rank of the stacked equations,
without any full-rank or uniform-rank assumption. -/
theorem reward_iff (ho : IsOpen U) (hc : Convex ℝ U) :
    Feasible U s.value d ↔ ∀ x ∈ U, finrank ℝ X ≤ d + finrank ℝ (s.cash x) :=
  (s.reward hc).complete_iff (s.reward_complete ho hc) ho

theorem reward_pair [FiniteDimensional ℝ Y] {T : Set Y}
    (ho : IsOpen U) (hc : Convex ℝ U) (hn : U.Nonempty)
    (to' : IsOpen T) (tc : Convex ℝ T) (tn : T.Nonempty) (H : Y → B) :
    cost (U ×ˢ T) (pair s.value H) = cost U s.value + cost T H :=
  (s.reward hc).complete_pair (s.reward_complete ho hc) ho hn to' tc tn H

end Scheme
end EDim
