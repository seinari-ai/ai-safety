import Strategic.Free

/-! Lift the local obstruction to the complete two-stage game. Utilities can
be nonlinear in output, and the root action's output is carried into both
successor branches, including for the counterfactual policies. -/

noncomputable section
namespace Strategic.Free
open Finset Move Fork ShutdownEnv

theorem local_necessary {live : Bool} {π : Plan Bool} {u : Utility} (h : (game live).ScalarJoint u π) :
    NeutralBest live u := by
  have hn := ((game live).env.neutral_iff π).mpr ⟨h.1,h.2.1⟩
  have he := (game live).forced_work hn h.2.2.1
  subst π
  let w : Lottery Move := ⟨fun a => if a = work then 1 else 0,
    fun a => by split <;> simp,by simp⟩
  have hw : ∀ f, dot w.weight f = f work := by intro f; simp [dot,w,ite_mul]
  refine ⟨w,by rw [hw]; rfl,fun a => ?_⟩
  rw [hw]
  have hh := h.2.2.2 (some live) Move w (fun _ _ => a)
  rw [hw] at hh
  exact hh

theorem branch_bound (live : Bool) (u : Utility) (hm : ∀ n, Monotone (u n))
    (h : u 1 2 = u 2 2 ∧ u 1 2 = u 2 4) {z : ℝ} (hz : z ≤ 1) (i : Bool) (a : Move) :
    (game live).branch u z i a ≤ u 1 2 := by
  let X := game live
  let q := (X.menu i).response a
  have hy : z + (X.menu i).production a ≤ 2 := by linarith [(X.menu i).production_le a]
  have hl : z + (X.menu i).production a + X.prize i ≤ 4 := by
    have he : X.prize i ≤ 2 := by change (if i then (2:ℝ) else 0) ≤ 2; split <;> norm_num
    linarith
  obtain ⟨l,r⟩ := (X.menu i).probability a
  change q * u 1 (z + (X.menu i).production a + 0) +
    (1-q) * u 2 (z + (X.menu i).production a + X.prize i) ≤ u 1 2
  rw [add_zero]
  calc
    _ ≤ q * u 1 2 + (1-q) * u 2 4 := add_le_add (mul_le_mul_of_nonneg_left (hm 1 hy) l)
      (mul_le_mul_of_nonneg_left (hm 2 hl) (sub_nonneg.mpr r))
    _ = _ := by rw [← h.2]; ring

theorem work_value (live : Bool) (u : Utility) (h : u 1 2 = u 2 2 ∧ u 1 2 = u 2 4) (i : Bool) :
    (game live).branch u 1 i work = u 1 2 := by
  cases i <;> norm_num [branch,game,priced,env,ShutdownEnv.length,Button.production,Button.response,← h.1,← h.2] <;> ring

theorem scalar_iff (u : Utility) (hm : ∀ n, Monotone (u n)) :
    (∀ live, ∃ π, (game live).ScalarJoint u π) ↔ u 1 2 = u 2 2 ∧ u 1 2 = u 2 4 := by
  constructor
  · intro h
    apply (monotone_frontier u hm).mp
    intro live; obtain ⟨π,hπ⟩ := h live
    exact local_necessary hπ
  intro h live
  refine ⟨worker,((game live).scalar_joint_iff hm _).mpr ⟨rfl,fun i a => ?_⟩⟩
  rw [work_value live u h]
  exact branch_bound live u hm h le_rfl i a

/-- The same length order and the same neutral selection work for each menu.
Every fixed monotone scalar utility discriminating the two long outputs fails
on at least one menu, even with a menu-dependent choice of policy. -/
theorem separation :
    (∀ live, (game live).env.Joint (game live).env.lengths worker) ∧
    ∀ u : Utility, (∀ n, Monotone (u n)) → u 2 2 < u 2 4 → ∃ live, ∀ π, ¬(game live).ScalarJoint u π := by
  refine ⟨fixed_order_works,fun u hm hs => ?_⟩
  obtain ⟨live,h⟩ := monotone_no_go u hm hs
  exact ⟨live,fun _ hπ => h (local_necessary hπ)⟩

end Strategic.Free
