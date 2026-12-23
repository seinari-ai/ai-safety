import Approx.Comparisons

/-! # Sharp large-alphabet dimension of approximate multiclass classification -/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx
open Targets Relative

variable {m : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y] {ε : ℝ}

theorem mode_surrogate [NeZero m] (hl : 1 ≤ (m+1:ℝ)*ε) :
    BothVia (laws Y) (fun p => near (mode Y) ε p.val) (Relative.Space m) := by
  let e := Probe.code (Y := Y)
  refine compact_scores (L := Relative.loss e m) convexity coercive
    (score e) continuous_score Prod.snd (fun p u hb a ha i => ?_)
  rcases le_or_gt (p.val i) ε with ht|ht
  · exact (sub_le_self _ (p.property.1 a.2)).trans ht
  obtain ⟨k,hk⟩ := cover p e i hl ht
  exact sub_le_comm.mp (hk.trans (Relative.compare Probe.spaced hb a.1 k a.2 i
    ((sub_pos.mpr ht).trans_le hk) (ha (k,i))))

theorem mode_upper (Y : Type*) [Fintype Y] [Nonempty Y]
    (hε : 0 ≤ ε) (hl : 1 ≤ (m+1:ℝ)*ε) : dim (mode Y) hε ≤ 2*m-1 := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · simp only [Nat.cast_zero,zero_add,one_mul] at hl
    exact minimal hε (can_of_both (Targets.zero (Classical.arbitrary Y)
      (fun p i => (sub_le_self _ (p.property.1 _)).trans ((Gate.prob p i).trans hl)))
      (dim_coord _))
  let _ : NeZero m := ⟨hm.ne'⟩
  exact minimal hε (can_of_both (mode_surrogate hl) dim_space)

theorem mode_staircase (hε : 0 ≤ ε) (hl : 1 ≤ (m+1:ℝ)*ε) (hr : (m:ℝ)*ε < 1)
    (hn : 2*m+1 ≤ Fintype.card Y) : dim (mode Y) hε = 2*m-1 := by
  refine le_antisymm (mode_upper Y hε hl) ?_
  have hh := mode_lower Y hε hr; omega

end ConvexReports.Approx
