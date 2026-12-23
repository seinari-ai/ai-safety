import ConvexReports.Reject

/-!
# Conditional regret to a calibration gap

A dimension-free reduction for finite actions, followed by the three-report
coordinate upper bound for classification with rejection at cost one half.
-/

noncomputable section
open Set
open scoped Classical
namespace ConvexReports

variable {Y I A E : Type*} [Fintype Y] [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : I → Vector Y} {L : Loss Y E} {ψ : E → A} {g : I → A → ℝ}

theorem finite_margin (f : A → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, (∀ c, f a - f c < ε) → ∀ c, f a ≤ f c := by
  let S := Finset.univ.filter (fun z : A × A => 0 < f z.1 - f z.2)
  rcases S.eq_empty_or_nonempty with h|h
  · refine ⟨1,by norm_num,fun a _ c => le_of_not_gt fun hlt => ?_⟩
    have hm : (a,c) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_pos.mpr hlt⟩
    simp [h] at hm
  · obtain ⟨z,hz,hm⟩ := S.exists_min_image (fun z => f z.1 - f z.2) h
    refine ⟨_,(Finset.mem_filter.mp hz).2,fun a ha c => le_of_not_gt fun hlt => ?_⟩
    exact (ha c).not_ge (hm (a,c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_pos.mpr hlt⟩))

theorem both_of_regret (hc : ConvexLoss L) (hmin : ∀ i, ∃ z, Best L (P i) z)
    (hr : ∀ i z, Best L (P i) z → ∀ u c, g i (ψ u) - g i c ≤ risk L (P i) u - risk L (P i) z) :
    BothVia P (fun i => {a | ∀ c, g i a ≤ g i c}) E := by
  choose z hz using hmin
  refine both_of_excess ψ z hc hz (fun i => ?_)
  obtain ⟨ε,hε,hm⟩ := finite_margin (g i)
  exact ⟨ε,hε,fun u hu => hm _ fun c => (hr i _ (hz i) u c).trans_lt hu⟩

namespace Probe

/-- For every finite number of labels, a nonnegative finite-valued convex
polyhedral surrogate in dimension three with an explicit consistent link.
Theorems `dimension`, `nonneg`, `convex`, `regret` give the component facts. -/
theorem three (Y : Type*) [Fintype Y] : BothVia (Law.p (Y := Y)) correct Report :=
  both_of_regret (L := loss code) (ψ := link code) (g := target)
    (fun _ => convex _) (fun p => attainment p _) (fun _ _ hz => regret spaced hz)

end Probe
end ConvexReports
