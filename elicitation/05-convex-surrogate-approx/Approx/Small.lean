import Approx.Mass

/-! # Exact small-alphabet staircase -/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx
open Targets

variable {X Y : Type*} [Fintype X] [Nontrivial X] [Fintype Y] {ε : ℝ} {m : ℕ}

namespace Tent

theorem upper (e : Option X ≃ Y) (hε : avg X ≤ ε) :
    BothVia (laws Y) (fun p => near (mode Y) ε p.val) (Space X) := by
  choose ψ _ hψ using fun u : Space X => univ.exists_max_image (wt u) univ_nonempty
  choose w _ hw using fun p : Law Y => univ.exists_max_image (val e p) univ_nonempty
  have hb (p : Law Y) : w p ∈ winners (val e p) := fun j => hw p j (mem_univ j)
  have he (p : Law Y) (u : Space X) := transfer u (hb p) (i := ψ u) (fun i => hψ u i (mem_univ _))
  have ha : 0 < avg (Option X) := one_div_pos.mpr size_pos
  refine both_of_excess (e ∘ ψ) (site ∘ w) (convex e) (fun p u => ?_) (fun p => ?_)
  · change risk (loss e) p.val (site (w p)) ≤ _
    rw [risk_site]; linarith [he p u,mul_nonneg ha.le (sub_nonneg.mpr (hb p (ψ u)))]
  obtain ⟨δ,hδ,hg⟩ := finite_margin (fun j => - val e p j)
  refine ⟨avg (Option X) * δ, mul_pos ha hδ,fun u hu i => ?_⟩
  change risk (loss e) p.val u - risk (loss e) p.val (site (w p)) < _ at hu
  rw [risk_site] at hu
  have h₁ : val e p (w p) - val e p (ψ u) < δ :=
    lt_of_mul_lt_mul_left (by linarith [he p u]) ha.le
  obtain ⟨j,rfl⟩ := e.surjective i
  have hh := hg (ψ u) (fun c => by linarith [hb p c]) j
  change p.val (e j) - p.val (e (ψ u)) ≤ ε
  linarith [(val_bounds e p j).1,(val_bounds e p (ψ u)).2.1]

end Tent

variable [Nonempty Y]

/-- A single dimension disappears at, and including, the first reciprocal. -/
theorem first_drop (hε : 0 ≤ ε) (hn : 3 ≤ Fintype.card Y)
    (ht : 1 ≤ ((Fintype.card Y-1:ℕ):ℝ)*ε) : dim (mode Y) hε ≤ Fintype.card Y-2 := by
  let i := Classical.arbitrary Y
  let J := {j : Y // j ≠ i}
  let e : Option J ≃ Y := Equiv.optionSubtypeNe i
  have h : Fintype.card J + 1 = Fintype.card Y := Fintype.card_option.symm.trans
    (Fintype.card_congr e)
  have hc : Fintype.card J = Fintype.card Y - 1 := by omega
  let _ : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hh : Tent.avg J ≤ ε := (div_le_iff₀' Tent.size_pos).mpr (by rw [Tent.size,hc]; exact ht)
  refine minimal hε (can_of_both (Tent.upper e hh) ?_)
  rw [Tent.Space,Bands.dim]; omega

theorem mode_middle (hε : 0 ≤ ε) (hn : 3 ≤ Fintype.card Y)
    (ht : 1 ≤ ((Fintype.card Y-1:ℕ):ℝ)*ε) (hr : (m:ℝ)*ε < 1)
    (hs : Fintype.card Y ≤ 2*m+1) : dim (mode Y) hε = Fintype.card Y-2 := by
  refine le_antisymm (first_drop hε hn ht) ?_
  have h := mode_lower Y hε hr; omega

/-- For every alphabet, including the reciprocal endpoints. -/
theorem mode_curve (hε : 0 ≤ ε) (hn : 3 ≤ Fintype.card Y)
    (hl : 1 ≤ (m+1:ℝ)*ε) (hr : (m:ℝ)*ε < 1) :
    dim (mode Y) hε = if ((Fintype.card Y-1:ℕ):ℝ)*ε < 1 then Fintype.card Y-1
      else min (Fintype.card Y-2) (2*m-1) := by
  split
  · exact mode_full hε ‹_›
  next h =>
    rcases le_total (2*m+1) (Fintype.card Y) with hs|hs
    · rw [mode_staircase hε hl hr hs]; omega
    rw [mode_middle hε hn (not_lt.mp h) hr hs]; omega

end ConvexReports.Approx
