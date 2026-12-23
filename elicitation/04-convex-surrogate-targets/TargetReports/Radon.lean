import TargetReports.Separation
import TargetReports.Grids

/-! # The Radon obstruction and the rejection staircase

A calibrated or indirectly eliciting convex report in dimension d forces
compatible decisions on two disjoint faces of every (d+1)-simplex.
For rejection this gives a global converse with integer rounding. -/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Targets

variable {Y A E : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {τ : ℝ} {m : ℕ}

namespace Sphere

abbrev Directions (Y : Type*) [Fintype Y] := Shell (Bands.total Y).ker

def part (x : Directions Y) (i : Y) := max (x.val.val i) 0

theorem mass_pos (x : Directions Y) : 0 < ∑ i, part x i := by
  have h : x.val.val ≠ 0 := by
    intro he
    have he' : x.val = 0 := Subtype.ext he
    have hn := mem_sphere_zero_iff_norm.mp x.property
    simp [he'] at hn
  obtain ⟨i,hi⟩ := Bands.upward h ((Bands.total_apply _).symm.trans x.val.property)
  exact sum_pos' (fun _ _ => le_max_right _ _) ⟨i,mem_univ _,hi.trans_le (le_max_left _ _)⟩

def side (x : Directions Y) : Law Y :=
  ⟨fun i => part x i / ∑ j, part x j,fun i => div_nonneg (le_max_right _ _) (mass_pos x).le,
    by rw [← sum_div,div_self (mass_pos x).ne']⟩

theorem sides : Continuous (obs ∘ side (Y := Y)) := by
  have h (i : Y) : Continuous (fun x : Directions Y => part x i) :=
    ((continuous_apply i).comp ((Bands.total Y).ker.subtype.continuous_of_finiteDimensional.comp
      continuous_subtype_val)).max continuous_const
  exact continuous_pi fun i => (h i).div (continuous_finsetSum _ fun j _ => h j)
    (fun x => (mass_pos x).ne')

def supp (p : Law Y) := univ.filter (fun i => 0 < p.val i)

theorem apart (x : Directions Y) : Disjoint (supp (side x)) (supp (side (-x))) := by
  refine disjoint_filter.mpr fun i _ hi hj => ?_
  have h (w : Directions Y) (hw : 0 < (side w).val i) : 0 < w.val.val i := by
    exact lt_of_not_ge fun hh => by simp [side,part,max_eq_right hh] at hw
  exact (neg_pos.mp (h (-x) hj)).not_ge (h x hi).le

/-- The contrapositive form avoids any appeal to an attained minimizer. -/
theorem radon [Nonempty Y] {G : Law Y → Set A}
    (hd : ∀ p q, Disjoint (supp p) (supp q) → Disjoint (G p) (G q)) (h : Via obs G E) :
    Fintype.card Y - 1 ≤ finrank ℝ E := by
  rw [← Bands.dim (Y := Y)]
  exact simplex side sides (fun x => hd _ _ (apart x)) h

end Sphere

namespace Reject
open Sphere

theorem support_size (hτ : (m:ℝ)*τ < 1) {p : Law Y} (h : none ∈ goal τ p) :
    m < (supp p).card := by
  have hsum : ∑ i ∈ supp p, p.val i = 1 := (sum_filter_of_ne
    (fun i _ hi => (p.property.1 i).lt_of_ne (Ne.symm hi))).trans p.property.2
  have hh := sum_le_card_nsmul (supp p) p.val τ (fun i _ => h (some i))
  rw [nsmul_eq_mul,hsum] at hh
  have ht : 0 < τ := pos_of_mul_pos_right (zero_lt_one.trans_le hh) (by positivity)
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right (hτ.trans_le hh) ht.le)

theorem supported {p : Law Y} {i : Y} (h : some i ∈ goal τ p) : i ∈ supp p := by
  refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun hn => ?_⟩
  have hs := sum_nonpos (s := univ) (fun j _ => (show p.val j ≤ p.val i from h (some j)).trans hn)
  linarith [p.property.2]

theorem radon_lower [Nonempty Y] (hn : Fintype.card Y ≤ 2*m+1) (hτ : (m:ℝ)*τ < 1)
    (h : Via obs (goal (Y := Y) τ) E) : Fintype.card Y - 1 ≤ finrank ℝ E := by
  refine radon (fun p q hd => Set.disjoint_left.mpr fun a ha hb => ?_) h
  cases a with
  | some i => exact disjoint_left.mp hd (supported ha) (supported hb)
  | none =>
    have hl := support_size hτ ha
    have hr := support_size hτ hb
    have hs := card_le_univ (supp p ∪ supp q)
    rw [card_union_of_disjoint hd] at hs
    omega

theorem staircase_lower (hτ : (m:ℝ)*τ < 1) (h : Via obs (goal (Y := Y) τ) E) :
    min (Fintype.card Y - 1) (2*m) ≤ finrank ℝ E := by
  let k := min (Fintype.card Y) (2*m+1)
  rcases Nat.eq_zero_or_pos k with hk|hk
  · unfold k at hk; omega
  let _ : NeZero k := ⟨hk.ne'⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin k) ≤ Fintype.card Y
    by rw [Fintype.card_fin]; exact min_le_left _ _)
  have hh := radon_lower (by rw [Fintype.card_fin]; exact min_le_right _ _) hτ (face e h)
  rw [Fintype.card_fin] at hh
  unfold k at hh; omega

/-- Every open step, for any finite number of classes. -/
theorem staircase [Nonempty Y] (h₁ : (m:ℝ)*τ < 1) (h₂ : 1 < (m+1:ℝ)*τ) :
    Exact obs (goal (Y := Y) τ) (min (Fintype.card Y - 1) (2*m)) := by
  refine ⟨?_,fun k h => by simpa using staircase_lower h₁ h⟩
  rcases le_total (Fintype.card Y - 1) (2*m) with hn|hn
  · rw [min_eq_left hn]; exact upper τ
  rw [min_eq_right hn]; exact Gate.upper h₂

end Reject
end ConvexReports.Targets
