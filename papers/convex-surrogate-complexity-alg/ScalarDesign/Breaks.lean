import ScalarDesign.Segment

/-!
Breakpoint accounting for arbitrary scalar piecewise affine losses. A chart
includes its two finite endpoints by continuity. This proof does not require
convexity: boundedness rules out descent out either unbounded tail.
-/

open Finset ConvexReports
open scoped Classical
noncomputable section
namespace ScalarDesign.Breaks

def Clear (B : Finset ℝ) (x u : ℝ) :=
  ∀ b ∈ B, b ≤ min x u ∨ max x u ≤ b

def Piecewise (B : Finset ℝ) (F : ℝ → ℝ) :=
  ∀ x, x ∉ B → ∃ s : ℝ, ∀ u, Clear B x u → F u = F x + s * (u-x)

def sites (B : Finset ℝ) := if B.Nonempty then B else {0}

theorem left {B : Finset ℝ} {x : ℝ} (h : ∃ b ∈ B, b < x) :
    ∃ u ∈ B, u < x ∧ Clear B x u := by
  let W := B.filter (· < x)
  have hn : W.Nonempty := by obtain ⟨b,hb,h⟩ := h; exact ⟨b,mem_filter.mpr ⟨hb,h⟩⟩
  obtain ⟨hb,hx⟩ := mem_filter.mp (W.max'_mem hn)
  refine ⟨_,hb,hx,fun b hB => ?_⟩
  rw [min_eq_right hx.le,max_eq_left hx.le]
  rcases lt_or_ge b x with hlt|hge
  · exact .inl (le_max' W b (mem_filter.mpr ⟨hB,hlt⟩))
  exact .inr hge

theorem right {B : Finset ℝ} {x : ℝ} (h : ∃ b ∈ B, x < b) :
    ∃ u ∈ B, x < u ∧ Clear B x u := by
  let W := B.filter (x < ·)
  have hn : W.Nonempty := by obtain ⟨b,hb,h⟩ := h; exact ⟨b,mem_filter.mpr ⟨hb,h⟩⟩
  obtain ⟨hb,hx⟩ := mem_filter.mp (W.min'_mem hn)
  refine ⟨_,hb,hx,fun b hB => ?_⟩
  rw [min_eq_left hx.le,max_eq_right hx.le]
  rcases lt_or_ge x b with hlt|hge
  · exact .inr (min'_le W b (mem_filter.mpr ⟨hB,hlt⟩))
  exact .inl hge

theorem reachable {B : Finset ℝ} {F : ℝ → ℝ} (h : Piecewise B F)
    (hb : BddBelow (Set.range F)) (x : ℝ) : ∃ v ∈ sites B, F v ≤ F x := by
  have mem (v) (hv : v ∈ B) : v ∈ sites B := by
    rw [sites,if_pos (show B.Nonempty from ⟨_,hv⟩)]; exact hv
  by_cases hx : x ∈ B
  · exact ⟨x,mem _ hx,le_rfl⟩
  obtain ⟨s,hs⟩ := h x hx
  obtain ⟨m,hm⟩ := hb
  have absurd_tail (hn : s ≠ 0) (hc : Clear B x (x+(m-F x-1)/s)) : False := by
    have he := hs _ hc
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hn] at he
    have hle : m ≤ F (x+(m-F x-1)/s) := hm (Set.mem_range_self _)
    linarith
  have ha : m-F x-1 < 0 := by linarith [show m ≤ F x from hm (Set.mem_range_self x)]
  rcases lt_trichotomy 0 s with hp|e|hn
  · by_cases hl : ∃ b ∈ B, b < x
    · obtain ⟨v,hv,hle,he⟩ := left hl
      refine ⟨v,mem _ hv,?_⟩
      rw [hs _ he]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hle.le))
    refine (absurd_tail hp.ne' (fun b h' => .inr ?_)).elim
    have hd := div_neg_of_neg_of_pos ha hp
    rw [max_eq_left (by linarith)]
    exact le_of_not_gt fun hlt => hl ⟨_,h',hlt⟩
  · have same (v) (hc : Clear B x v) : F v ≤ F x := by rw [hs _ hc,← e]; simp
    by_cases hl : ∃ b ∈ B, b < x
    · obtain ⟨v,hv,_,he⟩ := left hl
      exact ⟨v,mem _ hv,same _ he⟩
    by_cases hr : ∃ b ∈ B, x < b
    · obtain ⟨v,hv,_,he⟩ := right hr
      exact ⟨v,mem _ hv,same _ he⟩
    have he : B = ∅ := eq_empty_iff_forall_notMem.mpr fun b hb => by
      have h1 := le_of_not_gt fun hlt : b < x => hl ⟨_,hb,hlt⟩
      have h2 := le_of_not_gt fun hlt : x < b => hr ⟨_,hb,hlt⟩
      exact hx ((le_antisymm h2 h1) ▸ hb)
    exact ⟨0,by simp [sites,he],same 0 (by simp [Clear,he])⟩
  by_cases hr : ∃ b ∈ B, x < b
  · obtain ⟨v,hv,hle,he⟩ := right hr
    refine ⟨v,mem _ hv,?_⟩
    rw [hs _ he]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hn.le (sub_nonneg.mpr hle.le))
  refine (absurd_tail hn.ne (fun b h' => .inl ?_)).elim
  have hd := div_pos_of_neg_of_neg ha hn
  rw [min_eq_left (by linarith)]
  exact le_of_not_gt fun hlt => hr ⟨_,h',hlt⟩

variable {Y I A : Type*} [Fintype Y] {L : Y → ℝ → ℝ} {B : Y → Finset ℝ}

theorem add_sections (h : ∀ y, Piecewise (B y) (L y)) (p : Y → ℝ) :
    Piecewise (univ.biUnion B) (risk L p) := by
  intro x hx
  have sub (y : Y) : B y ⊆ univ.biUnion B :=
    fun _ hb => mem_biUnion.mpr ⟨y,mem_univ _,hb⟩
  choose s hs using fun y => h y x (fun he => hx (sub y he))
  refine ⟨∑ y, p y * s y, fun u hu => ?_⟩
  simp only [risk,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [hs y u (fun b hb => hu b (sub y hb))]
  ring

/-- Distinct required actions force distinct common breakpoints. -/
theorem count [Fintype I] (hi : 2 ≤ Fintype.card I) (p : I → Y → ℝ) (f : ℝ → I)
    (h : ∀ y, Piecewise (B y) (L y)) (hc : Calibrated p (fun i => {i}) L f) :
    Fintype.card I ≤ ∑ y, #(B y) := by
  let U := univ.biUnion B
  have ex (i : I) : ∃ v : ↥(sites U), f v = i := by
    obtain ⟨hb,x,ε,hε,hx⟩ := hc i
    obtain ⟨v,hv,hle⟩ := reachable (add_sections h (p i)) hb x
    refine ⟨⟨v,hv⟩,?_⟩
    by_contra hn
    exact hle.not_gt ((lt_add_of_pos_right _ hε).trans_le (hx v hn))
  choose v hv using ex
  have hle := Fintype.card_le_of_injective v
    (show Function.Injective v from fun i j e => (hv i).symm.trans (by rw [e,hv]))
  rw [Fintype.card_coe,sites] at hle
  split at hle
  · exact hle.trans card_biUnion_le
  rw [card_singleton] at hle
  omega

theorem bits {k : ℕ} (hk : 0 < k) (p : (Fin k → Bool) → Y → ℝ)
    (f : ℝ → Fin k → Bool) (h : ∀ y, Piecewise (B y) (L y))
    (hc : Calibrated p (fun i => {i}) L f) : 2^k ≤ ∑ y, #(B y) := by
  have he : Fintype.card (Fin k → Bool) = 2^k := by simp
  have hcard : 2 ≤ Fintype.card (Fin k → Bool) := by
    rw [he]
    exact le_self_pow₀ (by decide) hk.ne'
  rw [← he]
  exact count hcard p f h hc

end ScalarDesign.Breaks
