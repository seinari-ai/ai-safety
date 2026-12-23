import SmoothRates.Projection

/-! Rounding all outcomes together gives a comparison uniform in the noise. -/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates.Polyhedral

variable {E Y J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Finite J] [Finite Y] [Nonempty J]
  (D : J → Panel Y E) {α B : ℝ}

def BoundedSlopes (B : ℝ) := ∀ (j : J) (y : Y) (v : E), |(D j).slope y v| ≤ B * ‖v‖

omit [Nonempty J] in
theorem bound : ∃ B : ℝ, 0 < B ∧ BoundedSlopes D B := by
  let g (p : J × Y) := LinearMap.toContinuousLinearMap ((D p.1).slope p.2)
  obtain ⟨b,hb⟩ := (finite_range (fun p => ‖g p‖)).bddAbove
  refine ⟨max 1 b,lt_of_lt_of_le one_pos (le_max_left _ _),fun j y v => ?_⟩
  rw [← Real.norm_eq_abs]
  exact ((g (j,y)).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((hb (mem_range_self (j,y))).trans (le_max_right _ _)) (norm_nonneg _))

omit [FiniteDimensional ℝ E] [Finite Y] [Nonempty J] in
theorem under (j : J) : (D j).Under (Panel.roof D) := Panel.under_roof (Panel.bounded_finite D) j

omit [FiniteDimensional ℝ E] [Finite Y] in
theorem movement (hB : BoundedSlopes D B) (y : Y) (x h : E) :
    Panel.roof D y x ≤ Panel.roof D y (x+h) + B*‖h‖ := by
  apply Panel.roof_le
  intro j
  have hl := under D j y (x+h)
  rw [Panel.eval,map_add] at hl
  rw [Panel.eval]
  linarith [(abs_le.mp (hB j y h)).1]

def rows (D : J → Panel Y E) : E →ₗ[ℝ] Vector (Y × J × J) :=
  LinearMap.pi fun p => (D p.2.2).slope p.1 - (D p.2.1).slope p.1

def constants (D : J → Panel Y E) : Vector (Y × J × J) :=
  fun p => (D p.2.2).offset p.1 - (D p.2.1).offset p.1

def slack (y : Y) (j : J) (x : E) := Panel.roof D y x - (D j).eval y x

omit [FiniteDimensional ℝ E] [Finite Y] [Finite J] [Nonempty J] in
theorem entry (y : Y) (j k : J) (x : E) :
    rows D x (y,j,k) + constants D (y,j,k) = (D k).eval y x - (D j).eval y x := by
  change (D k).slope y x - (D j).slope y x + ((D k).offset y - (D j).offset y) = _
  unfold Panel.eval; ring

/-- Rounding can discard a uniform amount of slack before rescaling. -/
theorem shrink (ha : 0 < α) (hb : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, ∃ r, ∀ y j, α * slack D y j r ≤ max 0 (slack D y j x - δ) := by
  obtain ⟨δ,hδ,h⟩ := Projection.round (rows D) (constants D) ha hb
  refine ⟨δ,hδ,fun x => ?_⟩
  let s (p : Y × J × J) := slack D p.1 p.2.1 x
  have hs (p : Y × J × J) : rows D x p + constants D p ≤ s p := by
    obtain ⟨y,j,k⟩ := p
    rw [entry]; exact sub_le_sub_right (under D k y x) _
  obtain ⟨r,hr⟩ := h s ⟨x,hs⟩
  refine ⟨r,fun y j => ?_⟩
  rw [slack,← le_div_iff₀' ha,sub_le_iff_le_add]
  apply Panel.roof_le
  intro k
  have hh := hr (y,j,k)
  rw [entry,← le_div_iff₀' ha,sub_le_iff_le_add] at hh
  exact hh

/-- The report `r` depends on `x`, not on the noise, the outcome or the
competitor. The same displacement works for all of them. -/
theorem robust (ha : 0 < α) (hb : α < 1) (hp : 0 < B) (hB : BoundedSlopes D B) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x, ∃ r, ∀ v y h, ‖h‖ ≤ ρ →
    Panel.roof D y (x + α • (v-r) + h) ≤ Panel.roof D y (x+h) +
      α * (Panel.roof D y v - Panel.roof D y r) := by
  obtain ⟨δ,hδ,hs⟩ := shrink D ha hb
  refine ⟨δ / (2*B),by positivity,fun x => ?_⟩
  obtain ⟨r,hr⟩ := hs x
  refine ⟨r,fun v y h hh => Panel.roof_le fun j => ?_⟩
  have hx : α * slack D y j r ≤ slack D y j (x+h) := by
    apply (hr y j).trans
    apply max_le (sub_nonneg.mpr (under D j y (x+h)))
    have he := (le_div_iff₀ (by positivity : 0 < 2*B)).mp hh
    unfold slack Panel.eval
    rw [map_add]
    linarith [(abs_le.mp (hB j y h)).2,movement D hB y x h]
  have hv := mul_le_mul_of_nonneg_left (under D j y v) ha.le
  simp only [slack,Panel.eval,map_add,map_smul,map_sub,smul_eq_mul] at hx hv ⊢
  linarith

end SmoothRates.Polyhedral
