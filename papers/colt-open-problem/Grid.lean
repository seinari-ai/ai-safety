import Countable
import Simplex

/-!
# A specified reversible transfer on a countable grid of interior laws

Take all rational `a,z,y ∈ [−1,1]` and use the law with coordinates `(a − zy,y,z)`.
The negative of the move from `(1,0)` to `(0,0)` at coordinates `(1,0,0)` belongs
to the weakly closed cone, even on this grid. Exact finite cancellation fails on
the entire simplex. The weak closure here tests *all* real loss arrays.
-/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace Elicitation.Twist

def mesh := range (fun q : ℚ => (q : ℝ)) ∩ band

private theorem mesh_lo : -1 ∈ mesh := ⟨⟨-1, by simp⟩, by norm_num [band]⟩
private theorem mesh_mid : 0 ∈ mesh := ⟨⟨0, by simp⟩, by norm_num [band]⟩
private theorem mesh_hi : 1 ∈ mesh := ⟨⟨1, by simp⟩, by norm_num [band]⟩

private theorem mesh_half (x : ℝ) (hx : x ∈ mesh) (y : ℝ) (hy : y ∈ mesh) : (x+y)/2 ∈ mesh := by
  obtain ⟨⟨u, rfl⟩, h₁, h₂⟩ := hx
  obtain ⟨⟨v, rfl⟩, h₃, h₄⟩ := hy
  refine ⟨⟨(u+v)/2, by push_cast; rfl⟩, ?_, ?_⟩ <;> linarith

private theorem on_fiber (a z y : mesh) :
    ∃ p : Law, coord p 0 = a.val - z.val * y.val ∧ coord p 1 = y.val ∧ coord p 2 = z.val := by
  have ha := abs_le.mpr a.property.2
  have hy := abs_le.mpr y.property.2
  have hz := abs_le.mpr z.property.2
  apply in_simplex _ hy hz
  have h := abs_sub_le a.val 0 (z.val * y.val)
  rw [sub_zero, zero_sub, abs_neg, abs_mul] at h
  linarith only [h, ha, mul_le_one₀ hz (abs_nonneg _) hy]

private def point (t : mesh × mesh × mesh) : Law := (on_fiber t.1 t.2.1 t.2.2).choose

def grid : Set Law := range point

theorem grid_countable : grid.Countable := by
  have hm : mesh.Countable := (countable_range (fun q : ℚ => (q : ℝ))).mono inter_subset_left
  have : Countable mesh := hm.to_subtype
  exact countable_range _

/-- All four singleton probabilities have the same positive lower bound. -/
theorem grid_interior (p : Law) (hp : p ∈ grid) (i : Fin 4) :
    1/20 ≤ p.toMeasure.real {i} := by
  obtain ⟨⟨a,z,y⟩, rfl⟩ := hp
  let p := point (a,z,y)
  obtain ⟨ex,ey,ez⟩ : coord p 0 = a.val - z.val*y.val ∧ coord p 1 = y.val ∧
      coord p 2 = z.val := (on_fiber a z y).choose_spec
  have ha := a.property.2
  have hy := y.property.2
  have hz := z.property.2
  have hzy := abs_le.mp (show |z.val*y.val| ≤ 1 by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.mpr hz) (abs_nonneg _) (abs_le.mpr hy))
  change 1/20 ≤ p.toMeasure.real {i}
  unfold coord at ex ey ez
  fin_cases i
  · change 1/20 ≤ p.toMeasure.real {0}
    linarith only [ex, ha.1, hzy.2]
  · change 1/20 ≤ p.toMeasure.real {1}
    linarith only [ey, hy.1]
  · change 1/20 ≤ p.toMeasure.real {2}
    linarith only [ez, hz.1]
  · change 1/20 ≤ p.toMeasure.real {3}
    linarith only [ha.2, hy.2, hz.2, ex, ey, ez, hzy.1, mass p]

variable {P : Set Law}

private theorem fiber (hP : grid ⊆ P) {a z y : ℝ} (ha : a ∈ mesh) (hz : z ∈ mesh)
    (hy : y ∈ mesh) : ∃ p : P, coord p.val 0 = a - z * y ∧ coord p.val 1 = y ∧
    coord p.val 2 = z ∧ twisted id P p = (a,z) := by
  let t : mesh × mesh × mesh := (⟨a,ha⟩,⟨z,hz⟩,⟨y,hy⟩)
  let p : P := ⟨point t, hP (mem_range_self t)⟩
  obtain ⟨h₁, h₂, h₃⟩ : coord p.val 0 = a - z*y ∧ coord p.val 1 = y ∧ coord p.val 2 = z :=
    (on_fiber t.1 t.2.1 t.2.2).choose_spec
  exact ⟨p, h₁, h₂, h₃, by simp only [twisted, h₁, h₂, h₃, id_eq, sub_add_cancel]⟩

/-- A fixed law is forced to tie the same two reports for **every** weak loss.
Comparisons between occupied reports suffice. -/
theorem expected_loss_tie (hP : grid ⊆ P) :
    ∃ p : P, coord p.val 0 = 1 ∧ coord p.val 1 = 0 ∧ coord p.val 2 = 0 ∧
      twisted id P p = (1,0) ∧ ∀ L : ℝ × ℝ → Fin 4 → ℝ,
      (∀ u v : P, (∫ i, L (twisted id P u) i ∂u.val.toMeasure) ≤
        ∫ i, L (twisted id P v) i ∂u.val.toMeasure) →
      (∫ i, L (1,0) i ∂p.val.toMeasure) = ∫ i, L (0,0) i ∂p.val.toMeasure := by
  obtain ⟨p, hx, hy, hz, hp⟩ := fiber hP mesh_hi mesh_mid mesh_mid
  obtain ⟨q, _, _, _, hq⟩ := fiber hP mesh_mid mesh_mid mesh_mid
  simp only [mul_zero, sub_zero] at hx
  refine ⟨p, hx, hy, hz, hp, fun L weak => ?_⟩
  have hs : (fromLoss L).SupportsOn id mesh mesh := by
    intro a ha z h₁ b hb w h₂ y h₃
    obtain ⟨u, h₄, h₅, h₆, hu⟩ := fiber hP ha h₁ h₃
    obtain ⟨v, _, _, _, hv⟩ := fiber hP hb h₂ mesh_mid
    have h := weak u v
    rw [hu, hv] at h
    simpa only [id_eq, h₄, h₅, h₆] using
      (show (fromLoss L).eval b w (coord u.val 0) (coord u.val 1) (coord u.val 2) ≤
        (fromLoss L).eval a z (coord u.val 0) (coord u.val 1) (coord u.val 2) by
          rw [fromLoss_eval, fromLoss_eval, neg_le_neg_iff]; exact h)
  have ht := Scores.forced_tie hs mesh_lo mesh_mid mesh_hi mesh_half
  have h := fromLoss_eval L p.val 1 0
  have h' := fromLoss_eval L p.val 0 0
  rw [hx, hy, hz] at h h'
  rw [h, h', neg_le_neg_iff] at ht
  exact le_antisymm (by simpa only [hp, hq] using weak p q) ht

/-- A concrete geometric obstruction for the full simplex and every intermediate family.
The first three coordinates determine the source law, and the destination is `(0,0)`. -/
theorem reverse_move (hP : grid ⊆ P) :
    ∃ e : Pair (twisted id P), coord e.val.1.val 0 = 1 ∧ coord e.val.1.val 1 = 0 ∧
      coord e.val.1.val 2 = 0 ∧ twisted id P e.val.1 = (1,0) ∧ twisted id P e.val.2 = (0,0) ∧
      -weakDrift (twisted id P) e ∈ closure (PointedCone.hull ℝ (range (weakDrift (twisted id P))) :
        Set (((ℝ × ℝ) → Tests P) → ℝ)) := by
  obtain ⟨p, hx, hy, hz, hp, tie⟩ := expected_loss_tie hP
  obtain ⟨q, _, _, _, hq⟩ := fiber hP mesh_mid mesh_mid mesh_mid
  let e : Pair (twisted id P) := ⟨(p,q), by simp [hp, hq]⟩
  refine ⟨e, hx, hy, hz, hp, hq, ?_⟩
  by_contra rev
  obtain ⟨g, weak, strict⟩ := expose e rev
  change 0 < expect p (g (twisted id P q)) - expect p (g (twisted id P p)) at strict
  rw [hp, hq, sub_pos] at strict
  exact strict.ne (tie (fun r => (g r).val) (weak_expect weak))

/-- The criterion distinguishes this explicit countable family from all its finite
restrictions. Its cells are the same affine sections as in the ambient simplex. -/
theorem grid_dichotomy : grid.Countable ∧
    (∀ P ⊆ grid, P.Finite → Elicitable (twisted id P)) ∧
    NoExactBalance (twisted id grid) ∧ ¬ Elicitable (twisted id grid) := by
  refine ⟨grid_countable, fun P _ => finite_vs_all.1 P, no_finite_trade _ _, ?_⟩
  obtain ⟨e, _, _, _, _, _, h⟩ := reverse_move (P := grid) Subset.rfl
  exact fun he => he.irreversible e h

theorem grid_infinite : grid.Infinite :=
  fun hf => grid_dichotomy.2.2.2 (grid_dichotomy.2.1 grid Subset.rfl hf)

end Elicitation.Twist
