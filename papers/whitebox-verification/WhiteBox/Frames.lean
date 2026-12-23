import WhiteBox.Blocks
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Superposed features and continuous neighborhoods of sparse codewords. -/

namespace WhiteBox
noncomputable section

abbrev Vec (D : Type) := D → ℝ
abbrev Pattern (F : Type) (k : ℕ) := {t : Finset F // t.card = k}

variable {F D : Type} {k : ℕ} {μ ν : ℝ}

theorem pattern_count [Fintype F] : Fintype.card (Pattern F k) =
    (Fintype.card F).choose k := Fintype.card_finset_len _

def encode (A : F → Vec D) (t : Finset F) : Vec D := ∑ i ∈ t, A i

variable [Fintype D] {A : F → Vec D}

def dot (x y : Vec D) : ℝ := ∑ j, x j * y j

structure Coherent (A : F → Vec D) (μ : ℝ) : Prop where
  nonneg : 0 ≤ μ
  unit : ∀ i, dot (A i) (A i) = 1
  cross : ∀ i j, i ≠ j → |dot (A i) (A j)| ≤ μ

/-- Intersection of closed slabs in physical activation space. -/
def Cell (A : F → Vec D) (ν : ℝ) (t : Finset F) (z : Vec D) : Prop :=
  ∀ i, |dot (A i) z - dot (A i) (encode A t)| ≤ ν

theorem center_mem (hν : 0 ≤ ν) (t : Finset F) : Cell A ν t (encode A t) := by
  intro i
  simpa using hν

/-- The tied probe uses a strict threshold; the upper negative-class endpoint
is allowed, the lower positive-class endpoint is not. -/
def detect (A : F → Vec D) (cut : ℝ) (z : Vec D) (i : F) : ℝ :=
  if cut < dot (A i) z then 1 else 0

theorem dot_encode (t : Finset F) (i : F) :
    dot (A i) (encode A t) = ∑ j ∈ t, dot (A i) (A j) := by
  simp only [dot, encode, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem interference (h : Coherent A μ) {t : Finset F} {i : F} (hi : i ∉ t) :
    |dot (A i) (encode A t)| ≤ (t.card : ℝ) * μ := by
  rw [dot_encode]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hx (j) (hj : j ∈ t) := h.cross i j (by rintro rfl; contradiction)
  simpa using Finset.sum_le_card_nsmul t (fun j => |dot (A i) (A j)|) μ hx

/-- For the entire cell, recover every active bit exactly. -/
theorem recover [DecidableEq F] (h : Coherent A μ) (gap : (2*(k:ℝ)-1)*μ + 2*ν < 1)
    {t : Finset F} (ht : t.card ≤ k) {z : Vec D} (hz : Cell A ν t z) (i : F) :
    detect A (k*μ+ν) z i = if i ∈ t then 1 else 0 := by
  have hb := abs_le.mp (hz i)
  have hcard : (t.card : ℝ) ≤ k := by exact_mod_cast ht
  have hμ := h.nonneg
  unfold detect
  by_cases hi : i ∈ t
  · have h1 := (abs_le.mp (interference h (Finset.notMem_erase i t))).1
    have hct : ((t.erase i).card : ℝ) + 1 ≤ k := by
      exact_mod_cast (show (t.erase i).card + 1 ≤ k by
        rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.mpr ⟨i,hi⟩; omega)
    have hsum : dot (A i) (encode A t) = 1 + dot (A i) (encode A (t.erase i)) := by
      rw [dot_encode, dot_encode, ← Finset.add_sum_erase t _ hi, h.unit]
    rw [if_pos hi, if_pos]
    nlinarith [mul_le_mul_of_nonneg_right hct hμ]
  · rw [if_neg hi, if_neg]
    linarith [(abs_le.mp (interference h hi)).2, mul_le_mul_of_nonneg_right hcard hμ]

/-- An explicit second threshold layer, one conjunction per k-set. -/
def conjunction (k : ℕ) (bits : Vec F) (u : Pattern F k) : ℝ :=
  if (k:ℝ) ≤ ∑ i ∈ u.val, bits i then 1 else 0

def route (A : F → Vec D) (k : ℕ) (cut : ℝ) (z : Vec D) : Vec (Pattern F k) :=
  conjunction k (detect A cut z)

theorem route_cell [DecidableEq F] (h : Coherent A μ) (gap : (2*(k:ℝ)-1)*μ + 2*ν < 1)
    {t : Finset F} (ht : t.card ≤ k) {z : Vec D} (hz : Cell A ν t z) (u : Pattern F k) :
    route A k (k*μ+ν) z u = if u.val = t then 1 else 0 := by
  simp only [route, conjunction, recover h gap ht hz, Finset.sum_boole, Finset.filter_mem_eq_inter]
  have hc : k ≤ (u.val ∩ t).card ↔ u.val = t := by
    constructor
    · intro hsize
      have h1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := u.val) (s₂ := t))
        (u.property.trans_le hsize)
      have h2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := u.val) (s₂ := t))
        (ht.trans hsize)
      exact h1.symm.trans h2
    · rintro rfl
      simp [u.property]
  simp only [Nat.cast_le, hc]

/-- All possible supports occur, and distinct supports have disjoint physical cells. -/
theorem disjoint_cells (h : Coherent A μ) (gap : (2*(k:ℝ)-1)*μ + 2*ν < 1)
    {t u : Finset F} (ht : t.card ≤ k) (hu : u.card ≤ k) {z : Vec D}
    (hz : Cell A ν t z) (hy : Cell A ν u z) : t = u := by
  classical
  ext i
  have he := (recover h gap ht hz i).symm.trans (recover h gap hu hy i)
  by_cases hi : i ∈ t <;> by_cases hj : i ∈ u <;> simp_all

end
end WhiteBox
