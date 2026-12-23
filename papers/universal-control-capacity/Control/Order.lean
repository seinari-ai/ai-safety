import Control.Resample
import Mathlib.Data.List.Sort

/-! With unit debits and a single replacement, the optimum order of independent
jobs is the classical maximum-lateness schedule for derived processing times
and delivery tails. It works for every honest-loss allowance at once. -/
noncomputable section
namespace Control.Resample

variable {s v : List Stage}

def load (i : Stage) := i.f.val / i.d.val

def priority (i : Stage) := 1 / i.d.val - load i

def pressure : List Stage → ℝ
  | [] => 0
  | i :: s => max (1 / i.d.val) (load i + pressure s)

lemma positive (h : s ≠ []) : 0 < pressure s := by
  cases s with
  | nil => contradiction
  | cons i s => exact lt_of_lt_of_le (one_div_pos.mpr i.pos) (le_max_left ..)

theorem single (h : s ≠ []) (unit : ∀ i ∈ s, i.debit = 1) : cap s 1 = 1 / pressure s := by
  induction s with
  | nil => contradiction
  | cons i s ih =>
    have hi := unit i (by simp)
    have hd := i.pos
    have hf := i.f.property.1
    rw [pressure, show cap (i::s) 1 = push i (cap s) 1 from rfl, push, hi, if_pos le_rfl]
    cases s with
    | nil =>
      simp only [show cap [] = fun _ => 1 from rfl, pressure, add_zero, sub_self, mul_zero,
        mul_one, div_self hd.ne', min_eq_left i.d.property.2, load,
        max_eq_left (div_le_div_of_nonneg_right i.f.property.2 hd.le), one_div_one_div]
    | cons j s =>
      have hj := unit j (by simp)
      have hz : cap (j::s) (1-1) = 0 := by
        change push j (cap s) 0 = 0; simp [push, hj]
      have hp := positive (s := j::s) (by simp)
      rw [hz, ih (by simp) (fun a ha => unit a (by simp [ha])), sub_zero]
      have hv : 0 < load i + pressure (j::s) := add_pos_of_nonneg_of_pos (div_nonneg hf hd.le) hp
      have he : i.d.val * (1 / pressure (j::s)) / (i.d.val + i.f.val * (1 / pressure (j::s))) =
          1 / (load i + pressure (j::s)) := by
        unfold load; field_simp; ring
      rw [he]
      rcases le_total (1/i.d.val) (load i + pressure (j::s)) with e | e
      · rw [max_eq_right e, min_eq_right]
        simpa using one_div_le_one_div_of_le (one_div_pos.mpr hd) e
      · rw [max_eq_left e, one_div_one_div, min_eq_left]
        simpa using one_div_le_one_div_of_le hv e

private lemma swap (i j : Stage) (h : priority j ≤ priority i) (u : List Stage) :
    pressure (i::j::u) ≤ pressure (j::i::u) := by
  have hi : 0 ≤ load i := div_nonneg i.f.property.1 i.pos.le
  have hj : 0 ≤ load j := div_nonneg j.f.property.1 j.pos.le
  unfold priority at h
  simp only [pressure, add_max, max_le_iff]
  refine ⟨le_max_of_le_right (le_max_of_le_left (by linarith)),
    le_max_of_le_right (le_max_of_le_left (by linarith)),
    le_max_of_le_right (le_max_of_le_right (by linarith))⟩

private lemma bubble (i : Stage) (u : List Stage) (h : ∀ j ∈ u, priority j ≤ priority i) :
    pressure (i::(u++v)) ≤ pressure (u++i::v) := by
  induction u with
  | nil => exact le_rfl
  | cons j u ih =>
    apply (swap i j (h j (by simp)) (u++v)).trans
    exact max_le_max le_rfl (add_le_add le_rfl (ih (fun a ha => h a (by simp [ha]))))

private lemma optimalPressure (h : s.Pairwise (fun i j => priority j ≤ priority i)) (p : s.Perm v) :
    pressure s ≤ pressure v := by
  induction s generalizing v with
  | nil => rw [p.symm.eq_nil]
  | cons i s ih =>
    obtain ⟨u, t, rfl⟩ := List.append_of_mem (p.mem_iff.mp (List.mem_cons_self ..))
    have q := (p.trans List.perm_middle).cons_inv
    obtain ⟨ha, hb⟩ := List.pairwise_cons.mp h
    exact (max_le_max le_rfl (add_le_add le_rfl (ih hb q))).trans
      (bubble i u (fun j hj => ha j (q.mem_iff.mpr (List.mem_append_left _ hj))))

lemma slope_perm (p : s.Perm v) : slope s = slope v := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [slope, slope, ih]
  | swap => simp only [slope]; ring
  | trans _ _ ih jh => exact ih.trans jh

/-- Sorting by descending `(1−f)/d` dominates every permutation at once. -/
theorem order (p : s.Perm v) (h : s.Pairwise (fun i j => priority j ≤ priority i))
    (unit : ∀ i ∈ s, i.debit = 1) {t B : ℝ} (ht : 0 ≤ t) :
    Meets v 1 t B → Meets s 1 t B := by
  by_cases he : s = []
  · subst s; rw [p.symm.eq_nil]; exact id
  have hv : v ≠ [] := fun e => he (e ▸ p : s.Perm []).eq_nil
  rw [frontier v 1 ht, frontier s 1 ht, single he unit,
    single hv (fun i hi => unit i (p.mem_iff.mpr hi)), slope_perm p]
  exact fun z => ⟨z.1.trans (one_div_le_one_div_of_le (positive he) (optimalPressure h p)), z.2⟩

end Control.Resample
