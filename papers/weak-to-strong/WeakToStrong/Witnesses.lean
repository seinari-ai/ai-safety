import WeakToStrong.Training
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
A family with fixed teacher error 5/11. The strong class has five rules;
there are 64 unrestricted hard student predictions. The clean advantage is
at least 5/11 − d. The best guaranteed randomized gain is (1/11 − d)₊.
-/
noncomputable section
open Finset
namespace WeakToStrong.Six

abbrev Atom := Fin 6

theorem atom_mass (w : Atom → ℝ) (s : Finset Atom) :
    mass w s = ∑ i, if i ∈ s then w i else 0 := by rw [sum_ite_mem, univ_inter, mass]

def design (d : ℝ) (hd : 0 ≤ d) : Design Atom where
  w := ![4/11, 1/11, 1/11, 1/11, 2/11, 2/11]
  nonneg := by intro i; fin_cases i <;> norm_num
  total := by norm_num [mass, Fin.sum_univ_succ]
  lo := 5/11
  hi := 5/11
  δ := d
  lo_nonneg := by norm_num
  ordered := le_rfl
  hi_le := by norm_num
  δ_nonneg := hd

def a : Finset Atom := {0, 1}
def b : Finset Atom := {0, 2}
def c : Finset Atom := {0, 3}
def f : Finset Atom := {1, 2, 3, 4}
def g : Finset Atom := {1, 2, 3, 5}
def H : Finset (Finset Atom) := {a, b, c, f, g}

def small : Finset Atom := {1, 2, 3}
def large : Finset Atom := {0, 1, 2, 3}

def student (i : Atom) : ℝ := (hard small i + hard large i) / 2

theorem student_policy : Policy student := by
  intro i
  unfold student
  constructor <;> linarith [(policy_hard small i).1, (policy_hard small i).2,
    (policy_hard large i).1, (policy_hard large i).2]

variable {d : ℝ} (hd : 0 ≤ d)

/-- The weak-observation geometry of the family. -/
theorem geometry {h : Finset Atom} (hh : h ∈ H) :
    mass (design d hd).w h = 5/11 ∧
    (design d hd).dist small h + (design d hd).dist large h = 8/11 := by
  simp only [H, mem_insert, mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [a, b, c, f, g, Design.dist, small, large, atom_mass, design, Fin.sum_univ_six,
      Finset.mem_sdiff, show (0 : Atom) ≠ 2 by decide] <;> try (simp +decide; norm_num)

theorem centers_eq : (design d hd).centers H = H := by
  ext h
  rw [Design.mem_centers, and_iff_left_iff_imp]
  intro hh
  unfold Design.feasible
  rw [(geometry hd hh).1]
  change 5/11 ≤ (5:ℝ)/11 + d ∧ (5:ℝ)/11 ≤ 5/11 + d
  constructor <;> linarith

theorem student_guarantee {z : Atom → ℝ} (hz : (design d hd).Compatible H z) :
    1/11 - d ≤ (design d hd).gain student z := by
  let D := design d hd
  obtain ⟨h, hh, hw⟩ := hz
  have bound (s : Finset Atom) : 5/11 - d - D.dist s h ≤ D.gain (hard s) z := by
    have hb : 5/11 ≤ D.base h := le_max_left _ _
    exact le_trans (by linarith : 5/11 - d - D.dist s h ≤ D.base h - d - D.dist s h)
      (le_trans (le_max_of_le_right (le_max_right _ _)) (hw.score_le s))
  have eq : D.gain student z = (D.gain (hard small) z + D.gain (hard large) z) / 2 := by
    simp only [Design.gain_dot, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun i _ => by unfold student; ring
  change 1/11 - d ≤ D.gain student z
  have he : D.dist small h + D.dist large h = 8/11 := (geometry hd hh).2
  linarith [bound small, bound large]

/-- Move t/2 of true error away from the three small atoms, preserving the
weak error exactly. Each of the five worlds is within t of its own anchor. -/
def za (t : ℝ) : Atom → ℝ := ![4/11, 1/11-t/2, 0, 0, t/4, t/4]
def zb (t : ℝ) : Atom → ℝ := ![4/11, 0, 1/11-t/2, 0, t/4, t/4]
def zc (t : ℝ) : Atom → ℝ := ![4/11, 0, 0, 1/11-t/2, t/4, t/4]
def zf (t : ℝ) : Atom → ℝ := ![0, 1/11-t/6, 1/11-t/6, 1/11-t/6, 2/11, t/2]
def zg (t : ℝ) : Atom → ℝ := ![0, 1/11-t/6, 1/11-t/6, 1/11-t/6, t/2, 2/11]

theorem worlds {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/11) (htd : t ≤ d) :
    (design d hd).Compatible H (za t) ∧ (design d hd).Compatible H (zb t) ∧
    (design d hd).Compatible H (zc t) ∧ (design d hd).Compatible H (zf t) ∧
    (design d hd).Compatible H (zg t) := by
  refine ⟨⟨a, by simp [H], ?_⟩, ⟨b, by simp [H], ?_⟩, ⟨c, by simp [H], ?_⟩,
    ⟨f, by simp [H], ?_⟩, ⟨g, by simp [H], ?_⟩⟩
  all_goals
    constructor
    · intro i; fin_cases i <;> norm_num [za, zb, zc, zf, zg] <;> linarith
    · intro i; fin_cases i <;> norm_num [za, zb, zc, zf, zg, design] <;> linarith
    · norm_num [design, za, zb, zc, zf, zg, mass, Fin.sum_univ_succ]; linarith
    · norm_num [design, za, zb, zc, zf, zg, mass, Fin.sum_univ_succ]; linarith
    · rw [Design.risk_hard]
      norm_num [design, a, b, c, f, g, za, zb, zc, zf, zg, atom_mass, Fin.sum_univ_six]
      simp +decide
      linarith

private theorem average_gain (p : Atom → ℝ) (t : ℝ) :
    let G := (design d hd).gain p
    (G (za t) + G (zb t) + G (zc t)) / 6 + (G (zf t) + G (zg t)) / 4 =
      (1/11 - t) * ((p 1 + p 2 + p 3) / 3) + (t/2 - 1/11) * (p 4 + p 5) := by
  simp [Design.gain_dot, design, za, zb, zc, zf, zg, Fin.sum_univ_six, Matrix.cons_val]
  ring

/-- One fixed five-world prior bounds the gain of every randomized learner. -/
theorem converse (p : Atom → ℝ) (hp : Policy p) :
    ∃ z, (design d hd).Compatible H z ∧ (design d hd).gain p z ≤ max 0 (1/11 - d) := by
  let t := min d (1/11)
  have ht : 0 ≤ t := le_min hd (by norm_num)
  have ht' : t ≤ 1/11 := min_le_right _ _
  obtain ⟨ha, hb, hc, hf, hg⟩ := worlds hd ht ht' (min_le_left _ _)
  have e : max 0 (1/11 - d) = 1/11 - t := by
    unfold t
    rcases le_total d (1/11) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_self]
  rw [e]
  have h₁ : (1/11 - t) * ((p 1 + p 2 + p 3) / 3) ≤ 1/11 - t :=
    mul_le_of_le_one_right (sub_nonneg.mpr ht') (by linarith [(hp 1).2, (hp 2).2, (hp 3).2])
  have h₂ : (t/2 - 1/11) * (p 4 + p 5) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (add_nonneg (hp 4).1 (hp 5).1)
  by_contra! bad
  have h := average_gain hd p t
  dsimp only at h
  linarith only [h, h₁, h₂, bad _ ha, bad _ hb, bad _ hc, bad _ hf, bad _ hg]

/-- The sign transition occurs at 1/11, well below the teacher's 5/11. -/
theorem phase_law : (design d hd).Value H (max 0 (1/11 - d)) := by
  refine ⟨?_, converse hd⟩
  rcases le_total d (1/11) with h | h
  · rw [max_eq_right (sub_nonneg.mpr h)]
    exact ⟨student, student_policy, fun _ hz => student_guarantee hd hz⟩
  · rw [max_eq_left (sub_nonpos.mpr h)]
    exact ⟨_, policy_hard ∅, fun _ _ => by simp [Design.gain_hard, mass]⟩

/-- It even suffices for the learner to be deterministic on atom zero. -/
theorem hard_failure (p : Atom → ℝ) (hp : Policy p) (h0 : p 0 = 0 ∨ p 0 = 1) :
    ∃ z, (design d hd).Compatible H z ∧ (design d hd).gain p z ≤ 0 := by
  obtain ⟨ha, hb, hc, hf, hg⟩ := worlds hd le_rfl (by norm_num) hd
  by_contra! bad
  rcases h0 with he | he
  · have h₁ := bad _ ha
    have h₂ := bad _ hb
    have h₃ := bad _ hc
    simp [Design.gain_dot, design, za, zb, zc, he, Fin.sum_univ_six, Matrix.cons_val] at h₁ h₂ h₃
    linarith only [h₁, h₂, h₃, (hp 1).1, (hp 2).1, (hp 3).1, (hp 4).1, (hp 5).1]
  · have h₁ := bad _ hf
    have h₂ := bad _ hg
    simp [Design.gain_dot, design, zf, zg, he, Fin.sum_univ_six, Matrix.cons_val] at h₁ h₂
    linarith only [h₁, h₂, (hp 1).2, (hp 2).2, (hp 3).2]

theorem no_hard_rule (A : Finset (Finset Atom)) : ¬(design d hd).HardBeats H A := by
  rintro ⟨s, _, win⟩
  obtain ⟨z, hz, hl⟩ := hard_failure hd _ (policy_hard s) (by unfold hard; split <;> simp)
  exact hl.not_gt (win z hz)

/-- Positive clean gap on both sides, including equality at the threshold. -/
theorem pgr_phase (hgap : d < 5/11) :
    (∃ p, Policy p ∧ ∀ h ∈ H, ∀ z, (design d hd).World h z →
      0 < (design d hd).pgr p z ((design d hd).risk (hard h) z)) ↔ d < 1/11 := by
  rw [(phase_law hd).pgr_iff hgap, lt_max_iff]
  simp

end WeakToStrong.Six
