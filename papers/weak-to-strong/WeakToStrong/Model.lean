import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Work in coordinates relative to the observed binary teacher. A hard rule is the
set on which it reverses the weak label. The hidden variable `z i` is joint
mass at atom `i` on which that label is wrong. It need not be 0 or `w i`.
-/

noncomputable section
open Finset
namespace WeakToStrong

variable {X : Type}

def mass (w : X → ℝ) (s : Finset X) : ℝ := ∑ i ∈ s, w i

theorem partition [Fintype X] [DecidableEq X] (w : X → ℝ) (s : Finset X) :
    mass w s + mass w sᶜ = mass w univ := sum_add_sum_compl s w

theorem split_mass [DecidableEq X] (w : X → ℝ) (s t : Finset X) :
    mass w (s ∩ t) + mass w (s \ t) = mass w s := sum_inter_add_sum_sdiff s t w

theorem mass_nonneg {w : X → ℝ} (hw : ∀ i, 0 ≤ w i) (s : Finset X) :
    0 ≤ mass w s := sum_nonneg fun i _ => hw i

theorem mass_le {v w : X → ℝ} (h : ∀ i, v i ≤ w i) (s : Finset X) :
    mass v s ≤ mass w s := sum_le_sum fun i _ => h i

theorem mass_subset {w : X → ℝ} (hw : ∀ i, 0 ≤ w i) {s t : Finset X} (h : s ⊆ t) :
    mass w s ≤ mass w t := sum_le_sum_of_subset_of_nonneg h fun i _ _ => hw i

/-- Randomization is independent of the hidden label, conditional on the atom. -/
def Policy (p : X → ℝ) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ 1

variable [DecidableEq X]

def hard (s : Finset X) (i : X) : ℝ := if i ∈ s then 1 else 0

theorem policy_hard (s : Finset X) : Policy (hard s) := by
  intro i
  simp only [hard]
  split <;> norm_num

/-- A level cut, including both constant decisions. -/
def Upper (p : X → ℝ) (s : Finset X) : Prop := ∀ i ∈ s, ∀ j ∉ s, p j < p i

theorem upper_hard (s : Finset X) : Upper (hard s) s := by
  intro i hi j hj
  simp [hard, hi, hj]

variable [Fintype X]

theorem hard_dot (s : Finset X) (a : X → ℝ) :
    ∑ i, hard s i * a i = mass a s := by
  simp [hard, ite_mul, sum_ite_mem, mass]

structure Design (X : Type) [Fintype X] where
  w : X → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : mass w univ = 1
  lo : ℝ
  hi : ℝ
  δ : ℝ
  lo_nonneg : 0 ≤ lo
  ordered : lo ≤ hi
  hi_le : hi ≤ 1
  δ_nonneg : 0 ≤ δ

namespace Design
variable (D : Design X)

/-- Population 0–1 risk, integrating the learner's private coins. -/
def risk (p z : X → ℝ) : ℝ := ∑ i, ((1 - p i) * z i + p i * (D.w i - z i))

/-- Gain compares both risks in the same world. -/
def gain (p z : X → ℝ) : ℝ := mass z univ - D.risk p z

theorem teacher_risk (z : X → ℝ) : D.risk (hard ∅) z = mass z univ := by
  simp [risk, hard, mass]

omit [DecidableEq X] in
theorem gain_dot (p z : X → ℝ) : D.gain p z = ∑ i, p i * (2 * z i - D.w i) := by
  unfold gain risk mass
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem gain_hard (s : Finset X) (z : X → ℝ) :
    D.gain (hard s) z = 2 * mass z s - mass D.w s := by
  rw [gain_dot, hard_dot]
  simp only [mass, sum_sub_distrib, mul_sum]

theorem risk_hard (s : Finset X) (z : X → ℝ) :
    D.risk (hard s) z = mass z univ + mass D.w s - 2 * mass z s := by
  have h := D.gain_hard s z
  unfold gain at h
  linarith

/-- Weighted Hamming distance between the two observed prediction vectors. -/
def dist (s h : Finset X) : ℝ := mass D.w (s \ h) + mass D.w (h \ s)

theorem dist_eq (s h : Finset X) :
    D.dist s h = mass D.w s - mass D.w h + 2 * mass D.w (h \ s) := by
  have a := split_mass D.w s h
  rw [inter_comm] at a
  unfold dist
  linarith [split_mass D.w h s]

theorem dist_nonneg (s h : Finset X) : 0 ≤ D.dist s h :=
  add_nonneg (mass_nonneg D.nonneg _) (mass_nonneg D.nonneg _)

omit [DecidableEq X] in
theorem mass_le_one (s : Finset X) : mass D.w s ≤ 1 :=
  (mass_subset D.nonneg (subset_univ s)).trans_eq D.total

/-- The clean anchor h can be different in different worlds. -/
structure World (h : Finset X) (z : X → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ z i
  cap : ∀ i, z i ≤ D.w i
  lower : D.lo ≤ mass z univ
  upper : mass z univ ≤ D.hi
  near : D.risk (hard h) z ≤ D.δ

def Compatible (H : Finset (Finset X)) (z : X → ℝ) : Prop := ∃ h ∈ H, D.World h z

/-- Observable filter on the strong class. -/
def feasible (h : Finset X) : Prop :=
  D.lo ≤ mass D.w h + D.δ ∧ mass D.w h ≤ D.hi + D.δ

def centers (H : Finset (Finset X)) : Finset (Finset X) := by
  classical exact H.filter D.feasible

omit [DecidableEq X] in
@[simp] theorem mem_centers {H : Finset (Finset X)} {h : Finset X} :
    h ∈ D.centers H ↔ h ∈ H ∧ D.feasible h := by classical simp [centers]

/-- Least compatible weak error at this anchor. -/
def base (h : Finset X) : ℝ := max D.lo (mass D.w h - D.δ)

/-- A finite, weak-data-only matrix. Rows are decisions, columns are anchors. -/
def score (s h : Finset X) : ℝ :=
  max (-mass D.w s) (max (2 * D.base h + mass D.w s - 2) (D.base h - D.δ - D.dist s h))

variable {D} {z : X → ℝ} {h : Finset X}

theorem World.bounds (hz : D.World h z) :
    D.feasible h ∧ D.base h ≤ mass z univ := by
  have hn := hz.near
  rw [risk_hard] at hn
  have hs := mass_subset hz.nonneg (subset_univ h)
  have hc := mass_le hz.cap h
  unfold feasible base
  exact ⟨⟨by linarith [hz.lower], by linarith [hz.upper]⟩,
    max_le hz.lower (by linarith)⟩

/-- All three bounds can matter. The last one is the Hamming triangle bound. -/
theorem World.score_le (hz : D.World h z) (s : Finset X) :
    D.score s h ≤ D.gain (hard s) z := by
  have he := hz.bounds.2
  have hn := hz.near
  rw [risk_hard] at hn
  rw [gain_hard, score, dist_eq]
  refine max_le (by linarith [mass_nonneg hz.nonneg s]) (max_le ?_ ?_)
  · linarith [partition z s, partition D.w s, D.total, mass_le hz.cap sᶜ]
  · have hs := mass_subset hz.nonneg (inter_subset_right (s₁ := h) (s₂ := s))
    linarith [split_mass z h s, mass_le hz.cap (h \ s)]

/-- The clean-supervised reference can be any rule beating the teacher. -/
def pgr (D : Design X) (p z : X → ℝ) (cleanRisk : ℝ) : ℝ :=
  D.gain p z / (mass z univ - cleanRisk)

omit [DecidableEq X] in
theorem pgr_positive_iff (D : Design X) (p z : X → ℝ) {r : ℝ} (hr : r < mass z univ) :
    0 < D.pgr p z r ↔ 0 < D.gain p z := by
  rw [pgr, lt_div_iff₀ (sub_pos.mpr hr), zero_mul]

theorem World.positive_gap (hz : D.World h z) (hg : D.δ < D.lo) :
    D.risk (hard h) z < mass z univ := hz.near.trans_lt (hg.trans_le hz.lower)

end Design
end WeakToStrong
