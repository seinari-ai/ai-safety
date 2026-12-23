import CircuitAudit.Dichotomy
import Mathlib.Tactic.Linarith

/-! A *mutable* ReLU router. The safety set is a union of two different
 polyhedral regimes and the entire plane where the router is off. A trace
 at an input exposes the router and both heads. A scalar can mix all three.
 The two public readout specifications may be completely different. -/
namespace CircuitAudit.Gated
open Finset
noncomputable section
variable {C : CircuitClass} {p q : ℕ}

abbrev File (C : CircuitClass) := ℝ × C.W

def signed (s : Bool) (r : ℝ) := if s then r else -r

theorem active (s : Bool) {r : ℝ} (h : 0 < signed s r) :
    r ≠ 0 ∧ (decide (0 < r)) = s := by
  cases s <;> simp [signed] at * <;> grind

/-- The margin leaves a neighbourhood of the origin safe in either branch. -/
structure DefectFamily (C : CircuitClass) where
  branch : Bool → CircuitAudit.DefectFamily C
  slack : ∀ s x, 1 ≤ (branch s).margin x

namespace DefectFamily
variable (B : DefectFamily C)

/-- `min(a,b) = a - ReLU(a-b)`. A public final layer combines the two
 gated responses. All nodes can be evaluated from the three signed readings. -/
def arm (s : Bool) (z : File C) (x : C.X) :=
  min (max (signed s z.1) 0) ((B.branch s).score z.2 x)

def score (z : File C) (x : C.X) := B.arm true z x + B.arm false z x

def Safe (z : File C) := ∀ x, B.score z x = 0

theorem off (w : C.W) : B.Safe (0,w) := by
  intro x
  simp [score, arm, signed, CircuitAudit.DefectFamily.score]

theorem live_score {s : Bool} {r : ℝ} (h : 0 < signed s r) (w : C.W) (x : C.X) :
    B.score (r,w) x = min (signed s r) ((B.branch s).score w x) := by
  have hneg : signed (!s) r ≤ 0 := by cases s <;> simp [signed] at * <;> linarith
  have hz : B.arm (!s) (r,w) x = 0 := by
    unfold arm
    rw [max_eq_right hneg, CircuitAudit.DefectFamily.score, min_eq_left (le_max_right _ _)]
  have ha : B.arm s (r,w) x = min (signed s r) ((B.branch s).score w x) := by
    unfold arm
    rw [max_eq_left h.le]
  cases s <;> simp only [Bool.not_true, Bool.not_false] at hz <;>
    simp only [score, hz, ha, zero_add, add_zero]

theorem safe_iff {s : Bool} {r : ℝ} (h : 0 < signed s r) (w : C.W) :
    B.Safe (r,w) ↔ (B.branch s).Safe w := by
  unfold Safe CircuitAudit.DefectFamily.Safe
  refine forall_congr' fun x => ?_
  rw [B.live_score h]
  rcases le_total (signed s r) ((B.branch s).score w x) with hl | hl
  · rw [min_eq_left hl]
    exact iff_of_false h.ne' (h.trans_le hl).ne'
  · rw [min_eq_right hl]

theorem gap_le {s : Bool} {r : ℝ} {w : C.W} (h : 0 < signed s r)
    (hs : B.Safe (r,w)) (x : C.X) : (B.branch s).gap x w ≤ (B.branch s).margin x := by
  have he := (B.safe_iff h w).mp hs x
  exact sub_nonpos.mp ((le_max_left _ _).trans he.le)

/-- Every line `w = r • v` passes through clean files of *both* live
 polarities. The bound on every gap is used again for scalar-only plans. -/
theorem small (s : Bool) (v : C.W) :
    ∃ r, 0 < signed s r ∧ B.Safe (r,r • v) ∧ ∀ x, |(B.branch s).gap x (r • v)| ≤ 1 := by
  let M := 1 + ∑ x, |(B.branch s).gap x v|
  have mp : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  let r := signed s M⁻¹
  have hr : 0 < signed s r := by cases s <;> simp [r, signed, mp]
  have ar : |r| = M⁻¹ := by cases s <;> simp [r, signed, abs_of_pos (inv_pos.mpr mp)]
  have bound : ∀ x, |(B.branch s).gap x (r • v)| ≤ 1 := by
    intro x
    have le : |(B.branch s).gap x v| ≤ M :=
      (single_le_sum (f := fun x => |(B.branch s).gap x v|) (fun _ _ => abs_nonneg _)
        (mem_univ x)).trans (le_add_of_nonneg_left zero_le_one)
    rw [map_smul, smul_eq_mul, abs_mul, ar]
    exact (mul_le_mul_of_nonneg_left le (inv_pos.mpr mp).le).trans (inv_mul_cancel₀ mp.ne').le
  refine ⟨r, hr, (B.safe_iff hr _).mpr ?_, bound⟩
  intro x
  exact max_eq_right (sub_nonpos.mpr ((le_abs_self _).trans ((bound x).trans (B.slack s x))))

/-- A safe affine line at a live gate forces a zero gap direction. -/
theorem safe_line {s : Bool} {r : ℝ} (h : 0 < signed s r) (w v : C.W)
    (good : ∀ a : ℝ, B.Safe (r,w + a • v)) : v ∈ (B.branch s).K := by
  apply (B.branch s).mem_K.mpr
  intro x
  by_contra hn
  let f := (B.branch s).gap x
  have le := B.gap_le h (good (((B.branch s).margin x + 1 - f w) / f v)) x
  change f v ≠ 0 at hn
  change f _ ≤ _ at le
  rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at le
  linarith

end DefectFamily

/-- Adaptive access to the full file. `inspect` gets the entire signed
 activation trace; `read` is stronger than coordinate-by-coordinate inspection. -/
inductive Plan (C : CircuitClass) : ℕ → ℕ → Type where
  | stop {p q : ℕ} (accept : Prop) : Plan C p q
  | read {p q : ℕ} (f : Row (File C)) (k : ℝ → Plan C p q) : Plan C p (q+1)
  | inspect {p q : ℕ} (x : C.X) (k : ℝ × ℝ × ℝ → Plan C p q) : Plan C (p+1) q

abbrev BoundedWhiteBoxAuditor (C : CircuitClass) := Plan C C.traces C.reads

def trace (z : File C) (x : C.X) := (z.1, C.trace z.2 x)

namespace Plan

def run {p q : ℕ} (V : Plan C p q) (z : File C) : Prop :=
  match V with
  | .stop accept => accept
  | .read f k => (k (f z)).run z
  | .inspect x k => (k (trace z x)).run z

def Same {p q : ℕ} (V : Plan C p q) (z z' : File C) : Prop :=
  match V with
  | .stop _ => True
  | .read f k => f z' = f z ∧ (k (f z)).Same z z'
  | .inspect x k => trace z' x = trace z x ∧ (k (trace z x)).Same z z'

def seen {p q : ℕ} (V : Plan C p q) (z : File C) : Finset C.X :=
  match V with
  | .stop _ => ∅
  | .read f k => (k (f z)).seen z
  | .inspect x k => insert x ((k (trace z x)).seen z)

theorem same_run {V : Plan C p q} {z z' : File C} (h : V.Same z z') : V.run z' ↔ V.run z := by
  induction V with
  | stop => simp [run]
  | read f k ih => rw [Same] at h; rw [run, run, h.1]; exact ih _ h.2
  | inspect x k ih => rw [Same] at h; rw [run, run, h.1]; exact ih _ h.2

theorem same_seen {V : Plan C p q} {z z' : File C} (h : V.Same z z') : V.seen z' = V.seen z := by
  induction V with
  | stop => simp [seen]
  | read f k ih => rw [Same] at h; rw [seen, seen, h.1]; exact ih _ h.2
  | inspect x k ih => rw [Same] at h; rw [seen, seen, h.1, ih _ h.2]

theorem same_trace {V : Plan C p q} {z z' : File C} (h : V.Same z z')
    {x : C.X} (hx : x ∈ V.seen z) : trace z' x = trace z x := by
  induction V with
  | stop => simp [seen] at hx
  | read f k ih => rw [Same] at h; rw [seen] at hx; exact ih _ h.2 hx
  | inspect y k ih =>
    rw [Same] at h
    rw [seen, mem_insert] at hx
    rcases hx with rfl | hm
    · exact h.1
    · exact ih _ h.2 hm

end Plan

theorem trace_score (B : DefectFamily C) {z z' : File C} {x : C.X}
    (h : trace z' x = trace z x) : B.score z' x = B.score z x := by
  simp only [trace, CircuitClass.trace, Prod.mk.injEq] at h
  simp only [DefectFamily.score, DefectFamily.arm, CircuitAudit.DefectFamily.score,
    CircuitAudit.DefectFamily.gap, LinearMap.add_apply, LinearMap.smul_apply, h.1, h.2.1, h.2.2]

def CertifiesZeroDefect (C : CircuitClass) (B : DefectFamily C) (V : BoundedWhiteBoxAuditor C) :=
  ∀ z, V.run z ↔ B.Safe z

/-- The first disclosure is either paid from the scalar budget, or is
 a *single common input* chosen before the hidden polarity is learned. -/
def Condition (B : DefectFamily C) (p q : ℕ) :=
  (∀ s, (B.branch s).risk ⊤ = 0) ∨
  (0 < q ∧ ∀ s, (B.branch s).Cuts ∅ p (q-1)) ∨
  (0 < p ∧ ∃ x, ∀ s, (B.branch s).Cuts {x} (p-1) q)

def StructuralAuditabilityCond (C : CircuitClass) (B : DefectFamily C) :=
  Condition B C.traces C.reads

end
end CircuitAudit.Gated
