import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.GCongr

/-! Finite population model. For d × m take E = EuclideanSpace ℝ (Fin d), I = Fin m.
A dictionary is stored by its columns. All losses are unnormalized weighted sums.
Each singleton has weight one; the joint observation has weight q. -/

noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def decode (D : I → E) (z : I → ℝ) : E := ∑ i, z i • D i

def energy (x : E) : ℝ := ⟪x, x⟫_ℝ

theorem energy_nn (x : E) : 0 ≤ energy x := by
  rw [energy, real_inner_self_eq_norm_sq]; positivity

@[simp] theorem energy_zero : energy (0 : E) = 0 := by simp [energy]

@[simp] theorem energy_eq_zero {x : E} : energy x = 0 ↔ x = 0 := by
  rw [energy, real_inner_self_eq_norm_sq]; simp

@[simp] theorem energy_smul (a : ℝ) (x : E) : energy (a • x) = a ^ 2 * energy x := by
  simp only [energy, real_inner_smul_left, real_inner_smul_right]; ring

theorem energy_sub (x y : E) : energy (x - y) = energy x - 2 * ⟪x, y⟫_ℝ + energy y := by
  simp only [energy, inner_sub_left, inner_sub_right, real_inner_comm y x]; ring

def support (z : I → ℝ) : Finset I := by classical exact univ.filter (fun i => z i ≠ 0)

omit [DecidableEq I] in
@[simp] theorem mem_support {z : I → ℝ} {i : I} : i ∈ support z ↔ z i ≠ 0 := by
  classical simp [support]

omit [DecidableEq I] in
theorem sum_support {M : Type*} [AddCommMonoid M] (z : I → ℝ) (f : I → M)
    (hf : ∀ i, z i = 0 → f i = 0) : ∑ i ∈ support z, f i = ∑ i, f i := by
  refine sum_subset (subset_univ _) (fun i _ h => hf i ?_)
  simpa using h

def pulse (T : Finset I) (a : ℝ) (i : I) : ℝ := if i ∈ T then a else 0

@[simp] theorem support_pulse (T : Finset I) {a : ℝ} (ha : a ≠ 0) :
    support (pulse T a) = T := by
  ext i; by_cases hi : i ∈ T <;> simp [pulse, hi, ha]

@[simp] theorem decode_pulse (D : I → E) (T : Finset I) (a : ℝ) :
    decode D (pulse T a) = a • ∑ i ∈ T, D i := by
  simp [decode, pulse, ite_smul, Finset.smul_sum]

def Sparse (s : ℕ) (z : I → ℝ) : Prop := (∀ i, 0 ≤ z i) ∧ (support z).card ≤ s

def relu (x : ℝ) := max x 0

def jump (θ x : ℝ) := if θ < x then x else 0

/-- Ties can be broken in any order. ReLU follows selection; a selected zero
need not fire. With K ≥ width the mask is the whole index set. -/
def TopK (K : ℕ) (scores z : I → ℝ) : Prop :=
  ∃ T : Finset I, T.card = min K (Fintype.card I) ∧
    (∀ i ∈ T, ∀ j ∉ T, scores j ≤ scores i) ∧
    (∀ i, z i = if i ∈ T then relu (scores i) else 0)

theorem TopK.sparse {K : ℕ} {scores z : I → ℝ} (h : TopK K scores z) : Sparse K z := by
  obtain ⟨T, ht, _, hz⟩ := h
  constructor
  · intro i; rw [hz]; split <;> simp [relu]
  · have sub : support z ⊆ T := by
      intro i hi; contrapose! hi; simp [hz, hi]
    exact (card_le_card sub).trans (ht.le.trans (min_le_left ..))

/-- Uncentered SAE losses; ℓ¹ uses unit columns (see `UnitAtoms`), coefficient 2λ. -/
def l1Loss (D : I → E) (x : E) (z : I → ℝ) (l : ℝ) :=
  energy (x - decode D z) + 2 * l * ∑ i, |z i|

def UnitAtoms (D : I → E) := ∀ i, energy (D i) = 1

def l0Loss (D : I → E) (x : E) (z : I → ℝ) (l : ℝ) :=
  energy (x - decode D z) + l * (support z).card

def topKLoss (D : I → E) (x : E) (z : I → ℝ) := energy (x - decode D z)

/-- The active block has constant off-diagonal inner product ρ, also with
outsiders. Outsider pairs may be more correlated. μ bounds all distinct pairs. -/
structure Plant (I E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  D : I → E
  S : Finset I
  ρ : ℝ
  μ : ℝ
  many : 2 ≤ S.card
  rho_nn : 0 ≤ ρ
  rho_le : ρ ≤ μ
  mu_lt : μ < 1
  unit : UnitAtoms D
  lo : ∀ i j, i ≠ j → ρ ≤ ⟪D i, D j⟫_ℝ
  hi : ∀ i j, i ≠ j → ⟪D i, D j⟫_ℝ ≤ μ
  block : ∀ i ∈ S, ∀ j, i ≠ j → ⟪D i, D j⟫_ℝ = ρ

namespace Plant
variable (P : Plant I E)

def s : ℝ := P.S.card
def B := 1 - P.ρ
def A := P.B + P.ρ * P.s
def y := ∑ i ∈ P.S, P.D i

omit [Fintype I] [DecidableEq I] in
theorem s_ge : 2 ≤ P.s := by unfold s; exact_mod_cast P.many

omit [Fintype I] [DecidableEq I] in
theorem B_pos : 0 < P.B := sub_pos.mpr (P.rho_le.trans_lt P.mu_lt)

omit [Fintype I] [DecidableEq I] in
theorem A_ge : 1 ≤ P.A := by
  have := mul_nonneg P.rho_nn (show 0 ≤ P.s - 1 by linarith [P.s_ge])
  unfold A B; linarith

omit [Fintype I] [DecidableEq I] in
theorem A_pos : 0 < P.A := lt_of_lt_of_le zero_lt_one P.A_ge

theorem ground : Sparse P.S.card (pulse P.S 1) ∧ decode P.D (pulse P.S 1) = P.y := by
  simp [Sparse, y]; intro i; unfold pulse; split <;> norm_num

end Plant

/-- Free nonnegative codes are an outer bound on every amortized encoder. -/
structure Fit (I E : Type*) where
  atom : I → E
  anchor : I → I → ℝ
  joint : I → ℝ
  anchor_nn : ∀ i j, 0 ≤ anchor i j
  joint_nn : ∀ j, 0 ≤ joint j

namespace Fit
variable (F : Fit I E) (P : Plant I E)

def loss (q l : ℝ) := (∑ i, l0Loss F.atom (P.D i) (F.anchor i) l) +
  q * l0Loss F.atom P.y F.joint l

def Jump : Prop := ∀ j, ∃ (w : E) (b θ : ℝ), 0 ≤ θ ∧
    (∀ i, jump θ (⟪w, P.D i⟫_ℝ + b) = F.anchor i j) ∧
    jump θ (⟪w, P.y⟫_ℝ + b) = F.joint j

def Capped (K : ℕ) : Prop :=
  ∃ (W : I → E) (b : I → ℝ),
    (∀ i, TopK K (fun j => ⟪W j, P.D i⟫_ℝ + b j) (F.anchor i)) ∧
    TopK K (fun j => ⟪W j, P.y⟫_ℝ + b j) F.joint

def Optimal (q l : ℝ) : Prop := F.Jump P ∧ ∀ G : Fit I E, G.Jump P → F.loss P q l ≤ G.loss P q l

/-- In the singleton chart the observation D i uses exactly latent e i.
Scale has been transferred to that decoder atom in `R`. -/
structure Frame (F : Fit I E) where
  e : Equiv.Perm I
  a : I → ℝ
  pos : ∀ i, 0 < a i
  rows : ∀ i j, F.anchor i (e j) = if i = j then a i else 0

namespace Frame
variable {F} (H : F.Frame)

def R (i : I) := H.a i • F.atom (H.e i)
def t (i : I) := F.joint (H.e i) / H.a i

omit [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem t_nn (i : I) : 0 ≤ H.t i := div_nonneg (F.joint_nn _) (H.pos i).le
end Frame

def Recovers : Prop := ∃ H : F.Frame, H.R = P.D ∧ H.t = pulse P.S 1

/-- In addition to missing true positives, demand a decoder component in the
missing direction after projecting out the active atom's own planted ray. -/
def Absorbs : Prop := ∃ H : F.Frame, (support H.t).Nonempty ∧ support H.t ⊂ P.S ∧
    ∀ i ∈ support H.t, ∀ j ∈ P.S, j ∉ support H.t →
      0 < ⟪P.D j - P.ρ • P.D i, H.R i⟫_ℝ

end Fit

end SAE
