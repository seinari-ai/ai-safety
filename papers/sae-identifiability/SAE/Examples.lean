import SAE.Sharp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-! A nonorthogonal overcomplete example, with rational coordinates, masses,
correlations, penalties, optimum ratios and excess risks. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE.Example

abbrev Space := EuclideanSpace ℝ (Fin 5)
abbrev Label := Fin 6

private def e (i : Fin 5) : Space := EuclideanSpace.single i 1

private theorem dot (i j : Fin 5) : ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := by
  rw [e, e, EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply]; simp

private def f : Label → Space
  | 0 => e 0
  | 1 => e 1
  | 2 => e 2
  | 3 => e 3
  | 4 => (3 / 5 : ℝ) • e 2 + (4 / 5 : ℝ) • e 3
  | 5 => (4 / 5 : ℝ) • e 2 + (3 / 5 : ℝ) • e 3

def D (i : Label) := (3 / 5 : ℝ) • e 4 + (4 / 5 : ℝ) • f i

private theorem orth (i : Label) : ⟪e 4, f i⟫_ℝ = 0 := by
  fin_cases i <;> simp only [f, inner_add_right, real_inner_smul_right, dot] <;> norm_num [Fin.ext_iff]

private theorem gram (i j : Label) : ⟪D i, D j⟫_ℝ = 9/25 + 16/25 * ⟪f i, f j⟫_ℝ := by
  unfold D
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    orth, real_inner_comm (e 4) (f i), dot, if_true]; ring

private theorem pairs (i j : Label) (h : i ≠ j) :
    9/25 ≤ ⟪D i, D j⟫_ℝ ∧ ⟪D i, D j⟫_ℝ ≤ 609/625 ∧
    (i ∈ ({0,1} : Finset Label) → ⟪D i, D j⟫_ℝ = 9/25) := by
  rw [gram]
  fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
  all_goals
    simp only [f, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, dot]
    norm_num [Fin.ext_iff]

def P : Plant Label Space where
  D := D
  S := {0,1}
  ρ := 9/25
  μ := 609/625
  many := by simp
  rho_nn := by norm_num
  rho_le := by norm_num
  mu_lt := by norm_num
  unit := by
    intro i; rw [energy, gram]
    fin_cases i <;> simp only [f, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, dot] <;>
      norm_num [Fin.ext_iff]
  lo := fun i j hij => (pairs i j hij).1
  hi := fun i j hij => (pairs i j hij).2.1
  block := fun i hi j hij => (pairs i j hij).2.2 hi

theorem coherence_attained : ⟪P.D 4, P.D 5⟫_ℝ = P.μ := by
  change ⟪D 4, D 5⟫_ℝ = 609/625
  rw [gram]
  simp only [f, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, dot]
  norm_num [Fin.ext_iff]

@[simp] theorem count : P.s = 2 := by simp [Plant.s, P]
@[simp] theorem rho : P.ρ = 9/25 := rfl
@[simp] theorem mu : P.μ = 609/625 := rfl
@[simp] theorem block : P.A = 34/25 := by norm_num [Plant.A, Plant.B]

theorem crossing : P.criticalMass (43/50) = 26/3999 := by
  norm_num [Plant.criticalMass, Plant.B]

theorem low : (∃ F : Fit Label Space, F.Optimal P (1/200) (43/50)) ∧
    ∀ F : Fit Label Space, F.Optimal P (1/200) (43/50) → F.Recovers P := by
  have W : P.Window (1/200) (43/50) := by constructor <;> norm_num
  exact ⟨(P.exact_phase W).1, (P.exact_phase W).2.1.mpr (by rw [crossing]; norm_num)⟩

theorem tie : (∃ F : Fit Label Space, F.Optimal P (26/3999) (43/50) ∧ F.Recovers P) ∧
    (∃ G : Fit Label Space, G.Optimal P (26/3999) (43/50) ∧ G.Absorbs P ∧ ¬ G.OnRays P) := by
  apply P.coexistence <;> first | constructor <;> norm_num | norm_num [Plant.phase, Plant.B]

/-- Exact ratio and distortion, no numerical root solver. -/
def one : P.Slice (12/935) 1 where
  b := 17/20
  z := 11/8
  qp := by norm_num
  kp := by norm_num
  ks := by norm_num
  bn := by norm_num
  gap := by norm_num [Plant.B]
  col := by norm_num [Plant.B]
  row := by norm_num

theorem aboveWindow : P.Window (12/935) (43/50) := by constructor <;> norm_num

theorem gap : one.cost (43/50) = P.planted (12/935) (43/50) - 3/23375 := by
  rw [eq_sub_iff_add_eq]; linarith only [show one.cost (43/50) - P.planted (12/935) (43/50) =
    -(3/23375) by rw [one.delta]; norm_num [one]]

theorem high (F : Fit Label Space) (h : F.Optimal P (12/935) (43/50)) :
    F.loss P (12/935) (43/50) = P.planted (12/935) (43/50) - 3/23375 ∧
      F.Absorbs P ∧ ¬ F.OnRays P := by
  have ha := P.absorbing aboveWindow (by norm_num [Plant.phase, Plant.B]) F h
  refine ⟨?_, ha.2⟩
  obtain ⟨H, ⟨i, hi⟩, hsub, _⟩ := ha.2.1
  have hk : ((support H.t).card : ℝ) = 1 := by
    have hpos := card_pos.mpr (show (support H.t).Nonempty from ⟨i, hi⟩)
    have hlt := card_lt_card hsub
    have h2 : P.S.card = 2 := by simp [P]
    exact_mod_cast (show (support H.t).card = 1 by omega)
  obtain ⟨G, hg, he⟩ := one.attained (n := 1) (by norm_num) (43/50)
  have hcost : F.loss P (12/935) (43/50) = one.cost (43/50) :=
    le_antisymm ((h.2 G hg).trans_eq he) (H.slice_le one hk _)
  exact hcost.trans gap

theorem explicit_absorber :
    let G := P.candidate (12/935) {0} one.z_ge
    G.Optimal P (12/935) (43/50) ∧ G.Absorbs P ∧ G.joint 0 = 11/8 ∧ G.joint 1 = 0 := by
  intro G
  obtain ⟨F, hf, _⟩ := P.optimum aboveWindow
  have hs : ({0} : Finset Label) ⊆ P.S := by simp [P]
  have he : G.loss P (12/935) (43/50) = F.loss P (12/935) (43/50) := by
    rw [(high F hf).1]
    have eq : G.loss P (12/935) (43/50) = one.cost (43/50) :=
      one.candidate_loss hs (by simp) _
    exact eq.trans gap
  have ho : G.Optimal P (12/935) (43/50) := ⟨P.candidate_jump _ hs _, fun V hv => he.trans_le (hf.2 V hv)⟩
  exact ⟨ho, (high G ho).2.1, by simp [G, Plant.candidate, pulse, one], by simp [G, Plant.candidate, pulse]⟩

end SAE.Example
