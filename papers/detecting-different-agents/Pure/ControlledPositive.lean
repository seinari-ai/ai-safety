import Mathlib.Tactic.GCongr
import Pure.ControlledShear
import Pure.ControlledParity
import Mathlib.Tactic.Linarith

/-! Realize both signed spectra by strictly positive rational binary edge
emissions. The hidden transition is uniform, even after fixing the input. -/
namespace Controlled.Sharp
open Finset Matrix Machine
noncomputable section

/-- A uniform iid latent sequence with rational, uniformly interior edge labels. -/
structure Interior {d : ℕ} (P : Machine Bool Bool (Fin d)) : Prop where
  start : ∀ i, P.initial i = (d : ℝ)⁻¹
  iid : ∀ a i j, P.edge a false i j + P.edge a true i j = (d : ℝ)⁻¹
  rational : ∀ a b i j, ∃ q : ℚ, P.edge a b i j = q
  bounds : ∀ a b i j, 2 / 5 ≤ d * P.edge a b i j ∧ d * P.edge a b i j ≤ 3 / 5

namespace Spectrum
variable {d : ℕ} (a : Spectrum d) {t : ℚ}

def Fits (t : ℚ) := ∀ i j, |t * a.D i j| ≤ (d : ℚ)⁻¹ / 10

theorem fits (hd : 0 < d) (ht : 0 < t) (h : t * (10 * d * a.size) ≤ 1) : a.Fits t := by
  intro i j
  rw [abs_mul,abs_of_pos ht,le_div_iff₀ (by norm_num),← one_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ t * a.size * 10 * d := by gcongr; exact a.entry_le i j
    _ = t * (10 * d * a.size) := by ring
    _ ≤ 1 := h

def label (t : ℚ) (x y : Bool) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (d : ℝ)⁻¹ / 2 + sign (x,y) * t * a.D i j

theorem pair (t : ℚ) (x i j) : a.label t x false i j + a.label t x true i j = (d : ℝ)⁻¹ := by
  cases x <;> simp [label,sign] <;> ring

theorem label_bounds (ht : a.Fits t) (x y i j) :
    2/5 * (d : ℝ)⁻¹ ≤ a.label t x y i j ∧ a.label t x y i j ≤ 3/5 * (d : ℝ)⁻¹ := by
  have b : |(t : ℝ) * a.D i j| ≤ (d : ℝ)⁻¹ / 10 := by
    have g := Rat.cast_le (K := ℝ) |>.mpr (ht i j)
    simpa using g
  obtain ⟨l,u⟩ := abs_le.mp b
  simp only [label,of_apply,sign]; split <;> constructor <;> linarith

def machine (hd : 0 < d) (ht : a.Fits t) : Machine Bool Bool (Fin d) where
  initial _ := (d : ℝ)⁻¹
  initial_nn _ := by positivity
  initial_sum := by simp [mul_inv_cancel₀ (show (d : ℝ) ≠ 0 by positivity)]
  edge := a.label t
  edge_nn x y i j := le_trans (by positivity) (a.label_bounds ht x y i j).1
  edge_sum x i := by
    rw [sum_comm]
    simp only [Fintype.sum_bool,add_comm (a.label t x true i _),pair]
    simp [mul_inv_cancel₀ (show (d : ℝ) ≠ 0 by positivity)]

theorem interior (hd : 0 < d) (ht : a.Fits t) : Interior (a.machine hd ht) where
  start _ := rfl
  iid := a.pair t
  rational x y i j := by
    refine ⟨(d : ℚ)⁻¹/2 + (if x=y then 1 else -1) * t * a.D i j,?_⟩
    by_cases h : x = y <;> simp [machine,label,sign,h]
  bounds x y i j := by
    have b := a.label_bounds ht x y i j
    have p : 0 < (d : ℝ) := by positivity
    constructor
    · apply le_trans _ (mul_le_mul_of_nonneg_left b.1 p.le); field_simp; exact le_rfl
    · apply le_trans (mul_le_mul_of_nonneg_left b.2 p.le); field_simp; exact le_rfl

def realD := (a.D.map (fun x : ℚ => (x : ℝ))).mulVecLin

def reset (hd : 0 < d) (ht : a.Fits t) : Reset (a.machine hd ht) t where
  D := a.realD
  split x v := by
    ext i
    simp only [act,machine,label,realD,mulVecLin_apply,mulVec,of_apply,Matrix.map_apply,
      Machine.row,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,
      mul_one,dotProduct,add_mul,sum_add_distrib,div_eq_mul_inv,sum_mul,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem real_step (hd : 0 < d) (k : ℕ) :
    (a.realD ^ k) 1 = fun i => (a.vector k i : ℝ) := by
  induction k with
  | zero => ext; simp [vector_zero a hd]
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih,← a.step hd]
    ext; simp [realD,mulVec,dotProduct]

theorem realize (hd : 0 < d) (ht : a.Fits t) (k : ℕ) :
    (a.reset hd ht).moment k = a.moment k := by
  simp only [Reset.moment,Reset.read,LinearMap.comp_apply,reset,real_step a hd]
  rw [← a.read_vector hd]
  simp [machine,Machine.row,dotProduct,uniform]

#print axioms interior
#print axioms realize
end Spectrum
end
end Controlled.Sharp
